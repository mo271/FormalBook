/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import FormalBook.Ch39.Octahedron
public import FormalBook.Ch39.Separation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card

/-!
# Five-coloring plane graphs

We follow Thomassen's two cases, using Wagner's forbidden minors in place of
an embedding. A connected region outside the uncolored graph marks the boundary
by adjacency. A chord becomes a separating edge, and deleting a boundary vertex
amounts to adjoining it to the outside region. This also handles graphs with
cut vertices and disconnected graphs without first adding edges.
-/

@[expose] public section

namespace chapter39

open Finset

variable {V C : Type*} {G : SimpleGraph V} {A R P : Set V} {L : V → Finset C} {c : V → C}

/-- A proper list coloring on a set of vertices. Values off the set are irrelevant. -/
structure Coloring (G : SimpleGraph V) (A : Set V) (L : V → Finset C) (c : V → C) : Prop where
  mem : ∀ v ∈ A, c v ∈ L v
  ne : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → c u ≠ c v

/-- The precolored vertices form a clique on the boundary. All other boundary
vertices have at least three choices, and interior vertices have at least five. -/
structure Instance (G : SimpleGraph V) (A R P : Set V) (L : V → Finset C)
    (c : V → C) : Prop where
  outside : Region G R ∨ R = ∅
  disjoint : Disjoint A R
  sub : P ⊆ A
  boundary : ∀ v ∈ P, Touches G v R
  clique : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v
  fixed : Coloring G P L c
  three : ∀ v ∈ A, v ∉ P → 3 ≤ #(L v)
  five : ∀ v ∈ A, v ∉ P → ¬ Touches G v R → 5 ≤ #(L v)

/-- The strengthened induction hypothesis. -/
def Extendible (G : SimpleGraph V) (A : Set V) (C : Type*) : Prop :=
  ∀ ⦃R P : Set V⦄ ⦃L : V → Finset C⦄ ⦃c : V → C⦄, Instance G A R P L c →
    ∃ f, Coloring G A L f ∧ Set.EqOn f c P

private lemma glue {S T : Set V} {u v : V} (h : Instance G A R P L c)
    (hs : Extendible G S C) (ht : Extendible G T C) (hA : A = S ∪ T)
    (he : S ∩ T = {u, v}) (hu : Touches G u R) (hv : Touches G v R)
    (huv : G.Adj u v) (hp : P ⊆ S)
    (cut : ∀ i ∈ S, ∀ j ∈ T, G.Adj i j → i ∈ T ∨ j ∈ S) :
    ∃ f, Coloring G A L f ∧ Set.EqOn f c P := by
  classical
  subst A
  obtain ⟨f, hf, fc⟩ := hs (R := R) (P := P) (L := L) (c := c)
    ⟨h.outside, h.disjoint.mono_left Set.subset_union_left, hp, h.boundary,
      h.clique, h.fixed, fun i hi ↦ h.three i (.inl hi), fun i hi ↦ h.five i (.inl hi)⟩
  have hb : ∀ i ∈ S ∩ T, Touches G i R := by
    rw [he]
    rintro i (rfl | hi)
    · exact hu
    · exact (show i = v from hi) ▸ hv
  have hk : ∀ i ∈ S ∩ T, ∀ j ∈ S ∩ T, i ≠ j → G.Adj i j := by
    rw [he]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro i (rfl | rfl) j (rfl | rfl) hne
    · exact (hne rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hne rfl).elim
  obtain ⟨g, hg, gf⟩ := ht (R := R) (P := S ∩ T) (L := L) (c := f)
    ⟨h.outside, h.disjoint.mono_left Set.subset_union_right, Set.inter_subset_right, hb,
      hk, ⟨fun i hi ↦ hf.mem i hi.1, fun i hi j hj ↦ hf.ne i hi.1 j hj.1⟩,
      fun i hi hu ↦ h.three i (.inr hi) fun e ↦ hu ⟨hp e, hi⟩,
      fun i hi hu ↦ h.five i (.inr hi) fun e ↦ hu ⟨hp e, hi⟩⟩
  let d := fun i ↦ if i ∈ S then f i else g i
  have ds (i) (hi : i ∈ S) : d i = f i := by simp [d, hi]
  have dt (i) (hi : i ∈ T) : d i = g i := by
    by_cases h' : i ∈ S
    · exact (ds i h').trans (gf ⟨h', hi⟩).symm
    · simp [d, h']
  have ns (i) (hi : i ∈ S) (j) (hj : j ∈ S) (e : G.Adj i j) : d i ≠ d j := by
    rw [ds i hi, ds j hj]
    exact hf.ne _ hi _ hj e
  have nt (i) (hi : i ∈ T) (j) (hj : j ∈ T) (e : G.Adj i j) : d i ≠ d j := by
    rw [dt i hi, dt j hj]
    exact hg.ne _ hi _ hj e
  have nx (i) (hi : i ∈ S) (j) (hj : j ∈ T) (e : G.Adj i j) : d i ≠ d j :=
    (cut i hi j hj e).elim (fun h' ↦ nt i h' j hj e) (fun h' ↦ ns i hi j h' e)
  refine ⟨d, ⟨?_, ?_⟩, fun i hi ↦ (ds i (hp hi)).trans (fc hi)⟩
  · rintro i (hi | hi)
    · rw [ds i hi]; exact hf.mem i hi
    · rw [dt i hi]; exact hg.mem i hi
  · rintro i (hi | hi) j (hj | hj) e
    · exact ns _ hi _ hj e
    · exact nx _ hi _ hj e
    · exact (nx _ hj _ hi e.symm).symm
    · exact nt _ hi _ hj e

private lemma add_vertex {z : V} {a : C} {f : V → C}
    (hf : Coloring G (A \ {z}) L f) (ha : a ∈ L z)
    (hne : ∀ v ∈ A, G.Adj z v → a ≠ f v) :
    ∃ g, Coloring G A L g ∧ g z = a ∧ Set.EqOn g f (A \ {z}) := by
  classical
  let g := Function.update f z a
  have hg : g z = a := Function.update_self ..
  have gg (v) (hv : v ≠ z) : g v = f v := Function.update_of_ne hv ..
  refine ⟨g, ⟨?_, ?_⟩, hg, fun i hi ↦ gg i hi.2⟩
  · intro i hi
    by_cases e : i = z
    · rwa [e, hg]
    · rw [gg i e]; exact hf.mem _ ⟨hi, e⟩
  · intro i hi j hj e
    by_cases ei : i = z
    · subst i
      rw [hg, gg _ e.ne.symm]
      exact hne _ hj e
    by_cases ej : j = z
    · subst j
      rw [hg, gg _ ei]
      exact (hne _ hi e.symm).symm
    rw [gg _ ei, gg _ ej]
    exact hf.ne _ ⟨hi, ei⟩ _ ⟨hj, ej⟩ e

private lemma delete_ssubset {x : V} (hx : x ∈ A) : A \ {x} ⊂ A :=
  ⟨Set.sdiff_subset, fun e ↦ (e hx).2 rfl⟩

private lemma disjoint_insert {x : V} (h : Disjoint A R) :
    Disjoint (A \ {x}) (Insert.insert x R) := by
  refine Set.disjoint_left.mpr ?_
  rintro i hi (e | hr)
  · exact hi.2 e
  · exact Set.disjoint_left.mp h hi.1 hr

/-- Delete a precolored vertex if all its boundary neighbors are already fixed.
The same argument initializes the induction when no vertex touches the outside. -/
private lemma remove_anchor {x : V} (h : Instance G A R P L c)
    (a : C) (ha : a ∈ L x) (hfix : ∀ i ∈ P, i = x → c i = a)
    (ht : Touches G x R ∨ ∀ v ∈ A, ¬ Touches G v R)
    (hn : ∀ v ∈ A, v ∉ P → G.Adj x v → ¬ Touches G v R)
    (hne : ∀ v ∈ P, G.Adj x v → a ≠ c v)
    (ih : Extendible G (A \ {x}) C) :
    ∃ f, Coloring G A L f ∧ Set.EqOn f c P := by
  classical
  let B : Set V := if Touches G x R then insert x R else {x}
  have hb : Region G B := by
    unfold B
    split
    next ht' =>
      rcases h.outside with hr | hr
      · exact hr.insert ht'
      · obtain ⟨v, hv, _⟩ := ht'
        simp [hr] at hv
    · exact region_singleton G x
  have sub : B ⊆ insert x R := by unfold B; split <;> simp
  have keep (v) (hv : v ∈ A) (hv' : Touches G v R) : Touches G v B := by
    have tx := ht.resolve_right fun h' ↦ h' v hv hv'
    obtain ⟨w, hw, e⟩ := hv'
    exact ⟨w, by simp [B, tx, hw], e⟩
  let K := fun v ↦ if G.Adj x v ∧ v ∉ P then (L v).erase a else L v
  have same (v) (hv : v ∈ P) : K v = L v := by simp [K, hv]
  have hi : Instance G (A \ {x}) B (P \ {x}) K c := by
    refine ⟨.inl hb, (disjoint_insert h.disjoint).mono_right sub,
      fun i hv ↦ ⟨h.sub hv.1, hv.2⟩, fun i hv ↦ keep i (h.sub hv.1) (h.boundary i hv.1),
      fun i hi j hj ↦ h.clique i hi.1 j hj.1,
      ⟨fun i hi ↦ (same i hi.1).symm ▸ h.fixed.mem i hi.1,
        fun i hi j hj ↦ h.fixed.ne i hi.1 j hj.1⟩, ?_, ?_⟩
    · intro v hv hP
      have hvp : v ∉ P := fun e ↦ hP ⟨e, hv.2⟩
      by_cases e : G.Adj x v
      · have hv5 := h.five _ hv.1 hvp (hn _ hv.1 hvp e)
        simp only [K, e, hvp, not_false_eq_true, and_self, ite_true]
        exact le_trans (by omega) pred_card_le_card_erase
      · simpa [K, e] using h.three _ hv.1 hvp
    · intro v hv hP ht'
      have e : ¬G.Adj x v :=
        fun e ↦ ht' ⟨x, by unfold B; split <;> simp, e.symm⟩
      simpa [K, e] using h.five v hv.1 (fun t ↦ hP ⟨t, hv.2⟩)
        (fun t ↦ ht' (keep _ hv.1 t))
  obtain ⟨f, hf, hfc⟩ := ih hi
  have hl : Coloring G (A \ {x}) L f := by
    refine ⟨fun v hv ↦ ?_, hf.ne⟩
    have hm := hf.mem v hv
    unfold K at hm
    split at hm
    · exact mem_of_mem_erase hm
    · exact hm
  obtain ⟨g, hg, hgx, hgf⟩ := add_vertex hl ha (by
    intro v hv e
    by_cases p : v ∈ P
    · rw [hfc (show v ∈ P \ {x} from ⟨p, e.ne.symm⟩)]
      exact hne v p e
    · have hm := hf.mem v ⟨hv, e.ne.symm⟩
      simp only [K, e, p, not_false_eq_true, and_self, ite_true] at hm
      exact (mem_erase.mp hm).1.symm)
  refine ⟨g, hg, fun i hi ↦ ?_⟩
  by_cases e : i = x
  · exact (congrArg g e).trans (hgx.trans (hfix i hi e).symm)
  · exact (hgf ⟨h.sub hi, e⟩).trans (hfc ⟨hi, e⟩)

/-- The chordless step. Reserve two colors at `z`, neither the color of `x`.
Only one further boundary neighbor can rule out a reserved color. -/
private lemma peel {x z w : V} (h : Instance G A R P L c) (hx : x ∈ P)
    (hz : z ∈ A) (hzp : z ∉ P) (tz : Touches G z R)
    (hn : ∀ v ∈ A, G.Adj z v → Touches G v R → v = x ∨ v = w)
    (ih : Extendible G (A \ {z}) C) :
    ∃ f, Coloring G A L f ∧ Set.EqOn f c P := by
  classical
  have hr := h.outside.resolve_right (by
    rintro rfl
    obtain ⟨_, hu, _⟩ := tz
    exact hu)
  have hc : 1 < #((L z).erase (c x)) :=
    lt_of_lt_of_le (by have := h.three z hz hzp; omega) pred_card_le_card_erase
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hc
  let K := fun v ↦ if G.Adj z v ∧ ¬Touches G v R then ((L v).erase a).erase b else L v
  have same (v) (hv : v ∈ P) : K v = L v := by simp [K, h.boundary v hv]
  have hi : Instance G (A \ {z}) (insert z R) P K c := by
    refine ⟨.inl (hr.insert tz), disjoint_insert h.disjoint,
      fun i hv ↦ ⟨h.sub hv, fun e ↦ hzp ((show i = z from e) ▸ hv)⟩,
      fun i hv ↦ (h.boundary i hv).mono (Set.subset_insert _ _), h.clique,
      ⟨fun i hv ↦ (same i hv).symm ▸ h.fixed.mem i hv, h.fixed.ne⟩, ?_, ?_⟩
    · intro v hv hP
      unfold K
      split
      next he =>
        have hv5 := h.five _ hv.1 hP he.2
        have h₁ := pred_card_le_card_erase (s := L v) (a := a)
        have h₂ := pred_card_le_card_erase (s := (L v).erase a) (a := b)
        omega
      · exact h.three v hv.1 hP
    · intro v hv hP hT
      have e : ¬G.Adj z v := fun e ↦ hT ⟨z, Set.mem_insert _ _, e.symm⟩
      simpa [K, e] using h.five v hv.1 hP (fun t ↦ hT (t.mono (Set.subset_insert _ _)))
  obtain ⟨f, hf, hfc⟩ := ih hi
  have hl : Coloring G (A \ {z}) L f := by
    refine ⟨fun v hv ↦ ?_, hf.ne⟩
    have hm := hf.mem v hv
    unfold K at hm
    split at hm
    · exact mem_of_mem_erase (mem_of_mem_erase hm)
    · exact hm
  obtain ⟨d, hd, hdw⟩ : ∃ d, (d = a ∨ d = b) ∧ d ≠ f w := by
    by_cases hw : a = f w
    · exact ⟨b, .inr rfl, fun e ↦ hab (hw.trans e.symm)⟩
    · exact ⟨a, .inl rfl, hw⟩
  have hdm : d ∈ (L z).erase (c x) := hd.elim (fun e ↦ e.symm ▸ ha) (fun e ↦ e.symm ▸ hb)
  obtain ⟨g, hg, _, hgf⟩ := add_vertex hl (mem_of_mem_erase hdm) (by
    intro v hv e
    by_cases t : Touches G v R
    · rcases hn v hv e t with rfl | rfl
      · rw [hfc hx]; exact (mem_erase.mp hdm).1
      · exact hdw
    · have hm := hf.mem v ⟨hv, e.ne.symm⟩
      simp only [K, e, t, not_false_eq_true, and_self, ite_true, mem_erase] at hm
      rcases hd with rfl | rfl
      · exact hm.2.1.symm
      · exact hm.1.symm)
  exact ⟨g, hg, fun i hv ↦ (hgf (hi.sub hv)).trans (hfc hv)⟩

private lemma anchored (hp : Planar G) (h : Instance G A R P L c)
    {x : V} (hx : x ∈ P) (ih : ∀ S ⊂ A, Extendible G S C) :
    ∃ f, Coloring G A L f ∧ Set.EqOn f c P := by
  classical
  have tx := h.boundary x hx
  by_cases hn : ∀ z ∈ A, z ∉ P → G.Adj x z → ¬ Touches G z R
  · exact remove_anchor h (c x) (h.fixed.mem x hx) (fun _ _ e ↦ congrArg c e)
      (.inl tx) hn (h.fixed.ne x hx) (ih _ (delete_ssubset (h.sub hx)))
  push Not at hn
  obtain ⟨z, hz, hzp, hxz, tz⟩ := hn
  by_cases two : ∃ w, ∀ v ∈ A, G.Adj z v → Touches G v R → v = x ∨ v = w
  · obtain ⟨w, hw⟩ := two
    exact peel h hx hz hzp tz hw (ih _ (delete_ssubset hz))
  push Not at two
  obtain ⟨a, ha, hza, ta, hax, _⟩ := two x
  obtain ⟨b, hb, hzb, tb, hbx, hba⟩ := two a
  have hr := h.outside.resolve_right (by
    rintro rfl
    obtain ⟨_, hu, _⟩ := tz
    exact hu)
  obtain ⟨w, hw, S, T, hs, ht, hA, he, cut⟩ :=
    boundary_split hp hr h.disjoint hz (h.sub hx) ha hb hxz.symm hza hzb
      hax.symm hbx.symm hba.symm tz tx ta tb
  have hw' : G.Adj z w ∧ Touches G w R := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨hxz.symm, tx⟩
    · exact ⟨hza, ta⟩
    · exact ⟨hzb, tb⟩
  by_cases ps : P ⊆ S
  · exact glue h (ih S hs) (ih T ht) hA he tz hw'.2 hw'.1 ps cut
  have pt : P ⊆ T := by
    obtain ⟨u, hu, hus⟩ := Set.not_subset.mp ps
    have side (i) (hi : i ∈ P) : i ∈ S ∨ i ∈ T := show i ∈ S ∪ T from hA ▸ h.sub hi
    have hut := (side u hu).resolve_left hus
    intro i hi
    rcases side i hi with his | hit
    · have e := h.clique i hi u hu (fun e ↦ hus (e ▸ his))
      exact (cut i his u hut e).resolve_right hus
    · exact hit
  rw [Set.union_comm] at hA
  rw [Set.inter_comm] at he
  exact glue h (ih T ht) (ih S hs) hA he tz hw'.2 hw'.1 pt
    (fun i hi j hj e ↦ (cut j hj i hi e.symm).symm)

/-- Thomassen's extension property, with the boundary described by adjacency
to a connected outside region. A precolored edge is a special case. -/
theorem Planar.extendible [Finite V] (hp : Planar G) (A : Set V) (C : Type*) :
    Extendible G A C := by
  classical
  induction A using (measure (fun S : Set V ↦ S.ncard)).wf.induction with
  | h A ih =>
    have step (S : Set V) (hs : S ⊂ A) : Extendible G S C :=
      ih S (Set.ncard_lt_ncard hs)
    intro R P L c h
    rcases P.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨c, h.fixed, Set.eqOn_refl _ _⟩
      by_cases ht : ∃ u ∈ A, Touches G u R
      · obtain ⟨u, hu, tu⟩ := ht
        obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (h.three u hu (by simp)))
        let d := Function.update c u a
        have h' : Instance G A R {u} L d := by
          refine ⟨h.outside, h.disjoint, Set.singleton_subset_iff.mpr hu, ?_, ?_,
            ⟨?_, ?_⟩, fun i hi _ ↦ h.three i hi (by simp), fun i hi _ ↦ h.five i hi (by simp)⟩
          · simpa using tu
          · simp
          · simpa [d] using ha
          · simp
        obtain ⟨f, hf, _⟩ := anchored hp h' (x := u) rfl step
        exact ⟨f, hf, by simp⟩
      · push Not at ht
        obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (h.three x hx (by simp)))
        exact remove_anchor h a ha (by simp) (Or.inr ht) (fun i hi _ _ ↦ ht i hi)
          (by simp) (step _ (delete_ssubset hx))
    · exact anchored hp h hx step

/-- Every finite planar graph is 5-list colorable. Here planarity is expressed
by exclusion of `K₅` and `K₃,₃` minors, not by an embedding in the plane. -/
theorem five_list_colorable [Finite V] (hp : Planar G) (L : V → Finset C)
    (hL : ∀ v, 5 ≤ #(L v)) :
    ∃ c : V → C, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  choose c hc using fun v ↦ card_pos.mp (lt_of_lt_of_le (by decide) (hL v))
  have h : Instance G Set.univ ∅ ∅ L c :=
    ⟨.inr rfl, by simp, by simp, by simp, by simp, ⟨by simp, by simp⟩,
      fun i _ _ ↦ le_trans (by decide) (hL i), fun i _ _ _ ↦ hL i⟩
  obtain ⟨d, hd, _⟩ := hp.extendible Set.univ C h
  exact ⟨d, fun v ↦ hd.mem v trivial, fun i j ↦ hd.ne i trivial j trivial⟩

end chapter39

/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# The Dinitz problem

Galvin's proof combines the kernel lemma with Gale and Shapley's stable matching
algorithm. We use a relation for the arcs of a directed graph, and a finite set
of pairs for the edges of a bipartite graph. This allows induced subgraphs to
keep the same vertex type throughout both inductions.

* `listColoring_of_kernels` is Lemma 1.
* `exists_stableMatching` is Lemma 2, with one rejection at a time.
* `galvin` transfers an ordinary edge coloring of a bipartite graph to lists.
* `dinitz` colors the square, and `dinitz_iff` gives the sharp list size.
-/

namespace chapter38

open Finset

section Kernels

variable {V C : Type*} (r : V → V → Prop)

/-- Definition 1. A kernel of the subgraph induced by `A`. -/
structure IsKernel (A K : Finset V) : Prop where
  subset : K ⊆ A
  independent : ∀ u ∈ K, ∀ v ∈ K, ¬r u v
  absorbs : ∀ u ∈ A, u ∉ K → ∃ v ∈ K, r u v

/-- Out-neighbors in the subgraph induced by `A`. -/
noncomputable def outNeighbors (A : Finset V) (u : V) : Finset V := by
  classical
  exact A.filter (r u)

lemma mem_outNeighbors {A : Finset V} {u v : V} :
    v ∈ outNeighbors r A u ↔ v ∈ A ∧ r u v := by
  classical
  exact mem_filter

/-- Lemma 1. Lists strictly larger than the outdegrees suffice if every induced
subgraph has a kernel. The colors are defined only on `A`, so even the empty graph
with an empty palette needs no special assumption. -/
theorem listColoring_of_kernels (A : Finset V) (L : V → Finset C)
    (hK : ∀ B ⊆ A, ∃ K, IsKernel r B K)
    (hL : ∀ u ∈ A, #(outNeighbors r A u) < #(L u)) :
    ∃ c : ∀ u, u ∈ A → C, (∀ u hu, c u hu ∈ L u) ∧
      ∀ u hu v hv, r u v → c u hu ≠ c v hv := by
  classical
  induction A using Finset.strongInductionOn generalizing L with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨x, hx⟩ := hA
      obtain ⟨a, ha⟩ := card_pos.mp (Nat.zero_lt_of_lt (hL x hx))
      let B := A.filter fun v ↦ a ∈ L v
      obtain ⟨K, h⟩ := hK B (filter_subset _ _)
      have hKA : K ⊆ A := h.subset.trans (filter_subset _ _)
      have hne : K.Nonempty := by
        by_cases hxK : x ∈ K
        · exact ⟨x, hxK⟩
        obtain ⟨v, hv, -⟩ := h.absorbs x (mem_filter.mpr ⟨hx, ha⟩) hxK
        exact ⟨v, hv⟩
      have hsmall : A \ K ⊂ A := sdiff_ssubset hKA hne
      have hsize : ∀ u ∈ A \ K, #(outNeighbors r (A \ K) u) < #((L u).erase a) := by
        intro u hu
        obtain ⟨huA, huK⟩ := mem_sdiff.mp hu
        have hsub : outNeighbors r (A \ K) u ⊆ outNeighbors r A u := by
          intro v hv
          obtain ⟨hv', huv⟩ := (mem_outNeighbors r).mp hv
          exact (mem_outNeighbors r).mpr ⟨hsmall.1 hv', huv⟩
        by_cases hau : a ∈ L u
        · obtain ⟨v, hv, huv⟩ := h.absorbs u (mem_filter.mpr ⟨huA, hau⟩) huK
          have hlt : #(outNeighbors r (A \ K) u) < #(outNeighbors r A u) := by
            apply card_lt_card
            refine (ssubset_iff_of_subset hsub).mpr ⟨v, ?_, ?_⟩
            · exact (mem_outNeighbors r).mpr ⟨hKA hv, huv⟩
            · exact fun hh ↦ (mem_sdiff.mp ((mem_outNeighbors r).mp hh).1).2 hv
          rw [card_erase_of_mem hau]
          exact lt_of_lt_of_le hlt (Nat.le_sub_one_of_lt (hL u huA))
        · rw [erase_eq_of_notMem hau]
          exact lt_of_le_of_lt (card_le_card hsub) (hL u huA)
      obtain ⟨c, hc, hp⟩ := ih _ hsmall (fun u ↦ (L u).erase a)
        (fun S hS ↦ hK S (hS.trans hsmall.1)) hsize
      refine ⟨fun u hu ↦ if h' : u ∈ K then a else c u (mem_sdiff.mpr ⟨hu, h'⟩), ?_, ?_⟩
      · intro u hu
        dsimp only
        split
        · next h' => exact (mem_filter.mp (h.subset h')).2
        · next h' => exact (mem_erase.mp (hc u (mem_sdiff.mpr ⟨hu, h'⟩))).2
      · intro u hu v hv huv
        dsimp only
        split <;> split
        · next h₁ h₂ => exact (h.independent u h₁ v h₂ huv).elim
        · next _ h₂ => exact (mem_erase.mp (hc v (mem_sdiff.mpr ⟨hv, h₂⟩))).1.symm
        · next h₁ _ => exact (mem_erase.mp (hc u (mem_sdiff.mpr ⟨hu, h₁⟩))).1
        · exact hp u _ v _ huv
    · exact ⟨fun u hu ↦ (hA ⟨u, hu⟩).elim, fun u hu ↦ (hA ⟨u, hu⟩).elim,
        fun u hu ↦ (hA ⟨u, hu⟩).elim⟩

end Kernels

variable {X Y : Type*}

section Matching

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
variable (R : X × Y → α) (S : X × Y → β)

/-- An edge points to a more desirable partner at either endpoint. Larger ranks
are preferred in a row and smaller ranks in a column. -/
def Prefers (e f : X × Y) : Prop :=
  (e.1 = f.1 ∧ R e < R f) ∨ (e.2 = f.2 ∧ S f < S e)

/-- Definition 2. A matching is stable if each unselected edge has an endpoint
which prefers its chosen partner. -/
structure IsStableMatching (E M : Finset (X × Y)) : Prop where
  subset : M ⊆ E
  matching : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f
  stable : ∀ e ∈ E, e ∉ M → ∃ f ∈ M, Prefers R S e f

/-- A stable matching is a kernel of the oriented line graph. -/
theorem IsStableMatching.isKernel {E M : Finset (X × Y)} (h : IsStableMatching R S E M) :
    IsKernel (Prefers R S) E M := by
  refine ⟨h.subset, ?_, h.stable⟩
  intro e he f hf hef
  rcases hef with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h₂.ne (congrArg R (h.matching e he f hf (.inl h₁)))
  · exact h₂.ne (congrArg S (h.matching e he f hf (.inr h₁)).symm)

/-- Lemma 2 (Gale–Shapley). The rankings need only be strict on incident edges.
Each row proposes on its best remaining edge. If two rows propose in the same
column, delete the less preferred proposal and repeat. -/
theorem exists_stableMatching (E : Finset (X × Y))
    (hr : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → R e = R f → e = f)
    (hs : ∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → S e = S f → e = f) :
    ∃ M, IsStableMatching R S E M := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    let P := E.filter fun e ↦ ∀ f ∈ E, e.1 = f.1 → R f ≤ R e
    by_cases h : ∃ e ∈ P, ∃ f ∈ P, e.2 = f.2 ∧ S f < S e
    · obtain ⟨e, he, f, hf, heq, hlt⟩ := h
      have hsmall : E.erase e ⊂ E := erase_ssubset (mem_filter.mp he).1
      obtain ⟨M, hm⟩ := ih _ hsmall
        (fun a ha b hb ↦ hr a (hsmall.1 ha) b (hsmall.1 hb))
        (fun a ha b hb ↦ hs a (hsmall.1 ha) b (hsmall.1 hb))
      refine ⟨M, hm.subset.trans hsmall.1, hm.matching, ?_⟩
      intro a ha ham
      by_cases hae : a = e
      · subst a
        -- The column keeps f or finds an even better partner.
        by_cases hfm : f ∈ M
        · exact ⟨f, hfm, .inr ⟨heq, hlt⟩⟩
        have hfe : f ∈ E.erase e :=
          mem_erase.mpr ⟨fun h' ↦ hlt.ne (congrArg S h'), (mem_filter.mp hf).1⟩
        obtain ⟨g, hg, hfg⟩ := hm.stable f hfe hfm
        rcases hfg with ⟨hrfg, hgt⟩ | ⟨hsfg, hgt⟩
        · exact (hgt.not_ge ((mem_filter.mp hf).2 g (hsmall.1 (hm.subset hg)) hrfg)).elim
        · exact ⟨g, hg, .inr ⟨heq.trans hsfg, hgt.trans hlt⟩⟩
      · exact hm.stable a (mem_erase.mpr ⟨hae, ha⟩) ham
    · refine ⟨P, filter_subset _ _, ?_, ?_⟩
      · intro e he f hf hef
        obtain ⟨heE, hmaxe⟩ := mem_filter.mp he
        obtain ⟨hfE, hmaxf⟩ := mem_filter.mp hf
        rcases hef with heq | heq
        · exact hr e heE f hfE heq (le_antisymm (hmaxf e heE heq.symm) (hmaxe f hfE heq))
        · exact hs e heE f hfE heq (le_antisymm
            (le_of_not_gt fun h' ↦ h ⟨e, he, f, hf, heq, h'⟩)
            (le_of_not_gt fun h' ↦ h ⟨f, hf, e, he, heq.symm, h'⟩))
      · intro e he heP
        obtain ⟨f, hf, hmax⟩ := exists_max_image (E.filter fun f ↦ e.1 = f.1) R
          ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
        obtain ⟨hfE, heq⟩ := mem_filter.mp hf
        have hfP : f ∈ P := mem_filter.mpr ⟨hfE, fun g hg hfg ↦
          hmax g (mem_filter.mpr ⟨hg, heq.trans hfg⟩)⟩
        refine ⟨f, hfP, .inl ⟨heq, ?_⟩⟩
        exact lt_of_le_of_ne (hmax e (mem_filter.mpr ⟨he, rfl⟩))
          (fun h' ↦ heP ((hr e he f hfE heq h').symm ▸ hfP))

end Matching

section Galvin

variable {n : ℕ} {C : Type*} (E : Finset (X × Y)) (l : X × Y → Fin n)

/-- A labeling which is injective in each row and column of `E`. -/
def IsEdgeColoring : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 ∨ e.2 = f.2 → l e = l f → e = f

/-- Outgoing row edges have larger labels and outgoing column edges have smaller
labels. Thus all out-neighbors have distinct labels, each different from our own. -/
theorem outdegree_lt (hl : IsEdgeColoring E l) (e : X × Y) :
    #(outNeighbors (Prefers l l) E e) < n := by
  have hsmall : (univ.erase (l e)) ⊂ (univ : Finset (Fin n)) :=
    erase_ssubset (mem_univ _)
  have hlt : #(univ.erase (l e)) < n := (card_lt_card hsmall).trans_eq (card_fin n)
  refine lt_of_le_of_lt (card_le_card_of_injOn l ?_ ?_) hlt
  · intro f hf
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rcases ((mem_outNeighbors _).mp hf).2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.ne'
    · exact h.ne
  · intro f hf g hg heq
    obtain ⟨hfE, hef⟩ := (mem_outNeighbors _).mp hf
    obtain ⟨hgE, heg⟩ := (mem_outNeighbors _).mp hg
    apply hl f hfE g hgE _ heq
    rcases hef with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases heg with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
    · exact .inl (hx.symm.trans hy)
    · exact (heq.symm ▸ hy' : l f < l e).not_ge hx'.le |>.elim
    · exact (heq.symm ▸ hy' : l e < l f).not_ge hx'.le |>.elim
    · exact .inr (hx.symm.trans hy)

/-- Galvin's argument works on any finite bipartite graph. An ordinary edge
coloring with `n` colors suffices to color the edges from arbitrary lists of size
at least `n`. -/
theorem galvin (hl : IsEdgeColoring E l) (L : X × Y → Finset C)
    (hL : ∀ e ∈ E, n ≤ #(L e)) :
    ∃ c : ∀ e, e ∈ E → C, (∀ e he, c e he ∈ L e) ∧
      ∀ e he f hf, e.1 = f.1 ∨ e.2 = f.2 → c e he = c f hf → e = f := by
  have hk : ∀ A ⊆ E, ∃ M, IsKernel (Prefers l l) A M := by
    intro A hA
    obtain ⟨M, hm⟩ := exists_stableMatching l l A
      (fun e he f hf h ↦ hl e (hA he) f (hA hf) (.inl h))
      (fun e he f hf h ↦ hl e (hA he) f (hA hf) (.inr h))
    exact ⟨M, hm.isKernel l l⟩
  obtain ⟨c, hc, hp⟩ := listColoring_of_kernels (Prefers l l) E L hk
    (fun e he ↦ lt_of_lt_of_le (outdegree_lt E l hl e) (hL e he))
  refine ⟨c, hc, ?_⟩
  intro e he f hf h heq
  rcases lt_trichotomy (l e) (l f) with hlt | hle | hgt
  · rcases h with hx | hy
    · exact (hp e he f hf (.inl ⟨hx, hlt⟩) heq).elim
    · exact (hp f hf e he (.inr ⟨hy.symm, hlt⟩) heq.symm).elim
  · exact hl e he f hf h hle
  · rcases h with hx | hy
    · exact (hp f hf e he (.inl ⟨hx.symm, hgt⟩) heq.symm).elim
    · exact (hp e he f hf (.inr ⟨hy, hgt⟩) heq).elim

/-- The Dinitz theorem. The cyclic Latin square supplies the initial labels. -/
theorem dinitz (L : Fin n × Fin n → Finset C) (hL : ∀ e, n ≤ #(L e)) :
    ∃ c : Fin n × Fin n → C, (∀ e, c e ∈ L e) ∧
      (∀ i, Function.Injective fun j ↦ c (i, j)) ∧
      (∀ j, Function.Injective fun i ↦ c (i, j)) := by
  let label : Fin n × Fin n → Fin n := fun e ↦ e.1 + e.2
  have hl : IsEdgeColoring univ label := by
    rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ (h | h) heq
    · change i = i' at h
      subst i'
      exact Prod.ext rfl (add_left_cancel (show i + j = i + j' from heq))
    · change j = j' at h
      subst j'
      exact Prod.ext (add_right_cancel (show i + j = i' + j from heq)) rfl
  obtain ⟨c, hc, hp⟩ := galvin univ label hl L (fun e _ ↦ hL e)
  refine ⟨fun e ↦ c e (mem_univ _), fun e ↦ hc e _, ?_, ?_⟩
  · intro i j k heq
    exact congrArg Prod.snd (hp (i, j) _ (i, k) _ (.inl rfl) heq)
  · intro j i k heq
    exact congrArg Prod.fst (hp (i, j) _ (k, j) _ (.inr rfl) heq)

/-- The list chromatic number of the square graph is exactly `n`. Natural numbers
as colors suffice to witness sharpness, by giving every cell the list `range k`. -/
theorem dinitz_iff (n k : ℕ) :
    (∀ L : Fin n × Fin n → Finset ℕ, (∀ e, #(L e) = k) →
      ∃ c : Fin n × Fin n → ℕ, (∀ e, c e ∈ L e) ∧
        (∀ i, Function.Injective fun j ↦ c (i, j)) ∧
        (∀ j, Function.Injective fun i ↦ c (i, j))) ↔ n ≤ k := by
  constructor
  · intro h
    obtain ⟨c, hc, hr, -⟩ := h (fun _ ↦ range k) (fun _ ↦ card_range k)
    by_cases hn : n = 0
    · exact hn ▸ Nat.zero_le _
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hcard := card_le_card_of_injOn (fun j ↦ c (i, j))
      (s := univ) (t := range k) (fun j _ ↦ hc (i, j)) (hr i).injOn
    simpa using hcard
  · intro h L hL
    exact dinitz L (fun e ↦ h.trans_eq (hL e).symm)

end Galvin

/-- The example of `K₂,₄` on p. 272, generalized to `K_{t,t^t}`. Each left vertex
has a disjoint list. Every possible set of choices on the left occurs as a right
list, so the two sides can never receive disjoint sets of colors. -/
theorem completeBipartite_obstruction (t : ℕ) :
    ∃ (L : Fin t → Finset (Fin t × Fin t))
      (R : (Fin t → Fin t) → Finset (Fin t × Fin t)),
      (∀ i, #(L i) = t) ∧ (∀ f, #(R f) = t) ∧
        ∀ (c : Fin t → Fin t × Fin t) (d : (Fin t → Fin t) → Fin t × Fin t),
          (∀ i, c i ∈ L i) → (∀ f, d f ∈ R f) → ∃ i f, c i = d f := by
  refine ⟨fun i ↦ univ.image (Prod.mk i), fun f ↦ univ.image fun i ↦ (i, f i), ?_, ?_, ?_⟩
  · intro i
    exact (card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)).trans (card_fin t)
  · intro f
    exact (card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)).trans (card_fin t)
  · intro c d hc hd
    let f := fun i ↦ (c i).2
    obtain ⟨i, -, hi⟩ := mem_image.mp (hd f)
    obtain ⟨j, -, hj⟩ := mem_image.mp (hc i)
    have hfst : (c i).1 = i := congrArg Prod.fst hj.symm
    exact ⟨i, f, (show c i = (i, f i) from Prod.ext hfst rfl).trans hi⟩

end chapter38

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Separating three neighbors on a face

We use Wagner's forbidden-minor criterion as the definition of planarity. A minor model
consists of disjoint connected branch sets, with edges between the prescribed pairs.
The proof below works directly with those branch sets and needs no geometric embedding.
-/

@[expose] public section

namespace chapter39

variable {V : Type*}

/-- A vertex has a neighbor in a given set. -/
def Touches (G : SimpleGraph V) (x : V) (R : Set V) : Prop := ∃ y ∈ R, G.Adj x y

/-- Finite nonempty connected vertex sets, built from points by adjoining neighbors
or taking unions of intersecting connected sets. -/
inductive Region (G : SimpleGraph V) : Set V → Prop
  | point (x : V) : Region G {x}
  | adjoin {R : Set V} {x : V} (hr : Region G R) (hx : Touches G x R) :
      Region G (Insert.insert x R)
  | union {R S : Set V} (hr : Region G R) (hs : Region G S) (h : (R ∩ S).Nonempty) :
      Region G (R ∪ S)

lemma region_singleton (G : SimpleGraph V) (x : V) : Region G {x} := .point x

variable {G : SimpleGraph V} {R A : Set V} {x z a b c : V}

lemma Region.insert (hr : Region G R) (hx : Touches G x R) :
    Region G (Insert.insert x R) := .adjoin hr hx

/-- Two distinct branch sets with an edge between them. -/
def Linked (G : SimpleGraph V) (P Q : Set V) : Prop :=
  Disjoint P Q ∧ ∃ x ∈ P, Touches G x Q

/-- Wagner's characterization, spelling out the ten and nine required edges, respectively.
Edges inside either part of a bipartite minor can be deleted. -/
structure Planar (G : SimpleGraph V) : Prop where
  noK5 : ∀ R Z A B C : Set V, Region G R → Region G Z → Region G A → Region G B →
    Region G C → Linked G Z R → Linked G A R → Linked G B R → Linked G C R →
    Linked G Z A → Linked G Z B → Linked G Z C →
    Linked G A B → Linked G B C → Linked G C A → False
  noK33 : ∀ R Z D A B C : Set V, Region G R → Region G Z → Region G D →
    Region G A → Region G B → Region G C →
    Disjoint R Z → Disjoint R D → Disjoint Z D →
    Disjoint A B → Disjoint A C → Disjoint B C →
    Linked G A R → Linked G B R → Linked G C R →
    Linked G A Z → Linked G B Z → Linked G C Z →
    Linked G A D → Linked G B D → Linked G C D → False

/-- A direct edge, or a connection via a region contained in the interior `U`. -/
private def Bridge (G : SimpleGraph V) (U : Set V) (a b : V) (D : Set V) : Prop :=
  D ⊆ U ∧ ((D = ∅ ∧ G.Adj a b) ∨ (Region G D ∧ Touches G a D ∧ Touches G b D))

variable {U D E : Set V}

private lemma Bridge.start (h : Bridge G U a b D) : Region G (insert a D) := by
  rcases h.2 with ⟨rfl, _⟩ | ⟨hr, ha, _⟩
  · simpa using region_singleton G a
  exact hr.insert ha

private lemma Bridge.finish (h : Bridge G U a b D) : Touches G b (insert a D) := by
  rcases h.2 with ⟨_, hab⟩ | ⟨_, _, y, hy, hby⟩
  · exact ⟨a, Set.mem_insert _ _, hab.symm⟩
  exact ⟨y, Set.mem_insert_of_mem _ hy, hby⟩

lemma Touches.mono (h : Touches G a D) (hs : D ⊆ E) : Touches G a E := by
  obtain ⟨x, hx, hax⟩ := h
  exact ⟨x, hs hx, hax⟩

/-- Two intersecting bridges between consecutive pairs yield a common region. -/
private lemma Bridge.meet (h : Bridge G U a b D) (h' : Bridge G U b c E)
    (hne : ¬ Disjoint D E) :
    ∃ B ⊆ U, Region G B ∧ Touches G a B ∧ Touches G b B ∧ Touches G c B := by
  obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hne
  rcases h.2 with ⟨rfl, _⟩ | ⟨hd, ha, hb⟩
  · exact (Set.notMem_empty _ hx).elim
  rcases h'.2 with ⟨rfl, _⟩ | ⟨he, _, hc⟩
  · exact (Set.notMem_empty _ hx').elim
  exact ⟨D ∪ E, Set.union_subset h.1 h'.1, hd.union he ⟨x, hx, hx'⟩,
    ha.mono Set.subset_union_left, hb.mono Set.subset_union_left,
    hc.mono Set.subset_union_right⟩

/-- When no bridge connects the first two neighbors, collect all interior regions
reachable from the first. The third neighbor and the center form the separating pair. -/
private lemma separate (hz : z ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : ∀ x, x ∈ U ↔ x ∈ A ∧ x ≠ z ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c)
    (hn : ¬ ∃ D, Bridge G U a b D) :
    ∃ S T : Set V, S ⊂ A ∧ T ⊂ A ∧ A = S ∪ T ∧ S ∩ T = {z, c} ∧
      ∀ u ∈ S, ∀ v ∈ T, G.Adj u v → u ∈ T ∨ v ∈ S := by
  let B := {x | x = a ∨ ∃ D ⊆ U, Region G D ∧ Touches G a D ∧ x ∈ D}
  have hBa : a ∈ B := Or.inl rfl
  have hmem {x} (hx : x ∈ B) : x ∈ A ∧ x ≠ z ∧ x ≠ b ∧ x ≠ c := by
    rcases hx with rfl | ⟨D, hd, _, _, hx⟩
    · exact ⟨ha, hza.symm, hab, hac⟩
    obtain ⟨hx, hxz, _, hxb, hxc⟩ := (hu x).mp (hd hx)
    exact ⟨hx, hxz, hxb, hxc⟩
  have hstep {x y} (hx : x ∈ B) (hy : y ∈ A) (hyz : y ≠ z) (hyc : y ≠ c)
      (hxy : G.Adj x y) : y ∈ B := by
    by_cases hya : y = a
    · exact Or.inl hya
    have hyb : y ≠ b := by
      rintro rfl
      apply hn
      rcases hx with rfl | ⟨D, hd, hr, ht, hx⟩
      · exact ⟨∅, Set.empty_subset _, Or.inl ⟨rfl, hxy⟩⟩
      exact ⟨D, hd, Or.inr ⟨hr, ht, x, hx, hxy.symm⟩⟩
    have hU := (hu y).mpr ⟨hy, hyz, hya, hyb, hyc⟩
    right
    rcases hx with rfl | ⟨D, hd, hr, ht, hx⟩
    · exact ⟨{y}, Set.singleton_subset_iff.mpr hU, .point y, ⟨y, rfl, hxy⟩, rfl⟩
    exact ⟨insert y D, Set.insert_subset hU hd, hr.insert ⟨x, hx, hxy.symm⟩,
      ht.mono (Set.subset_insert _ _), Set.mem_insert _ _⟩
  have hpair : {z, c} ⊆ A \ B := by
    rintro x (rfl | hx)
    · exact ⟨hz, fun he => (hmem he).2.1 rfl⟩
    obtain rfl : x = c := hx
    exact ⟨hc, fun he => (hmem he).2.2.2 rfl⟩
  refine ⟨B ∪ {z, c}, A \ B, ⟨?_, ?_⟩, ⟨Set.sdiff_subset, ?_⟩, ?_, ?_, ?_⟩
  · exact Set.union_subset (fun _ hx => (hmem hx).1) (hpair.trans Set.sdiff_subset)
  · intro hs
    rcases hs hb with hx | hx
    · exact (hmem hx).2.2.1 rfl
    simp [hzb.symm, hbc] at hx
  · exact fun h => (h ha).2 hBa
  · ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    have h₁ : x ∈ B → x ∈ A := fun h => (hmem h).1
    have h₂ : x ∈ ({z, c} : Set V) → x ∈ A := fun h => (hpair h).1
    tauto
  · ext x
    exact ⟨fun h => h.1.resolve_left h.2.2, fun h => ⟨Or.inr h, hpair h⟩⟩
  · intro u hu' v hv huv
    rcases hu' with hu' | hu'
    · right
      by_cases hv' : v ∈ ({z, c} : Set V)
      · exact Or.inr hv'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv'
      exact Or.inl (hstep hu' hv.1 hv'.1 hv'.2 huv)
    exact Or.inl (hpair hu')

private lemma link_point (hx : x ∉ D) (ht : Touches G x D) : Linked G {x} D :=
  ⟨Set.disjoint_singleton_left.mpr hx, x, rfl, ht⟩

private lemma link_edge (h : G.Adj x z) : Linked G {x} {z} :=
  link_point (show x ≠ z from h.ne) ⟨z, rfl, h⟩

private lemma link_insert (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b) (hd : Disjoint D E)
    (h : Bridge G U a b D) (he : E ⊆ U) : Linked G (insert b E) (insert a D) := by
  refine ⟨Set.disjoint_left.mpr ?_, b, Set.mem_insert _ _, h.finish⟩
  rintro x (rfl | hx) (hxa | hxd)
  · exact hab hxa.symm
  · exact hb (h.1 hxd)
  · exact ha (hxa ▸ he hx)
  · exact Set.disjoint_left.mp hd hxd hx

/-- Among three neighbors of a boundary vertex `z` which also touch the exterior region
`R`, one is the other endpoint of a separating pair. If every pair of neighbors can
be linked in the interior, intersecting bridges give a `K₃,₃` minor and disjoint bridges
give a `K₅` minor. -/
theorem boundary_split (hp : Planar G) (hr : Region G R) (hd : Disjoint A R)
    (hz : z ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (tz : Touches G z R) (ta : Touches G a R) (tb : Touches G b R) (tc : Touches G c R) :
    ∃ w ∈ ({a, b, c} : Set V), ∃ S T : Set V,
      S ⊂ A ∧ T ⊂ A ∧ A = S ∪ T ∧ S ∩ T = {z, w} ∧
        ∀ u ∈ S, ∀ v ∈ T, G.Adj u v → u ∈ T ∨ v ∈ S := by
  let U := {x | x ∈ A ∧ x ≠ z ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c}
  have hu : U ⊆ A := fun _ h => h.1
  have nua : a ∉ U := fun h => h.2.2.1 rfl
  have nub : b ∉ U := fun h => h.2.2.2.1 rfl
  have nuc : c ∉ U := fun h => h.2.2.2.2 rfl
  have nuz : z ∉ U := fun h => h.2.1 rfl
  have nr {x} (hx : x ∈ A) : x ∉ R := Set.disjoint_left.mp hd hx
  have hno (D : Set V) (hD : D ⊆ U) (hreg : Region G D)
      (h₁ : Touches G a D) (h₂ : Touches G b D) (h₃ : Touches G c D) : False :=
    hp.noK33 R {z} D {a} {b} {c} hr (.point _) hreg (.point _) (.point _) (.point _)
      (Set.disjoint_singleton_right.mpr (nr hz)) (hd.mono_left (hD.trans hu)).symm
      (Set.disjoint_singleton_left.mpr fun h => nuz (hD h))
      (Set.disjoint_singleton.mpr hab) (Set.disjoint_singleton.mpr hac)
      (Set.disjoint_singleton.mpr hbc)
      (link_point (nr ha) ta) (link_point (nr hb) tb) (link_point (nr hc) tc)
      (link_edge hza.symm) (link_edge hzb.symm) (link_edge hzc.symm)
      (link_point (fun h => nua (hD h)) h₁) (link_point (fun h => nub (hD h)) h₂)
      (link_point (fun h => nuc (hD h)) h₃)
  by_cases pab : ∃ D, Bridge G U a b D
  swap
  · exact ⟨c, by simp, separate hz ha hb hc hza.ne hzb.ne hab hac hbc (fun _ => Iff.rfl) pab⟩
  by_cases pbc : ∃ E, Bridge G U b c E
  swap
  · exact ⟨a, by simp, separate hz hb hc ha hzb.ne hzc.ne hbc hab.symm hac.symm
      (U := U) (by intro x; simp only [U, Set.mem_ofPred_eq]; tauto) pbc⟩
  by_cases pca : ∃ F, Bridge G U c a F
  swap
  · exact ⟨b, by simp, separate hz hc ha hb hzc.ne hza.ne hac.symm hbc.symm hab
      (U := U) (by intro x; simp only [U, Set.mem_ofPred_eq]; tauto) pca⟩
  obtain ⟨D, hD⟩ := pab
  obtain ⟨E, hE⟩ := pbc
  obtain ⟨F, hF⟩ := pca
  have hDE : Disjoint D E := by
    by_contra hn
    obtain ⟨X, hX, hreg, h₁, h₂, h₃⟩ := hD.meet hE hn
    exact hno X hX hreg h₁ h₂ h₃
  have hEF : Disjoint E F := by
    by_contra hn
    obtain ⟨X, hX, hreg, h₂, h₃, h₁⟩ := hE.meet hF hn
    exact hno X hX hreg h₁ h₂ h₃
  have hFD : Disjoint F D := by
    by_contra hn
    obtain ⟨X, hX, hreg, h₃, h₁, h₂⟩ := hF.meet hD hn
    exact hno X hX hreg h₁ h₂ h₃
  have left {x : V} {Y : Set V} (hx : x ∈ A) (hy : Y ⊆ U) (ht : Touches G x R) :
      Linked G (insert x Y) R :=
    ⟨hd.mono_left (Set.insert_subset hx (hy.trans hu)), x, Set.mem_insert _ _, ht⟩
  have right {x : V} {Y : Set V} (hx : G.Adj z x) (hy : Y ⊆ U) :
      Linked G {z} (insert x Y) := by
    refine link_point ?_ ⟨x, Set.mem_insert _ _, hx⟩
    exact fun h => nuz (hy (h.resolve_left hx.ne))
  exact (hp.noK5 R {z} (insert a D) (insert c F) (insert b E)
    hr (.point _) hD.start hF.start hE.start (link_point (nr hz) tz)
    (left ha hD.1 ta) (left hc hF.1 tc) (left hb hE.1 tb)
    (right hza hD.1) (right hzc hF.1) (right hzb hE.1)
    (link_insert nuc nua hac.symm hFD hF hD.1)
    (link_insert nub nuc hbc hEF hE hF.1)
    (link_insert nua nub hab hDE hD hE.1)).elim

end chapter39

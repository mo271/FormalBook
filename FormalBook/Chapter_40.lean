/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import FormalBook.Ch40.Comb
public import FormalBook.Ch40.Diagonal
public import FormalBook.Ch40.Square
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# How to guard a museum

Fisk's proof, starting with a triangulation. We split along a diagonal, permute
the three colors on one side, then glue. The smallest color class sees the entire
union of closed triangles, including the boundary. The last section uses the
sliding-line lemma to triangulate under explicit corner and Jordan separation
hypotheses. The comb construction gives a family of sharp examples.
-/

@[expose] public section

namespace chapter40

open Finset

variable {V : Type*}

/-- The vertices used on one side of a cut. -/
def vertices (T : Set (Finset V)) : Set V := {x | ∃ t ∈ T, x ∈ t}

/-- A side of at least one of the triangles. -/
def Side (T : Set (Finset V)) (u v : V) : Prop :=
  u ≠ v ∧ ∃ t ∈ T, u ∈ t ∧ v ∈ t

/-- The recursive structure of a triangulation. A cut has exactly its endpoints
in common between the two pieces. No planarity assumptions are needed here. -/
inductive Triangulated : Set (Finset V) → Prop
  | triangle (t : Finset V) (ht : #t = 3) : Triangulated {t}
  | glue {S T : Set (Finset V)} {u v : V}
      (left : Triangulated S) (right : Triangulated T)
      (hs : Side S u v) (ht : Side T u v)
      (cut : ∀ x ∈ vertices S, x ∈ vertices T → x = u ∨ x = v) :
      Triangulated (S ∪ T)

/-- A coloring of the walls and diagonals is proper exactly when it is injective
on the three corners of every triangle. -/
def Proper (T : Set (Finset V)) (c : V → Fin 3) : Prop :=
  ∀ t ∈ T, Set.InjOn c ↑t

lemma Proper.ne {T : Set (Finset V)} {c : V → Fin 3} (hc : Proper T c)
    {u v : V} (h : Side T u v) : c u ≠ c v := by
  obtain ⟨hne, t, ht, hu, hv⟩ := h
  exact fun e ↦ hne (hc t ht hu hv e)

private lemma align {a b c d : Fin 3} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ e : Equiv.Perm (Fin 3), e a = c ∧ e b = d := by
  let f := Equiv.swap a c
  have ha : f a = c := Equiv.swap_apply_left a c
  have hb : c ≠ f b := fun h ↦ hab (f.injective (ha.trans h))
  exact ⟨f.trans (Equiv.swap (f b) d), by
    change Equiv.swap (f b) d (f a) = c
    rw [ha, Equiv.swap_apply_of_ne_of_ne hb hcd], Equiv.swap_apply_left _ _⟩

/-- Fisk's claim. Every such triangulation is 3-colorable. -/
theorem Triangulated.colorable {T : Set (Finset V)} (h : Triangulated T) :
    ∃ c : V → Fin 3, Proper T c := by
  classical
  induction h with
  | triangle t ht =>
    let e := Fintype.equivFinOfCardEq (show Fintype.card t = 3 by simpa using ht)
    refine ⟨fun x ↦ if hx : x ∈ t then e ⟨x, hx⟩ else 0, ?_⟩
    rintro s (rfl : s = t) x (hx : x ∈ s) y (hy : y ∈ s) he
    simp only [dite_eq_left hx, dite_eq_left hy] at he
    exact congrArg Subtype.val (e.injective he)
  | @glue S T u v _ _ hs ht cut ihs iht =>
    obtain ⟨c, hc⟩ := ihs
    obtain ⟨d, hd⟩ := iht
    obtain ⟨e, hu, hv⟩ := align (hd.ne ht) (hc.ne hs)
    let f := fun x ↦ if x ∈ vertices S then c x else e (d x)
    have h₁ (x : V) (hx : x ∈ vertices S) : f x = c x := by simp [f, hx]
    have h₂ (x : V) (hx : x ∈ vertices T) : f x = e (d x) := by
      by_cases h : x ∈ vertices S
      · rw [h₁ x h]
        rcases cut x h hx with rfl | rfl
        · exact hu.symm
        · exact hv.symm
      · simp [f, h]
    refine ⟨f, ?_⟩
    rintro t (h | h) x hx y hy he
    · rw [h₁ x ⟨t, h, hx⟩, h₁ y ⟨t, h, hy⟩] at he
      exact hc t h hx hy he
    · rw [h₂ x ⟨t, h, hx⟩, h₂ y ⟨t, h, hy⟩] at he
      exact hd t h hx hy (e.injective he)

lemma Triangulated.card_face {T : Set (Finset V)} (h : Triangulated T) :
    ∀ t ∈ T, #t = 3 := by
  induction h with
  | triangle t ht => simpa
  | glue _ _ _ _ _ ih₁ ih₂ => exact fun t ht ↦ ht.elim (ih₁ t) (ih₂ t)

variable {T : Set (Finset V)}

/-- In a convex hall a guard at any point can see every other point. -/
theorem convex_hall {P : Set Point} (h : Convex ℝ P) {g : Point} (hg : g ∈ P) :
    ∀ z ∈ P, segment ℝ g z ⊆ P := fun _ hz ↦ h.segment_subset hg hz

/-- A triangulation of a polygon with `n` corners has exactly `n - 2` faces. -/
theorem Triangulated.face_count (h : Triangulated T) :
    T.Finite ∧ (vertices T).Finite ∧ T.ncard + 2 = (vertices T).ncard := by
  induction h with
  | triangle t ht =>
    have hv : vertices {t} = (t : Set V) := by ext; simp [vertices]
    rw [hv]
    exact ⟨Set.finite_singleton _, t.finite_toSet, by simp [ht]⟩
  | @glue S T u v left right hs ht cut ihs iht =>
    obtain ⟨fs, vs, es⟩ := ihs
    obtain ⟨ft, vt, et⟩ := iht
    have hu : vertices (S ∪ T) = vertices S ∪ vertices T := by
      ext x
      simp only [vertices, Set.mem_ofPred, Set.mem_union]
      grind
    have hi : vertices S ∩ vertices T = {u, v} := by
      obtain ⟨_, s, hss, usu, vsv⟩ := hs
      obtain ⟨_, t, htt, utu, vtv⟩ := ht
      ext x
      constructor
      · exact fun hx ↦ cut x hx.1 hx.2
      · rintro (rfl | rfl)
        · exact ⟨⟨s, hss, usu⟩, ⟨t, htt, utu⟩⟩
        · exact ⟨⟨s, hss, vsv⟩, ⟨t, htt, vtv⟩⟩
    have hd : Disjoint S T := by
      apply Set.disjoint_left.mpr
      intro t hts htt
      have ht' : (t : Set V) ⊆ vertices S ∩ vertices T :=
        fun x hx ↦ ⟨⟨t, hts, hx⟩, ⟨t, htt, hx⟩⟩
      have hle := Set.ncard_le_ncard ht' (vs.inter_of_left _)
      rw [Set.ncard_coe_finset, left.card_face t hts, hi, Set.ncard_pair hs.1] at hle
      omega
    rw [hu]
    refine ⟨fs.union ft, vs.union vt, ?_⟩
    have hcard := Set.ncard_union_add_ncard_inter _ _ vs vt
    rw [hi, Set.ncard_pair hs.1] at hcard
    rw [Set.ncard_union_eq hd fs ft]
    omega

/-- A smallest color class meets every triangle. -/
theorem Triangulated.guardsOn (h : Triangulated T) (s : Finset V)
    (hs : vertices T ⊆ ↑s) :
    ∃ g : Finset V, g ⊆ s ∧ #g ≤ #s / 3 ∧ ∀ t ∈ T, ∃ v ∈ g, v ∈ t := by
  obtain ⟨c, hc⟩ := h.colorable
  have hn : #s < #(univ : Finset (Fin 3)) * (#s / 3 + 1) := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, hsmall⟩ := exists_card_fiber_lt_of_card_lt_mul (f := c) hn
  refine ⟨_, filter_subset _ _, Nat.le_of_lt_succ hsmall, fun t ht ↦ ?_⟩
  have hsurj := surjOn_of_injOn_of_card_le (s := t) (t := univ) c
    (fun _ _ ↦ mem_univ _) (hc t ht) (by simp [h.card_face t ht])
  obtain ⟨v, hv, hva⟩ := hsurj ha
  exact ⟨v, mem_filter.mpr ⟨hs ⟨t, ht, hv⟩, hva⟩, hv⟩

/-- The geometric museum is the union of the closed triangles. -/
def museum (p : V → ℝ × ℝ) (T : Set (Finset V)) : Set (ℝ × ℝ) :=
  {z | ∃ t ∈ T, z ∈ convexHull ℝ (p '' (t : Set V))}

/-- The art gallery bound for a museum supplied with a triangulation.
Visibility means the entire line segment stays inside the museum. -/
theorem art_gallery [Fintype V] (p : V → ℝ × ℝ) (h : Triangulated T) :
    ∃ g : Finset V, #g ≤ Fintype.card V / 3 ∧
      (∀ v ∈ g, p v ∈ museum p T) ∧
      ∀ z ∈ museum p T, ∃ v ∈ g, segment ℝ (p v) z ⊆ museum p T := by
  classical
  obtain ⟨g, _, hg, hit⟩ := h.guardsOn univ (by simp)
  rw [card_univ] at hg
  refine ⟨{v ∈ g | p v ∈ museum p T}, (card_filter_le _ _).trans hg,
    fun _ hv ↦ (mem_filter.mp hv).2, ?_⟩
  rintro z ⟨t, ht, hz⟩
  obtain ⟨v, hv, hvt⟩ := hit t ht
  have hp : p v ∈ convexHull ℝ (p '' (t : Set V)) :=
    subset_convexHull ℝ _ ⟨v, hvt, rfl⟩
  exact ⟨v, mem_filter.mpr ⟨hv, t, ht, hp⟩,
    fun _ hw ↦ ⟨t, ht, (convex_convexHull ℝ _).segment_subset hp hz hw⟩⟩

/-! ## From diagonal cuts to triangulations

The induction is parameterized by a family of polygonal regions. Its geometric
inputs are the availability of a convex corner and the Jordan separation property
for *any* internal diagonal. The existence of such a diagonal is proved by sliding
the opposite side of the corner triangle in `ConvexCorner.diagonal`.
-/

/-- A polygonal piece records its original corners and its closed floor area. -/
structure Piece where
  /-- The original corners belonging to this piece. -/
  corners : Finset Point
  /-- The floor area, including its boundary. -/
  floor : Set Point

/-- Two corners joined along the boundary. -/
def Piece.wall (D : Piece) (a b : Point) : Prop :=
  a ∈ D.corners ∧ b ∈ D.corners ∧ a ≠ b ∧ segment ℝ a b ⊆ frontier D.floor ∧
    ∀ z ∈ D.corners, z ∉ openSegment ℝ a b

/-- The properties used when a diagonal separates a polygon. Both sides retain
the diagonal, and every old boundary edge is inherited by one of the sides. -/
structure Cut (D E F : Piece) (a b : Point) : Prop where
  left : E.corners ⊂ D.corners
  right : F.corners ⊂ D.corners
  common : ∀ x ∈ E.corners, x ∈ F.corners → x = a ∨ x = b
  cover : D.floor = E.floor ∪ F.floor
  leftWall : E.wall a b
  rightWall : F.wall a b
  inheritWall : ∀ u v, D.wall u v → E.wall u v ∨ F.wall u v

/-- Geometric inputs to the polygon induction. -/
structure PolygonFamily (𝒟 : Set Piece) : Prop where
  corner : ∀ D ∈ 𝒟, (#D.corners = 3 ∧ D.floor = convexHull ℝ (D.corners : Set Point)) ∨
    ∃ A B C, Nonempty (ConvexCorner D.corners D.floor A B C)
  separate : ∀ D ∈ 𝒟, ∀ a ∈ D.corners, ∀ b ∈ D.corners, a ≠ b →
    openSegment ℝ a b ⊆ interior D.floor → ∃ E ∈ 𝒟, ∃ F ∈ 𝒟, Cut D E F a b

/-- Every piece in the family can be triangulated using its own corners. -/
theorem PolygonFamily.triangulate {𝒟 : Set Piece} (h : PolygonFamily 𝒟) (D : Piece)
    (hD : D ∈ 𝒟) :
    ∃ T : Set (Finset Point), Triangulated T ∧ vertices T ⊆ D.corners ∧
      D.floor = museum id T ∧ ∀ a b, D.wall a b → Side T a b := by
  induction D using (measure (fun D : Piece ↦ #D.corners)).wf.induction with
  | h D ih =>
    rcases h.corner D hD with ⟨h₃, he⟩ | ⟨A, B, C, ⟨hc⟩⟩
    · refine ⟨{D.corners}, .triangle _ h₃, ?_, ?_, ?_⟩
      · simp [vertices]
      · simpa [museum] using he
      · exact fun a b hw ↦ ⟨hw.2.2.1, D.corners, rfl, hw.1, hw.2.1⟩
    have diag : ∃ a b, ∃ E ∈ 𝒟, ∃ F ∈ 𝒟, Cut D E F a b := by
      rcases hc.diagonal with hbc | ⟨z, hz, hza, _, _, haz⟩
      · have hne : B ≠ C := by
          intro e
          have := hc.xB.symm.trans ((congrArg hc.x e).trans hc.xC)
          exact one_ne_zero this
        exact ⟨B, C, h.separate D hD B hc.memB C hc.memC hne hbc⟩
      · exact ⟨A, z, h.separate D hD A hc.memA z hz hza.symm haz⟩
    obtain ⟨a, b, E, hE, F, hF, cut⟩ := diag
    obtain ⟨S, hs, hse, he, ws⟩ := ih E (card_lt_card cut.left) hE
    obtain ⟨T, ht, htf, hf, wt⟩ := ih F (card_lt_card cut.right) hF
    refine ⟨S ∪ T, .glue hs ht (ws _ _ cut.leftWall) (wt _ _ cut.rightWall)
      (fun x hx hy ↦ cut.common x (hse hx) (htf hy)), ?_, ?_, ?_⟩
    · rintro x ⟨t, hst | hst, hx⟩
      · exact cut.left.1 (hse ⟨t, hst, hx⟩)
      · exact cut.right.1 (htf ⟨t, hst, hx⟩)
    · rw [cut.cover, he, hf]
      ext x
      simp only [museum, Set.mem_union, Set.mem_ofPred_eq]
      grind
    · intro u v hw
      rcases cut.inheritWall u v hw with hw' | hw'
      · obtain ⟨hne, t, hs', hu, hv⟩ := ws u v hw'
        exact ⟨hne, t, .inl hs', hu, hv⟩
      · obtain ⟨hne, t, ht', hu, hv⟩ := wt u v hw'
        exact ⟨hne, t, .inr ht', hu, hv⟩

/-- At most `⌊n / 3⌋` guards chosen from the `n` corners see every point. -/
theorem PolygonFamily.guard {𝒟 : Set Piece} (h : PolygonFamily 𝒟) (D : Piece) (hD : D ∈ 𝒟) :
    ∃ g : Finset Point, g ⊆ D.corners ∧ #g ≤ #D.corners / 3 ∧
      (∀ v ∈ g, v ∈ D.floor) ∧ ∀ z ∈ D.floor, ∃ v ∈ g, segment ℝ v z ⊆ D.floor := by
  classical
  obtain ⟨T, ht, hs, he, _⟩ := h.triangulate D hD
  obtain ⟨g, hsub, hg, hit⟩ := ht.guardsOn D.corners hs
  rw [he]
  refine ⟨{v ∈ g | v ∈ museum id T}, (filter_subset _ _).trans hsub,
    (card_filter_le _ _).trans hg, fun _ hv ↦ (mem_filter.mp hv).2, ?_⟩
  rintro z ⟨t, hmem, hz⟩
  obtain ⟨v, hv, hvt⟩ := hit t hmem
  have hp : v ∈ convexHull ℝ (id '' (t : Set Point)) := subset_convexHull ℝ _ ⟨v, hvt, rfl⟩
  exact ⟨v, mem_filter.mpr ⟨hv, t, hmem, hp⟩,
    fun _ hw ↦ ⟨t, hmem, (convex_convexHull ℝ _).segment_subset hp hz hw⟩⟩

end chapter40

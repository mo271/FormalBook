/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalBook.Ch40.Diagonal

/-!
# A convex corner of the unit square

This example checks the hypotheses of the sliding-line lemma on a quadrilateral.
-/

public section

namespace chapter40

open Set

/-- At the origin, the two affine coordinates are the usual coordinate projections. -/
theorem square_corner :
    Nonempty (ConvexCorner {(0, 0), (1, 0), (0, 1), (1, 1)}
      (Icc 0 1 ×ˢ Icc 0 1) (0, 0) (1, 0) (0, 1)) := by
  refine ⟨{
    memA := by simp
    memB := by simp
    memC := by simp
    closed := isClosed_Icc.prod isClosed_Icc
    x := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
    y := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
    xA := rfl
    yA := rfl
    xB := rfl
    yB := rfl
    xC := rfl
    yC := rfl
    nearA := ?_
    sides := ?_
    wall := ?_ }⟩
  · intro ε hε
    let d := min (ε / 3) (1 / 2)
    have h : 0 < d := lt_min (by linarith) (by linarith)
    have h' : d < 1 := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨(d, d), ?_, h, h, ?_⟩
    · rw [interior_prod_eq, interior_Icc]
      exact ⟨⟨h, h'⟩, ⟨h, h'⟩⟩
    · change d + d < ε
      linarith [show d ≤ ε / 3 from min_le_left _ _]
  · intro z hz _ he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rw [h] at he
      change (1 : ℝ) + 1 ≤ 1 at he
      linarith
  · intro z hz _ hx hy h
    change 0 < z.1 at hx
    change 0 < z.2 at hy
    change z.1 + z.2 ≤ 1 at h
    exfalso
    apply hz.2
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨hx, show z.1 < 1 by linarith⟩, ⟨hy, show z.2 < 1 by linarith⟩⟩

end chapter40

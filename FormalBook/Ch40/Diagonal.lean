/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finding a diagonal by sliding a line

Use affine coordinates at a convex corner `A`, with adjacent vertices `B` and `C`
on the unit coordinate axes. A wall meeting the open angle below or on `BC` must
have an endpoint in the open angle at least as close to `A`, measured by `x + y`.
Thus the region below the first such vertex is free of boundary points.
-/

namespace chapter40

/-- A point in the real coordinate plane. -/
abbrev Point := ℝ × ℝ

/-- Local geometry of a convex corner. In the closed triangle `ABC`, the two
coordinate axes are the adjacent walls. Other vertices cannot lie on them and
no other wall can cross them. The case where `BC` itself is a wall is excluded. -/
structure ConvexCorner (V : Finset Point) (P : Set Point) (A B C : Point) where
  memA : A ∈ V
  memB : B ∈ V
  memC : C ∈ V
  closed : IsClosed P
  /-- The affine coordinate taking value one at `B` and zero at `A` and `C`. -/
  x : Point →ᵃ[ℝ] ℝ
  /-- The affine coordinate taking value one at `C` and zero at `A` and `B`. -/
  y : Point →ᵃ[ℝ] ℝ
  xA : x A = 0
  yA : y A = 0
  xB : x B = 1
  yB : y B = 0
  xC : x C = 0
  yC : y C = 1
  nearA : ∀ ε : ℝ, 0 < ε →
    ∃ z ∈ interior P, 0 < x z ∧ 0 < y z ∧ x z + y z < ε
  sides : ∀ z ∈ V, min (x z) (y z) = 0 → x z + y z ≤ 1 → z = A ∨ z = B ∨ z = C
  wall : ∀ z ∈ frontier P, z ∉ V → 0 < x z → 0 < y z → x z + y z ≤ 1 →
    ∃ u ∈ V, ∃ v ∈ V, z ∈ openSegment ℝ u v ∧ u ≠ A ∧ v ≠ A ∧
      (u = B ∨ u = C → v ≠ B ∧ v ≠ C) ∧
      ∀ w ∈ openSegment ℝ u v, x w + y w ≤ 1 → min (x w) (y w) ≠ 0

namespace ConvexCorner

variable {V : Finset Point} {P : Set Point} {A B C : Point}
variable (h : ConvexCorner V P A B C) {u v w z : Point}

private lemma affine_eval (f : Point →ᵃ[ℝ] ℝ) (u v : Point) {a b : ℝ} (hab : a + b = 1) :
    f (a • u + b • v) = a * f u + b * f v := by
  have he := f.apply_lineMap u v b
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    show 1 - b = a by linarith] at he
  exact he

/-- Height in the normalized coordinates. The moving line is a level set of height. -/
def height : Point →ᵃ[ℝ] ℝ := h.x + h.y

private lemma between (hz : z ∈ openSegment ℝ u v)
    (hw : w ∈ segment ℝ u z) (hne : w ≠ u) : w ∈ openSegment ℝ u v := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hw
  have hd' : 0 < d := hd.lt_of_ne (by
    intro he
    rw [← he, add_zero] at hcd
    exact hne (by simp [← he, hcd]))
  refine ⟨c + d * a, d * b, add_pos_of_nonneg_of_pos hc (mul_pos hd' ha), mul_pos hd' hb,
    ?_, ?_⟩
  · rw [add_assoc, ← mul_add, hab, mul_one, hcd]
  · rw [add_smul, mul_smul, mul_smul, smul_add, add_assoc]

/-- An endpoint of a wall at no greater height cannot have left the closed
angle. Otherwise continuity forces a crossing of one of the adjacent sides. -/
private lemma endpoint_nonneg (hz : z ∈ openSegment ℝ u v)
    (hx : 0 < h.x z) (hy : 0 < h.y z) (h₁ : h.height z ≤ 1)
    (hwall : ∀ w ∈ openSegment ℝ u v, h.height w ≤ 1 → min (h.x w) (h.y w) ≠ 0)
    (hu : h.height u ≤ h.height z) : 0 ≤ min (h.x u) (h.y u) := by
  by_contra! hneg
  have hc : Continuous (fun w ↦ min (h.x w) (h.y w)) :=
    h.x.continuous_of_finiteDimensional.min h.y.continuous_of_finiteDimensional
  obtain ⟨w, hw, he⟩ := (convex_segment u z).isPreconnected.intermediate_value
    (left_mem_segment ℝ u z) (right_mem_segment ℝ u z) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (min (h.x u) (h.y u)) (min (h.x z) (h.y z)) from
      ⟨hneg.le, le_min hx.le hy.le⟩)
  have hw' : w ≠ u := fun e ↦ hneg.ne (e ▸ he)
  refine hwall w (between hz hw hw') ?_ he
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  rw [affine_eval _ _ _ hab]
  exact (add_le_add (mul_le_of_le_one_right ha (hu.trans h₁))
    (mul_le_of_le_one_right hb h₁)).trans_eq hab


/-- If a boundary point obstructs the slide, so does a vertex. -/
theorem frontier_vertex (hz : z ∈ frontier P)
    (hx : 0 < h.x z) (hy : 0 < h.y z) (h₁ : h.height z ≤ 1) :
    ∃ t ∈ V, 0 < h.x t ∧ 0 < h.y t ∧ h.height t ≤ h.height z := by
  by_cases hv : z ∈ V
  · exact ⟨z, hv, hx, hy, le_rfl⟩
  obtain ⟨u, hu, v, hv, hw, huA, hvA, hbc, hwall⟩ := h.wall z hz hv hx hy h₁
  by_contra! hno
  have endpoint (t : Point) (ht : t ∈ V) (htA : t ≠ A)
      (ht' : h.height t ≤ h.height z) (hm : 0 ≤ min (h.x t) (h.y t)) :
      h.height t = h.height z ∧ (t = B ∨ t = C) := by
    rcases hm.eq_or_lt with he | hp
    · have hside := (h.sides t ht he.symm (ht'.trans h₁)).resolve_left htA
      refine ⟨le_antisymm ht' (h₁.trans ?_), hside⟩
      rcases hside with rfl | rfl
      · change 1 ≤ h.x t + h.y t
        rw [h.xB, h.yB, add_zero]
      · change 1 ≤ h.x t + h.y t
        rw [h.xC, h.yC, zero_add]
    · exact (hno t ht (lt_min_iff.mp hp).1 (lt_min_iff.mp hp).2).not_ge ht' |>.elim
  have ucase (hu' : h.height u ≤ h.height z) := endpoint u hu huA hu'
    (h.endpoint_nonneg hw hx hy h₁ hwall hu')
  have vcase (hv' : h.height v ≤ h.height z) := endpoint v hv hvA hv'
    (h.endpoint_nonneg (by rwa [openSegment_symm]) hx hy h₁
      (fun w hmem ↦ hwall w (by rwa [openSegment_symm])) hv')
  have hzu : h.height z ≤ h.height u :=
    le_of_not_gt fun hu' ↦ hu'.ne (ucase hu'.le).1
  have hzv : h.height z ≤ h.height v :=
    le_of_not_gt fun hv' ↦ hv'.ne (vcase hv'.le).1
  obtain ⟨a, b, ha, hb, hab, he⟩ := hw
  have heq : a * (h.height u - h.height z) + b * (h.height v - h.height z) = 0 := by
    have hh := affine_eval h.height u v hab
    rw [he] at hh
    linarith [congrArg (· * h.height z) hab]
  have hu' : h.height u ≤ h.height z := by
    by_contra! hh
    linarith [mul_pos ha (sub_pos.mpr hh), mul_nonneg hb.le (sub_nonneg.mpr hzv)]
  have hv' : h.height v ≤ h.height z := by
    by_contra! hh
    linarith [mul_pos hb (sub_pos.mpr hh), mul_nonneg ha.le (sub_nonneg.mpr hzu)]
  exact (vcase hv').2.elim (hbc (ucase hu').2).1 (hbc (ucase hu').2).2

/-- Everything strictly below the first vertex lies inside the region. -/
theorem interior_of_clear (hx : 0 < h.x z) (hy : 0 < h.y z) (h₁ : h.height z ≤ 1)
    (hclear : ∀ t ∈ V, 0 < h.x t → 0 < h.y t → h.height z < h.height t) :
    z ∈ interior P := by
  obtain ⟨u, hu, hxu, hyu, hzu⟩ := h.nearA (h.height z) (add_pos hx hy)
  have hc : segment ℝ u z ⊆ interior P ∪ Pᶜ := by
    intro w hw
    by_cases hw' : w ∈ P
    · left
      by_contra he
      have hf : w ∈ frontier P := by rw [h.closed.frontier_eq]; exact ⟨hw', he⟩
      have hwx : 0 < h.x w := ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).affine_preimage h.x
        |>.segment_subset hxu hx) hw
      have hwy : 0 < h.y w := ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).affine_preimage h.y
        |>.segment_subset hyu hy) hw
      have hwz : h.height w ≤ h.height z :=
        ((convex_Iic (𝕜 := ℝ) (h.height z)).affine_preimage h.height
          |>.segment_subset hzu.le le_rfl) hw
      obtain ⟨t, ht, htx, hty, htw⟩ := h.frontier_vertex hf hwx hwy (hwz.trans h₁)
      exact (hclear t ht htx hty).not_ge (htw.trans hwz)
    · exact Or.inr hw'
  have hd : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr fun _ hi hc ↦ hc (interior_subset hi)
  exact (convex_segment u z).isPreconnected.subset_left_of_subset_union
    isOpen_interior h.closed.isOpen_compl hd hc ⟨u, left_mem_segment _ _ _, hu⟩
    (right_mem_segment _ _ _)


include h in
/-- **Diagonal lemma.** Slide the line through `BC` towards `A`. When there is no
vertex in the open angle on or below `BC`, its open segment is interior.
Otherwise a vertex `Z` of minimum height gives an interior diagonal from `A`. -/
theorem diagonal :
    openSegment ℝ B C ⊆ interior P ∨
      ∃ Z ∈ V, Z ≠ A ∧ Z ≠ B ∧ Z ≠ C ∧ openSegment ℝ A Z ⊆ interior P := by
  classical
  let S := V.filter (fun t ↦ 0 < h.x t ∧ 0 < h.y t ∧ h.height t ≤ 1)
  by_cases hs : S.Nonempty
  · right
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image S h.height hs
    obtain ⟨hz, hx, hy, h₁⟩ := Finset.mem_filter.mp hz
    refine ⟨z, hz, ?_, ?_, ?_, (openSegment_subset_iff ℝ).mpr ?_⟩
    · intro he
      rw [he, h.xA] at hx
      exact lt_irrefl _ hx
    · intro he
      rw [he, h.yB] at hy
      exact lt_irrefl _ hy
    · intro he
      rw [he, h.xC] at hx
      exact lt_irrefl _ hx
    intro a b ha hb hab
    have hh : h.height (a • A + b • z) < h.height z := by
      have hA : h.height A = 0 := by
        change h.x A + h.y A = 0
        rw [h.xA, h.yA, zero_add]
      rw [affine_eval _ _ _ hab, hA, mul_zero, zero_add]
      exact mul_lt_of_lt_one_left (show 0 < h.height z from add_pos hx hy) (by linarith)
    refine h.interior_of_clear ?_ ?_ (hh.le.trans h₁) ?_
    · rw [affine_eval _ _ _ hab, h.xA, mul_zero, zero_add]
      exact mul_pos hb hx
    · rw [affine_eval _ _ _ hab, h.yA, mul_zero, zero_add]
      exact mul_pos hb hy
    · intro t ht htx hty
      by_cases hlt : h.height t ≤ 1
      · exact hh.trans_le (hmin t (Finset.mem_filter.mpr ⟨ht, htx, hty, hlt⟩))
      exact hh.trans_le (h₁.trans (le_of_not_ge hlt))
  · left
    refine (openSegment_subset_iff ℝ).mpr ?_
    intro a b ha hb hab
    have hx : h.x (a • B + b • C) = a := by
      rw [affine_eval _ _ _ hab, h.xB, h.xC, mul_one, mul_zero, add_zero]
    have hy : h.y (a • B + b • C) = b := by
      rw [affine_eval _ _ _ hab, h.yB, h.yC, mul_one, mul_zero, zero_add]
    have hh : h.height (a • B + b • C) = 1 := by
      change h.x _ + h.y _ = 1
      rw [hx, hy, hab]
    refine h.interior_of_clear (hx.symm ▸ ha) (hy.symm ▸ hb) hh.le ?_
    intro t ht htx hty
    rw [hh]
    exact lt_of_not_ge fun hlt ↦ hs ⟨t, Finset.mem_filter.mpr ⟨ht, htx, hty, hlt⟩⟩

end ConvexCorner

end chapter40

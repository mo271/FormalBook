/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original skeleton author: Moritz Firsching.
-/
module

public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cauchy's rigidity theorem

Partial formalization of Chapter 14 of *Proofs from THE BOOK*, sixth edition.

The proved results cover the planar and spherical triangle cases of Cauchy's arm lemma,
including strict comparison and the equality criterion, and the metric calculation in
its final inductive branch. The full planar arm lemma `PlanarArmStatement` is proved as
`planar_arm` at the end of the file, by Chern's projection argument instead of the book's
induction. The spherical arm lemma and the rigidity statements are stated as propositions;
they are not proved here.

The spherical-link argument and the full rigidity proof remain unfinished. Flexible
polyhedra and Sabitov's volume theorem are not formalized here.

Arm-lemma reference: I. J. Schoenberg and S. K. Zaremba, *On Cauchy's lemma concerning
convex polygons*, Canadian J. Math. 19 (1967), 1062–1071,
[doi:10.4153/CJM-1967-096-4](https://doi.org/10.4153/CJM-1967-096-4).
-/

public section
noncomputable section

namespace Chapter14

open scoped RealInnerProductSpace EuclideanGeometry

/-! ## The planar triangle case (printed page 96) -/

/-- The planar cosine rule, in scalar form. -/
def PlanarCosineRule (a b c γ : ℝ) : Prop :=
  c * c = a * a + b * b - 2 * a * b * Real.cos γ

/-- Opening a triangle's included angle cannot decrease its opposite side. -/
theorem planar_triangle_le {a b c d γ δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : 0 ≤ d)
    (hγ : 0 ≤ γ) (hδ : δ ≤ Real.pi) (hγδ : γ ≤ δ)
    (hcosc : PlanarCosineRule a b c γ)
    (hcosd : PlanarCosineRule a b d δ) : c ≤ d := by
  have ht := Real.cos_le_cos_of_nonneg_of_le_pi hγ hδ hγδ
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * a * b by positivity)
  dsimp [PlanarCosineRule] at hcosc hcosd
  nlinarith

/-- Strict opening strictly increases the opposite side when the fixed sides are positive. -/
theorem planar_triangle_lt {a b c d γ δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hγ : 0 ≤ γ) (hδ : δ ≤ Real.pi) (hγδ : γ < δ)
    (hcosc : PlanarCosineRule a b c γ)
    (hcosd : PlanarCosineRule a b d δ) : c < d := by
  have ht := Real.cos_lt_cos_of_nonneg_of_le_pi hγ hδ hγδ
  have hm := mul_lt_mul_of_pos_left ht (show 0 < 2 * a * b by positivity)
  dsimp [PlanarCosineRule] at hcosc hcosd
  nlinarith

/-- Equality holds exactly when the included angles agree. -/
theorem planar_triangle_eq_iff {a b c d γ δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hγ : 0 ≤ γ) (hδ : δ ≤ Real.pi) (hγδ : γ ≤ δ)
    (hcosc : PlanarCosineRule a b c γ)
    (hcosd : PlanarCosineRule a b d δ) : c = d ↔ γ = δ := by
  constructor
  · intro heq
    by_contra hne
    have hlt := planar_triangle_lt ha hb hc hd hγ hδ (lt_of_le_of_ne hγδ hne)
      hcosc hcosd
    exact (ne_of_lt hlt) heq
  · intro heq
    dsimp [PlanarCosineRule] at hcosc hcosd
    rw [heq] at hcosc
    nlinarith

section EuclideanTriangles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Actual Euclidean triangles satisfy the scalar cosine rule. -/
theorem planar_cosine_rule (p q r : V) :
    PlanarCosineRule (dist p q) (dist r q) (dist p r)
      (EuclideanGeometry.angle p q r) := by
  exact EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    p q r

/-- The n = 3 case of the planar arm lemma, using actual points and angles. -/
theorem planar_arm_three (p q r p' q' r' : V)
    (hpq : p ≠ q) (hrq : r ≠ q)
    (hleft : dist p q = dist p' q') (hright : dist r q = dist r' q')
    (hangle : EuclideanGeometry.angle p q r ≤ EuclideanGeometry.angle p' q' r') :
    dist p r ≤ dist p' r' ∧
      (dist p r = dist p' r' ↔
        EuclideanGeometry.angle p q r = EuclideanGeometry.angle p' q' r') := by
  have hc := planar_cosine_rule p q r
  have hd := planar_cosine_rule p' q' r'
  rw [← hleft, ← hright] at hd
  exact ⟨planar_triangle_le (dist_nonneg) (dist_nonneg) (dist_nonneg) (dist_nonneg)
    (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _) hangle hc hd,
    planar_triangle_eq_iff (dist_pos.mpr hpq) (dist_pos.mpr hrq)
      (dist_nonneg) (dist_nonneg) (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _) hangle hc hd⟩

/-- The strict form of the geometric planar triangle case. -/
theorem planar_arm_three_strict (p q r p' q' r' : V)
    (hpq : p ≠ q) (hrq : r ≠ q)
    (hleft : dist p q = dist p' q') (hright : dist r q = dist r' q')
    (hangle : EuclideanGeometry.angle p q r < EuclideanGeometry.angle p' q' r') :
    dist p r < dist p' r' := by
  have hd := planar_cosine_rule p' q' r'
  rw [← hleft, ← hright] at hd
  exact planar_triangle_lt (dist_pos.mpr hpq) (dist_pos.mpr hrq)
    (dist_nonneg) (dist_nonneg) (EuclideanGeometry.angle_nonneg _ _ _)
    (EuclideanGeometry.angle_le_pi _ _ _) hangle (planar_cosine_rule p q r) hd

end EuclideanTriangles

/-! ## Spherical triangles: minor great-circle arcs on the unit sphere -/

section SphericalTriangles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For unit vectors, the vector angle is the length of the minor great-circle arc. -/
def arcLength (p q : V) : ℝ := InnerProductGeometry.angle p q

/-- The projection of p onto the tangent plane to the unit sphere at q. -/
def tangent (q p : V) : V := p - inner ℝ p q • q

/-- The angle between the initial directions of the minor arcs q--p and q--r. -/
def sphericalAngle (p q r : V) : ℝ :=
  InnerProductGeometry.angle (tangent q p) (tangent q r)

/-- The norm of the tangent projection is the sine of the minor arc length. -/
theorem norm_tangent {p q : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h0 : 0 < arcLength p q) (hpi : arcLength p q < Real.pi) :
    ‖tangent q p‖ = Real.sin (arcLength p q) := by
  have hpp : inner ℝ p p = 1 := by simp [hp]
  have hqq : inner ℝ q q = 1 := by simp [hq]
  have hqp : inner ℝ q p = inner ℝ p q := real_inner_comm p q
  have hcos : inner ℝ p q = Real.cos (arcLength p q) :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hp hq
  have hsquare : ‖tangent q p‖ * ‖tangent q p‖ =
      1 - Real.cos (arcLength p q) ^ 2 := by
    rw [← real_inner_self_eq_norm_mul_norm]
    simp only [tangent, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hpp, hqq, hqp, hcos]
    ring
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hid := Real.sin_sq_add_cos_sq (arcLength p q)
  nlinarith [norm_nonneg (tangent q p)]

/-- The spherical cosine rule, derived for actual unit-sphere points. -/
theorem spherical_cosine_rule {p q r : V}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (ha0 : 0 < arcLength p q) (hapi : arcLength p q < Real.pi)
    (hb0 : 0 < arcLength r q) (hbpi : arcLength r q < Real.pi) :
    Real.cos (arcLength p r) =
      Real.cos (arcLength p q) * Real.cos (arcLength r q) +
      Real.sin (arcLength p q) * Real.sin (arcLength r q) *
        Real.cos (sphericalAngle p q r) := by
  have hqq : inner ℝ q q = 1 := by simp [hq]
  have hqr : inner ℝ q r = inner ℝ r q := real_inner_comm r q
  have hinner : inner ℝ (tangent q p) (tangent q r) =
      inner ℝ p r - inner ℝ p q * inner ℝ r q := by
    simp only [tangent, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hqq, hqr]
    ring
  have hangle := InnerProductGeometry.cos_angle_mul_norm_mul_norm (tangent q p) (tangent q r)
  rw [norm_tangent hp hq ha0 hapi, norm_tangent hr hq hb0 hbpi] at hangle
  have hpr := InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hp hr
  have hpq := InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hp hq
  have hrq := InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hr hq
  change inner ℝ (tangent q p) (tangent q r) =
    inner ℝ p r - inner ℝ p q * inner ℝ r q at hinner
  change Real.cos (sphericalAngle p q r) *
    (Real.sin (arcLength p q) * Real.sin (arcLength r q)) =
      inner ℝ (tangent q p) (tangent q r) at hangle
  change inner ℝ p r = Real.cos (arcLength p r) at hpr
  change inner ℝ p q = Real.cos (arcLength p q) at hpq
  change inner ℝ r q = Real.cos (arcLength r q) at hrq
  rw [hpr, hpq, hrq] at hinner
  rw [← hangle] at hinner
  linear_combination -hinner

end SphericalTriangles

/-- Spherical cosine rule, in scalar form. -/
def SphericalCosineRule (a b c γ : ℝ) : Prop :=
  Real.cos c = Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos γ

/-- Scalar weak opening comparison for minor-arc spherical triangles. -/
theorem spherical_triangle_le {a b c d γ δ : ℝ}
    (ha0 : 0 < a) (hapi : a < Real.pi) (hb0 : 0 < b) (hbpi : b < Real.pi)
    (hc : c ≤ Real.pi) (hd : 0 ≤ d)
    (hγ : 0 ≤ γ) (hδ : δ ≤ Real.pi) (hγδ : γ ≤ δ)
    (hcosc : SphericalCosineRule a b c γ)
    (hcosd : SphericalCosineRule a b d δ) : c ≤ d := by
  have hk : 0 < Real.sin a * Real.sin b :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi ha0 hapi)
      (Real.sin_pos_of_pos_of_lt_pi hb0 hbpi)
  have ht := Real.cos_le_cos_of_nonneg_of_le_pi hγ hδ hγδ
  have hm := mul_le_mul_of_nonneg_left ht hk.le
  dsimp [SphericalCosineRule] at hcosc hcosd
  by_contra hnot
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hd hc (lt_of_not_ge hnot)
  nlinarith

/-- Scalar strict opening comparison for minor-arc spherical triangles. -/
theorem spherical_triangle_lt {a b c d γ δ : ℝ}
    (ha0 : 0 < a) (hapi : a < Real.pi) (hb0 : 0 < b) (hbpi : b < Real.pi)
    (hc : c ≤ Real.pi) (hd : 0 ≤ d)
    (hγ : 0 ≤ γ) (hδ : δ ≤ Real.pi) (hγδ : γ < δ)
    (hcosc : SphericalCosineRule a b c γ)
    (hcosd : SphericalCosineRule a b d δ) : c < d := by
  have hk : 0 < Real.sin a * Real.sin b :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi ha0 hapi)
      (Real.sin_pos_of_pos_of_lt_pi hb0 hbpi)
  have ht := Real.cos_lt_cos_of_nonneg_of_le_pi hγ hδ hγδ
  have hm := mul_lt_mul_of_pos_left ht hk
  dsimp [SphericalCosineRule] at hcosc hcosd
  by_contra hnot
  have hle := Real.cos_le_cos_of_nonneg_of_le_pi hd hc (le_of_not_gt hnot)
  nlinarith

/-- Equality in spherical triangle comparison occurs exactly for unchanged angles. -/
theorem spherical_triangle_eq_iff {a b c d γ δ : ℝ}
    (ha0 : 0 < a) (hapi : a < Real.pi) (hb0 : 0 < b) (hbpi : b < Real.pi)
    (hc0 : 0 ≤ c) (hcpi : c ≤ Real.pi) (hd0 : 0 ≤ d) (hdpi : d ≤ Real.pi)
    (hγ : 0 ≤ γ) (hδ : δ ≤ Real.pi) (hγδ : γ ≤ δ)
    (hcosc : SphericalCosineRule a b c γ)
    (hcosd : SphericalCosineRule a b d δ) : c = d ↔ γ = δ := by
  constructor
  · intro heq
    by_contra hne
    have hlt := spherical_triangle_lt ha0 hapi hb0 hbpi hcpi hd0 hγ hδ
      (lt_of_le_of_ne hγδ hne) hcosc hcosd
    exact (ne_of_lt hlt) heq
  · intro heq
    apply Real.injOn_cos ⟨hc0, hcpi⟩ ⟨hd0, hdpi⟩
    dsimp [SphericalCosineRule] at hcosc hcosd
    rw [heq] at hcosc
    linarith

section SphericalTriangleComparison

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The n = 3 case of the spherical arm lemma for actual unit-sphere vertices.
Positive, non-antipodal fixed sides are necessary for the strict equality criterion. -/
theorem spherical_arm_three (p q r p' q' r' : V)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hp' : ‖p'‖ = 1) (hq' : ‖q'‖ = 1) (hr' : ‖r'‖ = 1)
    (ha0 : 0 < arcLength p q) (hapi : arcLength p q < Real.pi)
    (hb0 : 0 < arcLength r q) (hbpi : arcLength r q < Real.pi)
    (hleft : arcLength p q = arcLength p' q')
    (hright : arcLength r q = arcLength r' q')
    (hangle : sphericalAngle p q r ≤ sphericalAngle p' q' r') :
    arcLength p r ≤ arcLength p' r' ∧
      (arcLength p r = arcLength p' r' ↔
        sphericalAngle p q r = sphericalAngle p' q' r') := by
  have hc : SphericalCosineRule (arcLength p q) (arcLength r q)
      (arcLength p r) (sphericalAngle p q r) :=
    spherical_cosine_rule hp hq hr ha0 hapi hb0 hbpi
  have hd : SphericalCosineRule (arcLength p' q') (arcLength r' q')
      (arcLength p' r') (sphericalAngle p' q' r') :=
    spherical_cosine_rule hp' hq' hr' (by rwa [← hleft]) (by rwa [← hleft])
      (by rwa [← hright]) (by rwa [← hright])
  rw [← hleft, ← hright] at hd
  exact ⟨spherical_triangle_le ha0 hapi hb0 hbpi
    (InnerProductGeometry.angle_le_pi _ _) (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
    hangle hc hd,
    spherical_triangle_eq_iff ha0 hapi hb0 hbpi
      (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
      (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
      (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
      hangle hc hd⟩

/-- Strict angle growth strictly increases the missing minor arc. -/
theorem spherical_arm_three_strict (p q r p' q' r' : V)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hp' : ‖p'‖ = 1) (hq' : ‖q'‖ = 1) (hr' : ‖r'‖ = 1)
    (ha0 : 0 < arcLength p q) (hapi : arcLength p q < Real.pi)
    (hb0 : 0 < arcLength r q) (hbpi : arcLength r q < Real.pi)
    (hleft : arcLength p q = arcLength p' q')
    (hright : arcLength r q = arcLength r' q')
    (hangle : sphericalAngle p q r < sphericalAngle p' q' r') :
    arcLength p r < arcLength p' r' := by
  have hcomparison := spherical_arm_three p q r p' q' r' hp hq hr hp' hq' hr'
    ha0 hapi hb0 hbpi hleft hright hangle.le
  apply lt_of_le_of_ne hcomparison.1
  intro heq
  exact (ne_of_lt hangle) (hcomparison.2.mp heq)

end SphericalTriangleComparison

/-! ## The final metric calculation in the induction (printed page 97) -/

/-- The four scalar relations in the last branch imply strict endpoint growth.
This verifies the calculation, not the geometric construction supplying its hypotheses. -/
theorem stuck_branch {old moved new first diagonal newDiagonal : ℝ}
    (hmove : old < moved) (hcollinear : first + moved = diagonal)
    (hinduction : diagonal ≤ newDiagonal)
    (htriangle : newDiagonal ≤ first + new) : old < new := by
  linarith

/-- The same calculation for actual points in any metric space. -/
theorem stuck_branch_metric {M : Type*} [PseudoMetricSpace M]
    (q₁ q₂ qn qnStar q₁' q₂' qn' : M)
    (hmove : dist q₁ qn < dist q₁ qnStar)
    (hcollinear : dist q₂ q₁ + dist q₁ qnStar = dist q₂ qnStar)
    (hinduction : dist q₂ qnStar ≤ dist q₂' qn')
    (hfirst : dist q₂ q₁ = dist q₂' q₁') : dist q₁ qn < dist q₁' qn' := by
  have htriangle := dist_triangle q₂' q₁' qn'
  rw [← hfirst] at htriangle
  exact stuck_branch hmove hcollinear hinduction htriangle

/-! ## Geometric statement obligations — NOT asserted as theorems

All polygon vertices are distinct, in boundary order; the polygons below are
strictly convex. Great-circle arcs on the sphere are minor arcs, and spherical
polygons lie in an open hemisphere. Degenerate intermediate polygons in the
book's induction still require a separate weak-convexity development.
-/

/-- The Euclidean plane containing the planar polygons. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
/-- Euclidean three-space containing the sphere and convex polyhedra. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Cyclic successor, with no global nonzero-size typeclass assumption. -/
def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic predecessor. -/
def previous {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Signed planar area, positive when r lies to the left of the directed line p--q. -/
def orient (p q r : Plane) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

/-- A strictly convex planar n-gon, oriented counterclockwise. -/
structure PlanarPolygon (n : ℕ) where
  atLeastThree : 3 ≤ n
  /-- The vertices in counterclockwise boundary order. -/
  point : Fin n → Plane
  injective : Function.Injective point
  leftOfEdges : ∀ i j, j ≠ i → j ≠ next i →
    0 < orient (point i) (point (next i)) (point j)

namespace PlanarPolygon

/-- The index of the first vertex of the polygonal arm. -/
def first {n : ℕ} (P : PlanarPolygon n) : Fin n := ⟨0, by have := P.atLeastThree; omega⟩
/-- The index of the last vertex of the polygonal arm. -/
def last {n : ℕ} (P : PlanarPolygon n) : Fin n := ⟨n - 1, by have := P.atLeastThree; omega⟩
/-- The length of the edge from a vertex to its cyclic successor. -/
def side {n : ℕ} (P : PlanarPolygon n) (i : Fin n) : ℝ :=
  dist (P.point i) (P.point (next i))
/-- The interior angle between the two incident polygon edges. -/
def angle {n : ℕ} (P : PlanarPolygon n) (i : Fin n) : ℝ :=
  EuclideanGeometry.angle (P.point (previous i)) (P.point i) (P.point (next i))
/-- The distance between the first and last vertices of the polygonal arm. -/
def closing {n : ℕ} (P : PlanarPolygon n) : ℝ :=
  dist (P.point P.first) (P.point P.last)

end PlanarPolygon

/-- The full planar arm lemma for strictly convex polygons, proved below as `planar_arm`.
The fixed sides exclude the closing edge. Only the n-2 internal arm angles are compared. -/
def PlanarArmStatement : Prop :=
  ∀ (n : ℕ) (P Q : PlanarPolygon n),
    (∀ i : Fin n, i.val + 1 < n → P.side i = Q.side i) →
    (∀ i : Fin n, 0 < i.val → i.val + 1 < n → P.angle i ≤ Q.angle i) →
    P.closing ≤ Q.closing ∧
      (P.closing = Q.closing ↔
        ∀ i : Fin n, 0 < i.val → i.val + 1 < n → P.angle i = Q.angle i)

/-- Scalar triple product: its sign specifies a side of an oriented great circle. -/
def triple (p q r : Space) : ℝ :=
  p 0 * (q 1 * r 2 - q 2 * r 1) -
    p 1 * (q 0 * r 2 - q 2 * r 0) +
    p 2 * (q 0 * r 1 - q 1 * r 0)

/-- A strictly convex spherical n-gon in an open hemisphere, with minor arcs. -/
structure SphericalPolygon (n : ℕ) where
  atLeastThree : 3 ≤ n
  /-- The unit-sphere vertices in oriented boundary order. -/
  point : Fin n → Space
  injective : Function.Injective point
  unit : ∀ i, ‖point i‖ = 1
  hemisphere : ∃ h : Space, ∀ i, 0 < inner ℝ h (point i)
  leftOfEdges : ∀ i j, j ≠ i → j ≠ next i →
    0 < triple (point i) (point (next i)) (point j)

namespace SphericalPolygon

/-- The index of the first vertex of the spherical polygonal arm. -/
def first {n : ℕ} (P : SphericalPolygon n) : Fin n := ⟨0, by have := P.atLeastThree; omega⟩
/-- The index of the last vertex of the spherical polygonal arm. -/
def last {n : ℕ} (P : SphericalPolygon n) : Fin n := ⟨n - 1, by have := P.atLeastThree; omega⟩
/-- The minor-arc length from a vertex to its cyclic successor. -/
def side {n : ℕ} (P : SphericalPolygon n) (i : Fin n) : ℝ :=
  arcLength (P.point i) (P.point (next i))
/-- The angle between the tangent directions of the two incident minor arcs. -/
def angle {n : ℕ} (P : SphericalPolygon n) (i : Fin n) : ℝ :=
  sphericalAngle (P.point (previous i)) (P.point i) (P.point (next i))
/-- The minor-arc length between the first and last vertices of the spherical arm. -/
def closing {n : ℕ} (P : SphericalPolygon n) : ℝ :=
  arcLength (P.point P.first) (P.point P.last)

end SphericalPolygon

/-- The full spherical arm lemma: an UNPROVED obligation, not a theorem. -/
def SphericalArmStatement : Prop :=
  ∀ (n : ℕ) (P Q : SphericalPolygon n),
    (∀ i : Fin n, i.val + 1 < n → P.side i = Q.side i) →
    (∀ i : Fin n, 0 < i.val → i.val + 1 < n → P.angle i ≤ Q.angle i) →
    P.closing ≤ Q.closing ∧
      (P.closing = Q.closing ↔
        ∀ i : Fin n, 0 < i.val → i.val + 1 < n → P.angle i = Q.angle i)

/-! ### Convex polyhedra and the rigidity statement

A polyhedron is the convex hull of its finite, distinctly labeled vertices,
with nonempty interior in Euclidean three-space. Faces are indexed by their
vertex sets. The correspondence is the identity on labels after relabeling
one polyhedron; no geometric conclusion is built into that correspondence.
-/

/-- A full-dimensional convex hull with finitely many distinctly labeled extreme vertices. -/
structure ConvexPolyhedron (n : ℕ) where
  /-- The labeled vertices of the polyhedron. -/
  vertex : Fin n → Space
  injective : Function.Injective vertex
  verticesExtreme : (convexHull ℝ (Set.range vertex)).extremePoints ℝ = Set.range vertex
  fullDimensional : (interior (convexHull ℝ (Set.range vertex))).Nonempty

namespace ConvexPolyhedron

/-- The actual solid, rather than an abstract graph. -/
def solid {n : ℕ} (P : ConvexPolyhedron n) : Set Space :=
  convexHull ℝ (Set.range P.vertex)

/-- A face is empty or the full maximizer set of a linear functional on the vertices.
The zero functional supplies the entire polyhedron's face. -/
def IsFace {n : ℕ} (P : ConvexPolyhedron n) (f : Finset (Fin n)) : Prop :=
  f = ∅ ∨ ∃ (l : Space →L[ℝ] ℝ) (c : ℝ),
    (∀ i, l (P.vertex i) ≤ c) ∧ ∀ i, i ∈ f ↔ l (P.vertex i) = c

/-- Facets are maximal proper nonempty faces. -/
def IsFacet {n : ℕ} (P : ConvexPolyhedron n) (f : Finset (Fin n)) : Prop :=
  P.IsFace f ∧ f.Nonempty ∧ f ≠ Finset.univ ∧
    ∀ g, P.IsFace g → f ⊆ g → g ≠ Finset.univ → g = f

/-- Equality of the labeled face lattices encodes the chosen combinatorial equivalence. -/
def Correspond {n : ℕ} (P Q : ConvexPolyhedron n) : Prop :=
  ∀ f, P.IsFace f ↔ Q.IsFace f

/-- Corresponding facets are congruent by Euclidean isometries respecting the vertex labels. -/
def FacetsCongruent {n : ℕ} (P Q : ConvexPolyhedron n) : Prop :=
  ∀ f, P.IsFacet f → ∃ e : Space ≃ᵢ Space, ∀ i ∈ f, e (P.vertex i) = Q.vertex i

/-- One global Euclidean isometry realizes the prescribed vertex correspondence. -/
def Congruent {n : ℕ} (P Q : ConvexPolyhedron n) : Prop :=
  ∃ e : Space ≃ᵢ Space, ∀ i, e (P.vertex i) = Q.vertex i

/-- Unit outward normal of a facet, specified without a choice operation. -/
def OutwardNormal {n : ℕ} (P : ConvexPolyhedron n)
    (f : Finset (Fin n)) (u : Space) : Prop :=
  ‖u‖ = 1 ∧ ∃ c : ℝ,
    (∀ i, inner ℝ u (P.vertex i) ≤ c) ∧
    (∀ i, i ∈ f ↔ inner ℝ u (P.vertex i) = c)

/-- Distinct facets sharing at least two vertices share an edge. -/
def AdjacentFacets {n : ℕ} (P : ConvexPolyhedron n)
    (f g : Finset (Fin n)) : Prop :=
  P.IsFacet f ∧ P.IsFacet g ∧ f ≠ g ∧ 2 ≤ (f ∩ g).card

end ConvexPolyhedron

/-- Cauchy's global congruence conclusion: an UNPROVED known-theorem obligation. -/
def CauchyRigidityStatement : Prop :=
  ∀ (n : ℕ) (P Q : ConvexPolyhedron n),
    P.Correspond Q → P.FacetsCongruent Q → P.Congruent Q

/-- The source's dihedral-angle conclusion: an UNPROVED known-theorem obligation.
For outward normals u and v, the interior dihedral angle is pi minus their vector angle. -/
def CauchyDihedralStatement : Prop :=
  ∀ (n : ℕ) (P Q : ConvexPolyhedron n),
    P.Correspond Q → P.FacetsCongruent Q →
    ∀ (f g : Finset (Fin n)), P.AdjacentFacets f g →
    ∀ (u v u' v' : Space),
      P.OutwardNormal f u → P.OutwardNormal g v →
      Q.OutwardNormal f u' → Q.OutwardNormal g v' →
      Real.pi - InnerProductGeometry.angle u v =
        Real.pi - InnerProductGeometry.angle u' v'

/-! ## The planar arm lemma

`planar_arm` proves `PlanarArmStatement`. The proof follows Chern's proof of Schur's comparison
theorem instead of the book's induction, so it needs no degenerate intermediate polygons.
-/

/-! ### Chern's projection argument for chains

The arm lemma is the polygonal case of Schur's comparison theorem, and this section proves its
analytic core in the form of Chern's proof of Schur's theorem, with sums in place of integrals.
`chern_chain` is the projection argument in real inner product spaces. `exists_le_abs_sub`, the
one-dimensional McShane extension, replaces the point of Chern's proof where the tangent is
parallel to the chord. `arm_lemma_angles` is the arm lemma for plane chains with lifted edge
directions; the second chain need not be convex. `arm_lemma_angles_eq` is its equality case.
-/

section ChernProjection

open Real InnerProductGeometry RealInnerProductSpace Finset

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Chern's projection argument for chains `p 0, …, p n` and `q 0, …, q n`. -/
theorem chern_chain {n : ℕ} {p : ℕ → F} {q : ℕ → E}
    (hlen : ∀ i < n, ‖p (i + 1) - p i‖ = ‖q (i + 1) - q i‖)
    {u : F} {u' : E} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hpar : ⟪u, p n - p 0⟫ = ‖p n - p 0‖)
    (hang : ∀ i < n, angle u' (q (i + 1) - q i) ≤ angle u (p (i + 1) - p i)) :
    ‖p n - p 0‖ ≤ ‖q n - q 0‖ := by
  have key : ∀ i ∈ range n, ⟪u, p (i + 1) - p i⟫ ≤ ⟪u', q (i + 1) - q i⟫ := by
    intro i hi
    have hi := mem_range.mp hi
    have h := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _) (hang i hi)
    rw [← cos_angle_mul_norm_mul_norm, ← cos_angle_mul_norm_mul_norm, hu, hu', hlen i hi]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hsum := sum_le_sum key
  rw [← inner_sum, ← inner_sum, sum_range_sub, sum_range_sub] at hsum
  calc ‖p n - p 0‖ = ⟪u, p n - p 0⟫ := hpar.symm
    _ ≤ ⟪u', q n - q 0⟫ := hsum
    _ ≤ ‖u'‖ * ‖q n - q 0‖ := real_inner_le_norm _ _
    _ = ‖q n - q 0‖ := by rw [hu', one_mul]

/-- The one-dimensional McShane extension: a `1`-Lipschitz map `φ i ↦ φ' i` on a finite set
moves every point `θ` to some `θ'` without increasing its distance to any `φ i`. -/
theorem exists_le_abs_sub {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {φ φ' : ι → ℝ}
    (hlip : ∀ i ∈ s, ∀ j ∈ s, |φ' i - φ' j| ≤ |φ i - φ j|) (θ : ℝ) :
    ∃ θ', ∀ i ∈ s, |φ' i - θ'| ≤ |φ i - θ| := by
  refine ⟨s.inf' hs fun j ↦ φ' j + |φ j - θ|, fun i hi ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [inf'_le (fun j ↦ φ' j + |φ j - θ|) hi]
  · obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_inf' hs fun j ↦ φ' j + |φ j - θ|
    rw [hjeq]
    linarith [le_abs_self (φ' i - φ' j), hlip i hi j hj, abs_sub_le (φ i) θ (φ j),
      abs_sub_comm θ (φ j)]

/-- The real part of a rotated sum of unit vectors with weights. -/
private lemma re_rotate_sum (s : Finset ℕ) (l φ : ℕ → ℝ) (θ : ℝ) :
    (Complex.exp (-θ * Complex.I) * ∑ i ∈ s, (l i : ℂ) * Complex.exp (φ i * Complex.I)).re =
      ∑ i ∈ s, l i * Real.cos (φ i - θ) := by
  rw [mul_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add, show -(θ : ℂ) * Complex.I + φ i * Complex.I =
    ((φ i - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of a rotated sum of unit vectors with weights. -/
private lemma im_rotate_sum (s : Finset ℕ) (l φ : ℕ → ℝ) (θ : ℝ) :
    (Complex.exp (-θ * Complex.I) * ∑ i ∈ s, (l i : ℂ) * Complex.exp (φ i * Complex.I)).im =
      ∑ i ∈ s, l i * Real.sin (φ i - θ) := by
  rw [mul_sum, Complex.im_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add, show -(θ : ℂ) * Complex.I + φ i * Complex.I =
    ((φ i - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

/-- Rotating a complex number back by its own direction gives its length. -/
private lemma rotate_eq {c : ℂ} {θ : ℝ} (hθ : c = ‖c‖ * Complex.exp (θ * Complex.I)) :
    Complex.exp (-θ * Complex.I) * c = ‖c‖ := by
  conv_lhs => rw [hθ]
  rw [mul_left_comm, ← Complex.exp_add, show -(θ : ℂ) * Complex.I + θ * Complex.I = 0 by ring,
    Complex.exp_zero, mul_one]

private lemma norm_rotate (c : ℂ) (θ : ℝ) : ‖Complex.exp (-θ * Complex.I) * c‖ = ‖c‖ := by
  rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Cauchy's arm lemma for plane chains, written with lifted edge directions: the chain with
edges `l i • exp (φ i * I)` against the chain with edges `l i • exp (φ' i * I)`. -/
theorem arm_lemma_angles {n : ℕ} (hn : 0 < n) {l φ φ' : ℕ → ℝ} (hl : ∀ i < n, 0 ≤ l i)
    {θ : ℝ} (hθ : ∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ i * Complex.I) =
      ‖∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ i * Complex.I)‖ * Complex.exp (θ * Complex.I))
    (hφ : ∀ i < n, |φ i - θ| ≤ π)
    (hlip : ∀ i < n, ∀ j < n, |φ' i - φ' j| ≤ |φ i - φ j|) :
    ‖∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ i * Complex.I)‖ ≤
      ‖∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ' i * Complex.I)‖ := by
  obtain ⟨θ', hθ'⟩ := exists_le_abs_sub (s := range n) (nonempty_range_iff.mpr hn.ne')
    (fun i hi j hj ↦ hlip i (mem_range.mp hi) j (mem_range.mp hj)) θ
  set c := ∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ i * Complex.I)
  set c' := ∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ' i * Complex.I)
  have hc : ‖c‖ = ∑ i ∈ range n, l i * Real.cos (φ i - θ) := by
    rw [← re_rotate_sum]
    change ‖c‖ = (Complex.exp (-θ * Complex.I) * c).re
    rw [rotate_eq hθ, Complex.ofReal_re]
  calc ‖c‖ = ∑ i ∈ range n, l i * Real.cos (φ i - θ) := hc
    _ ≤ ∑ i ∈ range n, l i * Real.cos (φ' i - θ') := by
      refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hl i (mem_range.mp hi))
      rw [← Real.cos_abs (φ i - θ), ← Real.cos_abs (φ' i - θ')]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hφ i (mem_range.mp hi)) (hθ' i hi)
    _ = (Complex.exp (-θ' * Complex.I) * c').re := (re_rotate_sum _ _ _ _).symm
    _ ≤ ‖Complex.exp (-θ' * Complex.I) * c'‖ := Complex.re_le_norm _
    _ = ‖c'‖ := norm_rotate c' θ'

/-- Equality in `arm_lemma_angles`. If moreover the weights are positive, the directions `φ i`
are strictly within `π` of `θ`, and both `φ` and `φ'` are monotone, then equal chord lengths force
`φ'` to be `φ` shifted by a constant. -/
theorem arm_lemma_angles_eq {n : ℕ} (hn : 0 < n) {l φ φ' : ℕ → ℝ} (hl : ∀ i < n, 0 < l i)
    {θ : ℝ} (hθ : ∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ i * Complex.I) =
      ‖∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ i * Complex.I)‖ * Complex.exp (θ * Complex.I))
    (hφ : ∀ i < n, |φ i - θ| < π)
    (hlip : ∀ i < n, ∀ j < n, |φ' i - φ' j| ≤ |φ i - φ j|)
    (hmono : ∀ i j, i ≤ j → j < n → φ i ≤ φ j) (hmono' : ∀ i j, i ≤ j → j < n → φ' i ≤ φ' j)
    (heq : ‖∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ i * Complex.I)‖ =
      ‖∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ' i * Complex.I)‖) :
    ∃ θ', ∀ i < n, φ' i - θ' = φ i - θ := by
  obtain ⟨θ', hθ'⟩ := exists_le_abs_sub (s := range n) (nonempty_range_iff.mpr hn.ne')
    (fun i hi j hj ↦ hlip i (mem_range.mp hi) j (mem_range.mp hj)) θ
  refine ⟨θ', ?_⟩
  set c := ∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ i * Complex.I)
  set c' := ∑ i ∈ range n, (l i : ℂ) * Complex.exp (φ' i * Complex.I)
  have hrot := rotate_eq hθ
  have hc : ‖c‖ = ∑ i ∈ range n, l i * Real.cos (φ i - θ) := by
    rw [← re_rotate_sum]
    change ‖c‖ = (Complex.exp (-θ * Complex.I) * c).re
    rw [hrot, Complex.ofReal_re]
  have hsa : ∑ i ∈ range n, l i * Real.sin (φ i - θ) = 0 := by
    rw [← im_rotate_sum]
    change (Complex.exp (-θ * Complex.I) * c).im = 0
    rw [hrot, Complex.ofReal_im]
  -- The chain `‖c‖ = Σ l cos a ≤ Σ l cos b = re ≤ ‖c'‖` collapses, term by term.
  have hcos : ∀ i ∈ range n, 0 ≤ l i * Real.cos (φ' i - θ') - l i * Real.cos (φ i - θ) := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [← mul_sub]
    refine mul_nonneg (hl i hi').le (sub_nonneg.mpr ?_)
    rw [← Real.cos_abs (φ i - θ), ← Real.cos_abs (φ' i - θ')]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hφ i hi').le (hθ' i hi)
  have hre : (Complex.exp (-θ' * Complex.I) * c').re =
      ∑ i ∈ range n, l i * Real.cos (φ' i - θ') := re_rotate_sum _ _ _ _
  have hle : (Complex.exp (-θ' * Complex.I) * c').re ≤ ‖c'‖ :=
    (Complex.re_le_norm _).trans (norm_rotate c' θ').le
  have hzero : ∑ i ∈ range n, (l i * Real.cos (φ' i - θ') - l i * Real.cos (φ i - θ)) = 0 := by
    have h1 := sum_nonneg hcos
    rw [sum_sub_distrib] at h1 ⊢
    linarith
  have hab : ∑ i ∈ range n, l i * Real.cos (φ' i - θ') =
      ∑ i ∈ range n, l i * Real.cos (φ i - θ) := by
    have := hzero
    rw [sum_sub_distrib] at this
    linarith
  -- First equality: `|b i| = |a i|`.
  have habs : ∀ i ∈ range n, |φ' i - θ'| = |φ i - θ| := by
    intro i hi
    have hi' := mem_range.mp hi
    have h := (sum_eq_zero_iff_of_nonneg hcos).mp hzero i hi
    rw [← mul_sub, mul_eq_zero, sub_eq_zero] at h
    have hc' := h.resolve_left (hl i hi').ne'
    rw [← Real.cos_abs (φ i - θ), ← Real.cos_abs (φ' i - θ')] at hc'
    exact Real.injOn_cos ⟨abs_nonneg _, (hθ' i hi).trans (hφ i hi').le⟩
      ⟨abs_nonneg _, (hφ i hi').le⟩ hc'
  -- Second equality: `c'` points along `θ'`, so `Σ l sin b = 0`.
  have hsb : ∑ i ∈ range n, l i * Real.sin (φ' i - θ') = 0 := by
    refine (im_rotate_sum _ _ _ _).symm.trans ?_
    set z := Complex.exp (-θ' * Complex.I) * c'
    have hz : z.re = ‖z‖ := by rw [norm_rotate]; linarith
    have h2 := Complex.sq_norm z
    rw [Complex.normSq_apply, ← hz] at h2
    exact mul_self_eq_zero.mp (by nlinarith)
  -- Indices where `b i = -a i ≠ a i` would carry `a` of both signs, against monotonicity.
  set d : ℕ → ℝ := fun i ↦ l i * (Real.sin (φ i - θ) - Real.sin (φ' i - θ')) with hd_def
  have hsd : ∑ i ∈ range n, d i = 0 := by
    simp only [hd_def, mul_sub, sum_sub_distrib, hsa, hsb, sub_self]
  have hcase : ∀ i ∈ range n, φ' i - θ' = φ i - θ ∨ φ' i - θ' = -(φ i - θ) :=
    fun i hi ↦ abs_eq_abs.mp (habs i hi)
  have hpos : ∀ i ∈ range n, 0 < d i → 0 < φ i - θ ∧ φ' i - θ' < 0 := by
    intro i hi hd
    have hi' := mem_range.mp hi
    simp only [hd_def] at hd
    have hb := (hcase i hi).resolve_left fun h ↦ by rw [h, sub_self, mul_zero] at hd; exact hd.false
    rw [hb, Real.sin_neg, sub_neg_eq_add] at hd
    have hs := pos_of_mul_pos_right hd (hl i hi').le
    have ha : 0 < φ i - θ := by
      by_contra h
      push Not at h
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h (abs_lt.mp (hφ i hi')).1.le
      linarith
    exact ⟨ha, by rw [hb]; linarith⟩
  have hneg : ∀ i ∈ range n, d i < 0 → φ i - θ < 0 ∧ 0 < φ' i - θ' := by
    intro i hi hd
    have hi' := mem_range.mp hi
    simp only [hd_def] at hd
    have hb := (hcase i hi).resolve_left fun h ↦ by rw [h, sub_self, mul_zero] at hd; exact hd.false
    rw [hb, Real.sin_neg, sub_neg_eq_add] at hd
    have hs := neg_of_mul_neg_right hd (hl i hi').le
    have ha : φ i - θ < 0 := by
      by_contra h
      push Not at h
      have := Real.sin_nonneg_of_nonneg_of_le_pi h (abs_lt.mp (hφ i hi')).2.le
      linarith
    exact ⟨ha, by rw [hb]; linarith⟩
  have hnot : ∀ i ∈ range n, ∀ j ∈ range n, 0 < d i → d j < 0 → False := by
    intro i hi j hj hdi hdj
    obtain ⟨hai, hbi⟩ := hpos i hi hdi
    obtain ⟨haj, hbj⟩ := hneg j hj hdj
    rcases le_total i j with h | h
    · linarith [hmono i j h (mem_range.mp hj)]
    · linarith [hmono' j i h (mem_range.mp hi)]
  have hall : ∀ i ∈ range n, d i = 0 := by
    by_cases h : ∃ i ∈ range n, 0 < d i
    · obtain ⟨i, hi, hdi⟩ := h
      have hnn : ∀ j ∈ range n, 0 ≤ d j := fun j hj ↦ not_lt.mp fun hdj ↦ hnot i hi j hj hdi hdj
      linarith [(sum_eq_zero_iff_of_nonneg hnn).mp hsd i hi]
    · push Not at h
      intro i hi
      have := (sum_eq_zero_iff_of_nonneg fun j hj ↦ neg_nonneg.mpr (h j hj)).mp
        (by rw [sum_neg_distrib, hsd, neg_zero]) i hi
      linarith
  intro i hi
  have hdi := hall i (mem_range.mpr hi)
  rcases hcase i (mem_range.mpr hi) with h | h
  · exact h
  · simp only [hd_def] at hdi
    rw [h, Real.sin_neg, sub_neg_eq_add, mul_eq_zero] at hdi
    have hs : Real.sin (φ i - θ) = 0 := hdi.elim (fun h0 ↦ absurd h0 (hl i hi).ne') fun h0 ↦ by
      linarith
    rw [h, (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp (hφ i hi)).1
      (abs_lt.mp (hφ i hi)).2).mp hs, neg_zero]

end ChernProjection

/-! ### Lifting the edge directions of a convex polygon

`toC` identifies `Plane` with `ℂ`, under which `orient` becomes a cross product. The edges of a
strictly convex polygon, indexed cyclically by `ℕ`, are `side * exp (dir * I)` (`edge_eq`), and the
lifted direction `dir` turns by `π - angle` at each vertex (`dir_succ_sub`), with every turn in
`(0, π)`.
-/

section Lifting

open Real

/-! ## Lifting a sequence of nonzero complex numbers -/

/-- Real lifts of the arguments of `w 0, w 1, …`: each step adds the argument of the ratio of
consecutive terms. -/
def lift (w : ℕ → ℂ) : ℕ → ℝ
  | 0 => (w 0).arg
  | i + 1 => lift w i + (w (i + 1) / w i).arg

theorem lift_succ_sub (w : ℕ → ℂ) (i : ℕ) : lift w (i + 1) - lift w i = (w (i + 1) / w i).arg := by
  rw [show lift w (i + 1) = lift w i + (w (i + 1) / w i).arg from rfl]
  ring

theorem eq_norm_mul_exp_lift {w : ℕ → ℂ} (hw : ∀ i, w i ≠ 0) :
    ∀ i, w i = ‖w i‖ * Complex.exp (lift w i * Complex.I)
  | 0 => (Complex.norm_mul_exp_arg_mul_I _).symm
  | i + 1 => by
    have ih := eq_norm_mul_exp_lift hw i
    have hi : (‖w i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw i))
    calc w (i + 1) = w i * (w (i + 1) / w i) := (mul_div_cancel₀ _ (hw i)).symm
      _ = ‖w i‖ * Complex.exp (lift w i * Complex.I) *
          (‖w (i + 1) / w i‖ * Complex.exp ((w (i + 1) / w i).arg * Complex.I)) := by
        rw [← ih, Complex.norm_mul_exp_arg_mul_I]
      _ = ‖w (i + 1)‖ * Complex.exp (lift w (i + 1) * Complex.I) := by
        rw [show lift w (i + 1) = lift w i + (w (i + 1) / w i).arg from rfl, norm_div,
          Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_div]
        field_simp

/-! ## The plane as `ℂ` -/

/-- The linear isometry from `Plane` to `ℂ` sending `p` to `p 0 + p 1 * I`. -/
abbrev toC : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The cross product of `a` and `b`: positive when `b` points to the left of `a`. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem orient_eq (p q r : Plane) : orient p q r = cross (toC q - toC p) (toC r - toC p) := by
  simp [orient, cross]

theorem angle_toC (p q r : Plane) : EuclideanGeometry.angle p q r =
    InnerProductGeometry.angle (toC p - toC q) (toC r - toC q) := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← map_sub, ← map_sub]
  exact (toC.toLinearIsometry.angle_map _ _).symm

/-- If `b` points to the left of `a`, the argument of `b / a` is the angle from `a` to `b`, and it
lies in `(0, π)`. -/
theorem arg_div_of_cross_pos {a b : ℂ} (ha : a ≠ 0) (h : 0 < cross a b) :
    (b / a).arg = InnerProductGeometry.angle a b ∧ (b / a).arg ∈ Set.Ioo 0 π := by
  have him : 0 < (b / a).im := by
    rw [Complex.div_im, ← sub_div]
    exact div_pos (by unfold cross at h; linarith) (Complex.normSq_pos.mpr ha)
  have hb : b ≠ 0 := by rintro rfl; simp [cross] at h
  have hpos : 0 < (b / a).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦
    him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
  refine ⟨?_, hpos, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
  rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hb ha, abs_of_pos hpos]

/-! ## Polygons in `ℂ` -/

namespace PlanarPolygon

variable {n : ℕ} (P : PlanarPolygon n)

theorem pos (P : PlanarPolygon n) : 0 < n := by have := P.atLeastThree; omega

/-- The vertex index `i mod n`. -/
def idx (P : PlanarPolygon n) (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ P.pos⟩

/-- The vertices as complex numbers, indexed cyclically by `ℕ`. -/
def z (i : ℕ) : ℂ := toC (P.point (P.idx i))

/-- The edge from vertex `i` to vertex `i + 1`. -/
def edge (i : ℕ) : ℂ := P.z (i + 1) - P.z i

/-- The lifted directions of the edges. -/
def dir : ℕ → ℝ := lift P.edge

theorem idx_val (i : Fin n) : P.idx i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem next_idx (i : ℕ) : next (P.idx i) = P.idx (i + 1) :=
  Fin.ext (Nat.mod_add_mod i n 1)

theorem previous_idx (i : ℕ) : previous (P.idx (i + 1)) = P.idx i := by
  have h1 := P.pos
  refine Fin.ext ?_
  change ((i + 1) % n + n - 1) % n = i % n
  rw [Nat.add_sub_assoc h1, Nat.mod_add_mod, show i + 1 + (n - 1) = i + n by omega,
    Nat.add_mod_right]

theorem idx_add_ne (i : ℕ) {k : ℕ} (hk : 0 < k) (hkn : k < n) : P.idx (i + k) ≠ P.idx i := by
  intro h
  have h' : i ≡ i + k [MOD n] := (Fin.ext_iff.mp h).symm
  have := Nat.le_of_dvd hk (by simpa using (Nat.modEq_iff_dvd' (by omega)).mp h')
  omega

theorem z_add_ne (i : ℕ) {k : ℕ} (hk : 0 < k) (hkn : k < n) : P.z (i + k) ≠ P.z i :=
  fun h ↦ P.idx_add_ne i hk hkn (P.injective (toC.injective h))

theorem edge_ne_zero (i : ℕ) : P.edge i ≠ 0 :=
  sub_ne_zero.mpr (P.z_add_ne i one_pos (by have := P.atLeastThree; omega))

theorem norm_edge (i : ℕ) : ‖P.edge i‖ = P.side (P.idx i) := by
  rw [side, next_idx, dist_comm, dist_eq_norm, ← toC.norm_map, map_sub]
  rfl

/-- Each edge is its side length times the unit vector of its lifted direction. -/
theorem edge_eq (i : ℕ) : P.edge i = P.side (P.idx i) * Complex.exp (P.dir i * Complex.I) := by
  rw [← P.norm_edge]
  exact eq_norm_mul_exp_lift P.edge_ne_zero i

/-- Consecutive edges turn to the left. -/
theorem cross_edge_pos (i : ℕ) : 0 < cross (P.edge i) (P.edge (i + 1)) := by
  have h3 := P.atLeastThree
  have h := P.leftOfEdges (P.idx i) (P.idx (i + 2)) (P.idx_add_ne i two_pos (by omega))
    (by rw [next_idx]; exact P.idx_add_ne (i + 1) one_pos (by omega))
  rw [orient_eq, next_idx] at h
  have hc : cross (P.edge i) (P.edge (i + 1)) =
      cross (P.z (i + 1) - P.z i) (P.z (i + 2) - P.z i) := by
    simp only [cross, edge, Complex.sub_re, Complex.sub_im]; ring
  exact hc ▸ h

/-- The interior angle at vertex `i + 1` is `π` minus the angle between the incident edges. -/
theorem angle_idx_succ (i : ℕ) : P.angle (P.idx (i + 1)) =
    π - InnerProductGeometry.angle (P.edge i) (P.edge (i + 1)) := by
  rw [angle, previous_idx, next_idx, angle_toC, ← InnerProductGeometry.angle_neg_left]
  congr 1
  simp only [edge, z, neg_sub]

/-- The lifted direction turns by `π - angle` at each vertex. -/
theorem dir_succ_sub (i : ℕ) : P.dir (i + 1) - P.dir i = π - P.angle (P.idx (i + 1)) := by
  rw [angle_idx_succ, sub_sub_cancel, dir, lift_succ_sub]
  exact (arg_div_of_cross_pos (P.edge_ne_zero i) (P.cross_edge_pos i)).1

/-- Every turn of the lifted direction lies in `(0, π)`. -/
theorem dir_succ_sub_mem (i : ℕ) : P.dir (i + 1) - P.dir i ∈ Set.Ioo 0 π := by
  rw [dir, lift_succ_sub]
  exact (arg_div_of_cross_pos (P.edge_ne_zero i) (P.cross_edge_pos i)).2

end PlanarPolygon

end Lifting

/-! ### The chord direction of a convex arm

The lifted edge direction turns by less than `2π` from edge `0` to edge `n - 1`
(`dir_sub_dir_zero_mem`), so the chord `z (n - 1) - z 0 = -edge (n - 1)` has a lifted direction
`dir (n - 1) - π` within `π` of every arm edge (`abs_dir_sub_chord_le`, `chord_eq`). The proof
follows the height above the line of edge `0`. Once an edge goes strictly down, the next one does
too (the cone lemma `cross_edge_zero_succ_neg`), except at the last vertex, where the closing edge
goes down anyway; and steps below `π` cannot jump past `2π`.
-/

section ChordDirection

open Real

/-- A point `p` strictly left of the two edges `u` and `v` at a left turn lies strictly above the
apex in a direction `e` for which `u` goes strictly down and `v` does not go down. -/
theorem cross_pos_of_cone {e u v p : ℂ} (huv : 0 < cross u v) (hu : 0 < cross u p)
    (hv : 0 < cross v p) (heu : cross e u < 0) (hev : 0 ≤ cross e v) : 0 < cross e p := by
  have key : cross u v * cross e p = cross v p * -cross e u + cross u p * cross e v := by
    simp only [cross]; ring
  have : 0 < cross u v * cross e p := by
    rw [key]; exact add_pos_of_pos_of_nonneg (mul_pos hv (neg_pos.mpr heu)) (mul_nonneg hu.le hev)
  exact pos_of_mul_pos_right this huv.le

namespace PlanarPolygon

variable {n : ℕ} (P : PlanarPolygon n)

theorem idx_ne_of_lt {j k : ℕ} (hj : j < n) (hk : k < n) (h : j ≠ k) : P.idx j ≠ P.idx k :=
  fun e ↦ h (by simpa [idx, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] using Fin.ext_iff.mp e)

theorem z_n : P.z n = P.z 0 := by simp [z, idx]

theorem side_pos (i : ℕ) : 0 < P.side (P.idx i) :=
  P.norm_edge i ▸ norm_pos_iff.mpr (P.edge_ne_zero i)

/-- Every vertex other than `j` and `j + 1` lies strictly left of edge `j`. -/
theorem cross_sub_pos {j k : ℕ} (h1 : P.idx k ≠ P.idx j) (h2 : P.idx k ≠ P.idx (j + 1)) :
    0 < cross (P.edge j) (P.z k - P.z j) := by
  have h := P.leftOfEdges (P.idx j) (P.idx k) h1 (by rwa [next_idx])
  rw [orient_eq, next_idx] at h
  exact h

theorem cross_edge_edge (j k : ℕ) : cross (P.edge j) (P.edge k) =
    P.side (P.idx j) * P.side (P.idx k) * Real.sin (P.dir k - P.dir j) := by
  rw [P.edge_eq j, P.edge_eq k]
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_sub]
  ring

/-- The cone lemma: after an edge going strictly down from the line of edge `0`, the next edge
goes strictly down too, as long as it is not the closing edge. -/
theorem cross_edge_zero_succ_neg {k : ℕ} (hk : 1 ≤ k) (hkn : k + 3 ≤ n)
    (h : cross (P.edge 0) (P.edge k) < 0) : cross (P.edge 0) (P.edge (k + 1)) < 0 := by
  by_contra hv
  push Not at hv
  have hu := P.cross_sub_pos (j := k) (k := 0)
    (P.idx_ne_of_lt (by omega) (by omega) (by omega))
    (P.idx_ne_of_lt (by omega) (by omega) (by omega))
  have hv' := P.cross_sub_pos (j := k + 1) (k := 0)
    (P.idx_ne_of_lt (by omega) (by omega) (by omega))
    (P.idx_ne_of_lt (by omega) (by omega) (by omega))
  have h0 := P.cross_sub_pos (j := 0) (k := k + 1)
    (P.idx_ne_of_lt (by omega) (by omega) (by omega))
    (P.idx_ne_of_lt (by omega) (by omega) (by omega))
  have hu' : cross (P.edge k) (P.z 0 - P.z (k + 1)) = cross (P.edge k) (P.z 0 - P.z k) := by
    simp only [cross, edge, Complex.sub_re, Complex.sub_im]; ring
  have hp : cross (P.edge 0) (P.z 0 - P.z (k + 1)) = -cross (P.edge 0) (P.z (k + 1) - P.z 0) := by
    simp only [cross, Complex.sub_re, Complex.sub_im]; ring
  have := cross_pos_of_cone (P.cross_edge_pos k) (hu' ▸ hu) hv' h hv
  linarith

/-- The closing edge goes strictly down from the line of edge `0`. -/
theorem cross_edge_zero_last_neg : cross (P.edge 0) (P.edge (n - 1)) < 0 := by
  have h3 := P.atLeastThree
  have h0 := P.cross_sub_pos (j := 0) (k := n - 1)
    (P.idx_ne_of_lt (by omega) (by omega) (by omega))
    (P.idx_ne_of_lt (by omega) (by omega) (by omega))
  have he : P.edge (n - 1) = -(P.z (n - 1) - P.z 0) := by
    rw [edge, Nat.sub_add_cancel (by omega), z_n]; ring
  rw [he]
  simp only [cross, Complex.neg_re, Complex.neg_im] at h0 ⊢
  linarith

theorem cross_edge_zero_neg_iff (k : ℕ) :
    cross (P.edge 0) (P.edge k) < 0 ↔ Real.sin (P.dir k - P.dir 0) < 0 := by
  have hs := mul_pos (P.side_pos 0) (P.side_pos k)
  rw [cross_edge_edge]
  exact ⟨fun h ↦ by by_contra hc; push Not at hc; nlinarith [mul_nonneg hs.le hc],
    fun h ↦ mul_neg_of_pos_of_neg hs h⟩

/-- The arm turns by less than `2π`: the direction of edge `k` stays in `(dir 0, dir 0 + 2π)` for
`1 ≤ k ≤ n - 1`. -/
theorem dir_sub_dir_zero_mem {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    P.dir k - P.dir 0 ∈ Set.Ioo 0 (2 * π) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have := P.dir_succ_sub_mem 0
    exact ⟨this.1, by linarith [this.2, pi_pos]⟩
  | succ k hk ih =>
    obtain ⟨h0, h2⟩ := ih (by omega)
    obtain ⟨t0, tπ⟩ := P.dir_succ_sub_mem k
    refine ⟨by linarith, ?_⟩
    by_cases hπ : P.dir k - P.dir 0 ≤ π
    · linarith
    -- edge `k` goes strictly down, so edge `k + 1` does too
    have hsin : Real.sin (P.dir k - P.dir 0) < 0 := by
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := P.dir k - P.dir 0 - 2 * π)
        (by linarith) (by linarith)
      rwa [Real.sin_sub_two_pi] at this
    have hk1 : cross (P.edge 0) (P.edge (k + 1)) < 0 := by
      by_cases hkn' : k + 3 ≤ n
      · exact P.cross_edge_zero_succ_neg hk hkn' ((P.cross_edge_zero_neg_iff k).mpr hsin)
      · rw [show k + 1 = n - 1 by omega]
        exact P.cross_edge_zero_last_neg
    have hs1 := (P.cross_edge_zero_neg_iff (k + 1)).mp hk1
    by_contra hge
    push Not at hge
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := P.dir (k + 1) - P.dir 0 - 2 * π)
      (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith

theorem dir_mono : Monotone P.dir :=
  monotone_nat_of_le_succ fun i ↦ by linarith [(P.dir_succ_sub_mem i).1]

theorem dir_strictMono : StrictMono P.dir :=
  strictMono_nat_of_lt_succ fun i ↦ by linarith [(P.dir_succ_sub_mem i).1]

/-- Every arm edge direction is within `π` of the chord direction `dir (n - 1) - π`. -/
theorem abs_dir_sub_chord_le {i : ℕ} (hi : i ≤ n - 1) :
    |P.dir i - (P.dir (n - 1) - π)| ≤ π := by
  have h3 := P.atLeastThree
  have hlt := (P.dir_sub_dir_zero_mem (k := n - 1) (by omega) (by omega)).2
  have h0 := P.dir_mono (Nat.zero_le i)
  have hn := P.dir_mono hi
  rw [abs_le]
  constructor <;> linarith

/-- The arm edges `0, …, n - 2` are strictly within `π` of the chord direction. -/
theorem abs_dir_sub_chord_lt {i : ℕ} (hi : i < n - 1) :
    |P.dir i - (P.dir (n - 1) - π)| < π := by
  have h3 := P.atLeastThree
  have hlt := (P.dir_sub_dir_zero_mem (k := n - 1) (by omega) (by omega)).2
  have h0 := P.dir_mono (Nat.zero_le i)
  have hn := P.dir_strictMono hi
  rw [abs_lt]
  constructor <;> linarith

/-- The chord of the arm is the sum of its edges and points along `dir (n - 1) - π`. -/
theorem sum_edge_eq : ∑ i ∈ Finset.range (n - 1), P.edge i =
    P.side (P.idx (n - 1)) * Complex.exp (((P.dir (n - 1) - π : ℝ) : ℂ) * Complex.I) := by
  have h3 := P.atLeastThree
  have hsum : ∑ i ∈ Finset.range (n - 1), P.edge i = P.z (n - 1) - P.z 0 :=
    Finset.sum_range_sub P.z (n - 1)
  have he : P.z (n - 1) - P.z 0 = -P.edge (n - 1) := by
    rw [edge, Nat.sub_add_cancel (by omega), z_n]; ring
  rw [hsum, he, P.edge_eq, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

/-- The hypothesis `hθ` of `arm_lemma_angles` for the arm of `P`. -/
theorem chord_eq :
    ∑ i ∈ Finset.range (n - 1), (P.side (P.idx i) : ℂ) * Complex.exp (P.dir i * Complex.I) =
      ‖∑ i ∈ Finset.range (n - 1), (P.side (P.idx i) : ℂ) * Complex.exp (P.dir i * Complex.I)‖ *
        Complex.exp (((P.dir (n - 1) - π : ℝ) : ℂ) * Complex.I) := by
  have hs : ∑ i ∈ Finset.range (n - 1), (P.side (P.idx i) : ℂ) *
      Complex.exp (P.dir i * Complex.I) = ∑ i ∈ Finset.range (n - 1), P.edge i :=
    Finset.sum_congr rfl fun i _ ↦ (P.edge_eq i).symm
  rw [hs, P.sum_edge_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (P.side_pos _).le]

end PlanarPolygon

end ChordDirection

/-! ### Proof of the planar arm lemma

Larger interior angles of `Q` mean smaller turns, so the directions of `Q` spread less than those
of `P` (`abs_dir_sub_le_of_angle_le`), and `arm_lemma_angles` gives `planar_arm_le`. Equal closing
sides force equal angles by `arm_lemma_angles_eq` (`planar_arm_eq`); the converse applies
`planar_arm_le` both ways.
-/

section PlanarArm

open Real Finset

namespace PlanarPolygon

variable {n : ℕ} (P : PlanarPolygon n)

/-- The closing side is the length of the sum of the arm edges. -/
theorem closing_eq : P.closing =
    ‖∑ i ∈ range (n - 1), (P.side (P.idx i) : ℂ) * Complex.exp (P.dir i * Complex.I)‖ := by
  have hs : ∑ i ∈ range (n - 1), (P.side (P.idx i) : ℂ) * Complex.exp (P.dir i * Complex.I) =
      P.z (n - 1) - P.z 0 :=
    (sum_congr rfl fun i _ ↦ (P.edge_eq i).symm).trans (sum_range_sub P.z (n - 1))
  have hf : P.first = P.idx 0 := Fin.ext (Nat.zero_mod n).symm
  have hl : P.last = P.idx (n - 1) := Fin.ext (Nat.mod_eq_of_lt (by have := P.pos; omega)).symm
  rw [hs, closing, hf, hl, dist_comm, dist_eq_norm, ← toC.norm_map, map_sub]
  rfl

/-- If the interior angles of `Q` are at least those of `P` along the arm, the lifted
directions of `Q` turn no more than those of `P` between arm edges `i ≤ j`. -/
theorem dir_sub_le_of_angle_le (Q : PlanarPolygon n)
    (hangle : ∀ i : Fin n, 0 < i.val → i.val + 1 < n → P.angle i ≤ Q.angle i)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 2 ≤ n) : Q.dir j - Q.dir i ≤ P.dir j - P.dir i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hP := P.dir_succ_sub j
    have hQ := Q.dir_succ_sub j
    have hv : (P.idx (j + 1)).val = j + 1 := Nat.mod_eq_of_lt (by omega)
    have ha := hangle (P.idx (j + 1)) (by omega) (by omega)
    have hidx : Q.angle (Q.idx (j + 1)) = Q.angle (P.idx (j + 1)) := rfl
    linarith [ih (by omega)]

/-- The Lipschitz hypothesis `hlip` of `arm_lemma_angles` for `P` against `Q`. -/
theorem abs_dir_sub_le_of_angle_le (Q : PlanarPolygon n)
    (hangle : ∀ i : Fin n, 0 < i.val → i.val + 1 < n → P.angle i ≤ Q.angle i)
    {i j : ℕ} (hi : i + 2 ≤ n) (hj : j + 2 ≤ n) : |Q.dir i - Q.dir j| ≤ |P.dir i - P.dir j| := by
  rcases le_total i j with h | h
  · rw [abs_sub_comm, abs_sub_comm (P.dir i), abs_of_nonneg (sub_nonneg.mpr (Q.dir_mono h)),
      abs_of_nonneg (sub_nonneg.mpr (P.dir_mono h))]
    exact P.dir_sub_le_of_angle_le Q hangle h hj
  · rw [abs_of_nonneg (sub_nonneg.mpr (Q.dir_mono h)),
      abs_of_nonneg (sub_nonneg.mpr (P.dir_mono h))]
    exact P.dir_sub_le_of_angle_le Q hangle h hi

/-- With the sides of `P`, the closing side of `Q` is the length of the sum of its arm edges. -/
theorem closing_eq_of_side (Q : PlanarPolygon n)
    (hside : ∀ i : Fin n, i.val + 1 < n → P.side i = Q.side i) : Q.closing =
      ‖∑ i ∈ range (n - 1), (P.side (P.idx i) : ℂ) * Complex.exp (Q.dir i * Complex.I)‖ := by
  rw [Q.closing_eq]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hv : (P.idx i).val = i := Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega)
  have := hside (P.idx i) (by have := mem_range.mp hi; omega)
  change (Q.side (P.idx i) : ℂ) * _ = _
  rw [this]

end PlanarPolygon

/-- Cauchy's arm lemma, inequality part: opening the interior angles of a convex arm, with its
sides fixed, does not shorten the closing side. -/
theorem planar_arm_le {n : ℕ} (P Q : PlanarPolygon n)
    (hside : ∀ i : Fin n, i.val + 1 < n → P.side i = Q.side i)
    (hangle : ∀ i : Fin n, 0 < i.val → i.val + 1 < n → P.angle i ≤ Q.angle i) :
    P.closing ≤ Q.closing := by
  have h3 := P.atLeastThree
  rw [P.closing_eq, P.closing_eq_of_side Q hside]
  exact arm_lemma_angles (by omega) (fun i _ ↦ (P.side_pos i).le) P.chord_eq
    (fun i hi ↦ P.abs_dir_sub_chord_le (by omega))
    (fun i hi j hj ↦ P.abs_dir_sub_le_of_angle_le Q hangle (by omega) (by omega))

/-- Cauchy's arm lemma, equality part: if the closing sides agree, so do all arm angles. -/
theorem planar_arm_eq {n : ℕ} (P Q : PlanarPolygon n)
    (hside : ∀ i : Fin n, i.val + 1 < n → P.side i = Q.side i)
    (hangle : ∀ i : Fin n, 0 < i.val → i.val + 1 < n → P.angle i ≤ Q.angle i)
    (heq : P.closing = Q.closing) :
    ∀ i : Fin n, 0 < i.val → i.val + 1 < n → P.angle i = Q.angle i := by
  have h3 := P.atLeastThree
  rw [P.closing_eq, P.closing_eq_of_side Q hside] at heq
  obtain ⟨θ', hθ'⟩ := arm_lemma_angles_eq (by omega) (fun i _ ↦ P.side_pos i) P.chord_eq
    (fun i hi ↦ P.abs_dir_sub_chord_lt hi)
    (fun i hi j hj ↦ P.abs_dir_sub_le_of_angle_le Q hangle (by omega) (by omega))
    (fun i j hij _ ↦ P.dir_mono hij) (fun i j hij _ ↦ Q.dir_mono hij) heq
  intro k hk0 hkn
  obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
  have hk : P.idx (j + 1) = k := by rw [← hj]; exact P.idx_val k
  have hP := P.dir_succ_sub j
  have hQ := Q.dir_succ_sub j
  have hidx : Q.angle (Q.idx (j + 1)) = Q.angle (P.idx (j + 1)) := rfl
  rw [hk] at hP hidx
  linarith [hθ' j (by omega), hθ' (j + 1) (by omega)]

/-- Cauchy's arm lemma in FormalBook's form. -/
theorem planar_arm : PlanarArmStatement := fun _ P Q hside hangle ↦
  ⟨planar_arm_le P Q hside hangle, planar_arm_eq P Q hside hangle, fun h ↦
    (planar_arm_le P Q hside hangle).antisymm (planar_arm_le Q P (fun i hi ↦ (hside i hi).symm)
      fun i h0 h1 ↦ (h i h0 h1).ge)⟩

end PlanarArm

end Chapter14

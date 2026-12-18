/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalBook.Chapter_35
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Small Kakeya sets in odd characteristic

For the closing observation on page 250 we construct a set in dimension `n + 1`.
Include the entire hyperplane with first coordinate zero. On each slice with first
coordinate `t ≠ 0`, require every other coordinate to become a square after adding `t²`.
Completing the square gives a line in every direction transverse to the hyperplane.
-/

@[expose] public section

namespace chapter35

open Finset

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Squares in the field, including zero. -/
def squares : Finset F := univ.image fun x : F => x ^ 2

/-- Apart from the singleton fiber over zero, every square has two square roots. -/
lemma two_mul_card_squares (h₂ : (2 : F) ≠ 0) :
    2 * (squares F).card = Fintype.card F + 1 := by
  let f := fun x : F => x ^ 2
  have hz : (0 : F) ∈ squares F := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have h0 : (univ.filter fun x => f x = 0) = {0} := by ext; simp [f]
  have h (y) (hy : y ∈ (squares F).erase 0) : (univ.filter fun x => f x = y).card = 2 := by
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hy
    have ha : a ≠ 0 := fun he => hne (by simp [he])
    have hna : a ≠ -a := by
      intro he
      apply mul_ne_zero h₂ ha
      rw [two_mul, ← eq_neg_iff_add_eq_zero]
      exact he
    have he : (univ.filter fun x => f x = a ^ 2) = {a, -a} := by
      ext
      simp [f, sq_eq_sq_iff_eq_or_eq_neg]
    rw [he, card_pair hna]
  have ht := sum_card_fiberwise_eq_card_filter univ (squares F) f
  have hs (x : F) (hx : x ∈ univ) : f x ∈ squares F := mem_image_of_mem f hx
  rw [filter_true_of_mem hs, card_univ,
    ← sum_erase_add _ _ hz, h0, card_singleton, sum_const_nat h] at ht
  have := card_erase_add_one hz
  omega

lemma card_squares (h₂ : (2 : F) ≠ 0) : (squares F).card = (Fintype.card F + 1) / 2 := by
  have := two_mul_card_squares F h₂
  omega

/-- Parametrize the nonzero slices and the exceptional hyperplane separately. -/
def slicePoint (n : ℕ) :
    ({t : F // t ≠ 0} × (Fin n → squares F)) ⊕ (Fin n → F) → (Fin (n + 1) → F)
  | .inl (t, y) => Fin.cons t.val (fun i => (y i).val - t.val ^ 2)
  | .inr y => Fin.cons 0 y

/-- The slice construction, including all points needed for horizontal directions. -/
def smallKakeya (n : ℕ) : Set (Fin (n + 1) → F) := Set.range (slicePoint F n)

private lemma slicePoint_injective (n : ℕ) : Function.Injective (slicePoint F n) := by
  rintro (⟨t, x⟩ | x) (⟨u, y⟩ | y) he
  · have htu : t = u := Subtype.ext (congrFun he 0)
    subst u
    have hxy : x = y := by
      funext i
      apply Subtype.ext
      have h := congrFun he i.succ
      simpa [slicePoint] using h
    rw [hxy]
  · exact (t.property (congrFun he 0)).elim
  · exact (u.property (congrFun he 0).symm).elim
  · have hxy : x = y := by
      funext i
      simpa [slicePoint] using congrFun he i.succ
    rw [hxy]

private lemma horizontal {n : ℕ} (x : Fin (n + 1) → F) (hx : x 0 = 0) :
    x ∈ smallKakeya F n := by
  refine ⟨.inr (fun i => x i.succ), ?_⟩
  funext i
  cases i using Fin.cases with
  | zero => exact hx.symm
  | succ i => simp [slicePoint]

/-- A line of direction `v` starts with coordinate zero and has other coordinates
`(vᵢ / (2 v₀))²` whenever `v₀ ≠ 0`. -/
theorem smallKakeya_isKakeya (h₂ : (2 : F) ≠ 0) (n : ℕ) :
    IsKakeyaSet F (smallKakeya F n) := by
  intro v _
  by_cases hv : v 0 = 0
  · exact ⟨0, fun t => horizontal F _ (by simp [hv])⟩
  let a := fun i : Fin n => v i.succ / (2 * v 0)
  let w : Fin (n + 1) → F := Fin.cons 0 fun i => a i ^ 2
  refine ⟨w, fun t => ?_⟩
  by_cases ht : t * v 0 = 0
  · exact horizontal F _ (by simp [w, ht])
  let y : Fin n → squares F := fun i =>
    ⟨(a i + t * v 0) ^ 2, mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
  refine ⟨.inl (⟨t * v 0, ht⟩, y), ?_⟩
  funext i
  cases i using Fin.cases with
  | zero => simp [slicePoint, w]
  | succ i =>
    simp only [slicePoint, Fin.cons_succ, y, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha : a i * (2 * v 0) = v i.succ := div_mul_cancel₀ _ (mul_ne_zero h₂ hv)
    rw [← ha]
    ring

/-- Exact cardinality, with leading term `q^(n+1) / 2^n` for fixed `n`. -/
theorem card_smallKakeya (h₂ : (2 : F) ≠ 0) (n : ℕ) :
    Nat.card (smallKakeya F n) =
      (Fintype.card F - 1) * ((Fintype.card F + 1) / 2) ^ n + Fintype.card F ^ n := by
  have ht : Fintype.card {t : F // t ≠ 0} = Fintype.card F - 1 := by
    simp
  rw [smallKakeya, Nat.card_range_of_injective (slicePoint_injective F n),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, ht,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_squares F h₂]

private lemma density_formula (h₂ : (2 : F) ≠ 0) (n : ℕ) :
    let q := (Fintype.card F : ℝ)
    (Nat.card (smallKakeya F n) : ℝ) / q ^ (n + 1) =
      (1 - q⁻¹) * ((1 + q⁻¹) / 2) ^ n + q⁻¹ := by
  intro q
  have hp : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hs : ((squares F).card : ℝ) = (q + 1) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    unfold q
    exact_mod_cast two_mul_card_squares F h₂
  rw [card_smallKakeya F h₂, ← card_squares F h₂, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, hs]
  change ((q - 1) * ((q + 1) / 2) ^ n + q ^ n) / q ^ (n + 1) = _
  rw [show (1 + q⁻¹) / 2 = ((q + 1) / 2) / q by field_simp,
    div_pow ((q + 1) / 2) q n, pow_succ]
  field_simp

open Filter Topology

/-- In fixed dimension `n + 1` the density tends to `1 / 2^n` along any sequence of
finite fields of odd characteristic whose sizes tend to infinity. -/
theorem tendsto_smallKakeya_density (K : ℕ → Type*) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (h₂ : ∀ i, (2 : K i) ≠ 0)
    (hq : Tendsto (fun i => Fintype.card (K i)) atTop atTop) (n : ℕ) :
    Tendsto (fun i => (Nat.card (smallKakeya (K i) n) : ℝ) /
      (Fintype.card (K i) : ℝ) ^ (n + 1)) atTop (𝓝 ((1 / 2 : ℝ) ^ n)) := by
  have ht : Tendsto (fun i => (Fintype.card (K i) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hq)
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := ((hc.sub ht).mul (((hc.add ht).div_const 2).pow n)).add ht
  simp only [sub_zero, add_zero, one_mul] at h
  exact h.congr' (Eventually.of_forall fun i => (density_formula (K i) (h₂ i) n).symm)

end chapter35

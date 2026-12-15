/-
Copyright 2026 FormalBook contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AItoBit
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The third proof of Turán's theorem

Motzkin and Straus move weights between nonadjacent vertices until all positive
weights lie on a clique. On that clique, Cauchy–Schwarz bounds the sum of squares
with equality at equal weights. We work homogeneously, so the total mass can be
arbitrary and the uniform distribution can be replaced by constant weights of one.
-/

namespace chapter41

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sum of the weights at vertices adjacent to `v`. -/
def neighborMass (w : V → ℝ) (v : V) : ℝ := ∑ u ∈ G.neighborFinset v, w u

/-- On the diagonal this counts each undirected edge twice, hence gives `2 f(w)`
in the notation on p. 286. -/
def edgeForm (w z : V → ℝ) : ℝ := ∑ v, w v * neighborMass G z v

lemma edgeForm_comm (w z : V → ℝ) : edgeForm G w z = edgeForm G z w := by
  simp only [edgeForm, neighborMass, neighborFinset_eq_filter, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [G.adj_comm (u := y) (v := x), mul_ite, mul_zero, mul_comm]

/-- The vertices of positive weight. -/
noncomputable def positiveVertices (w : V → ℝ) : Finset V := {v | 0 < w v}

section Shift

variable [DecidableEq V]

/-- Move the entire weight of `j` to `i`. -/
def shiftWeight (w : V → ℝ) (i j x : V) : ℝ :=
  w x + (if x = i then w j else 0) - (if x = j then w j else 0)

lemma sum_shiftWeight (w : V → ℝ) (i j : V) :
    ∑ x, shiftWeight w i j x = ∑ x, w x := by
  simp [shiftWeight, sum_sub_distrib, sum_add_distrib]

lemma edgeForm_shiftWeight_left (w z : V → ℝ) (i j : V) :
    edgeForm G (shiftWeight w i j) z =
      edgeForm G w z + w j * neighborMass G z i - w j * neighborMass G z j := by
  simp [edgeForm, shiftWeight, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, ite_mul]

/-- Neither endpoint sees the transfer when the endpoints are nonadjacent. -/
lemma neighborMass_shiftWeight (w : V → ℝ) {v i j : V} (hi : ¬G.Adj v i) (hj : ¬G.Adj v j) :
    neighborMass G (shiftWeight w i j) v = neighborMass G w v := by
  refine sum_congr rfl fun x hx ↦ ?_
  have h := (G.mem_neighborFinset v x).mp hx
  have hxi : x ≠ i := fun h' ↦ hi (h' ▸ h)
  have hxj : x ≠ j := fun h' ↦ hj (h' ▸ h)
  simp [shiftWeight, hxi, hxj]

/-- Moving mass towards the larger neighbor sum gives the gain on p. 287. -/
theorem edgeForm_shiftWeight (w : V → ℝ) {i j : V} (h : ¬G.Adj i j) :
    edgeForm G (shiftWeight w i j) (shiftWeight w i j) =
      edgeForm G w w + 2 * w j * (neighborMass G w i - neighborMass G w j) := by
  rw [edgeForm_shiftWeight_left, edgeForm_comm G w, edgeForm_shiftWeight_left,
    neighborMass_shiftWeight G w (G.loopless.irrefl i) h,
    neighborMass_shiftWeight G w (fun h' ↦ h h'.symm) (G.loopless.irrefl j)]
  ring

end Shift

/-- Each shift removes a positive vertex and never decreases the objective. -/
theorem concentrate_on_clique (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ z : V → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = ∑ i, w i ∧
      edgeForm G w w ≤ edgeForm G z z ∧ G.IsClique (positiveVertices z : Set V) := by
  classical
  generalize hs : positiveVertices w = s
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hc : G.IsClique (s : Set V)
    · exact ⟨w, hw, rfl, le_rfl, hs.symm ▸ hc⟩
    have hex : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ¬G.Adj i j ∧
        neighborMass G w j ≤ neighborMass G w i := by
      by_contra hn
      apply hc
      intro i hi j hj hne
      by_contra hnij
      rcases le_total (neighborMass G w j) (neighborMass G w i) with h | h
      · exact hn ⟨i, hi, j, hj, hne, hnij, h⟩
      · exact hn ⟨j, hj, i, hi, hne.symm, fun h' ↦ hnij h'.symm, h⟩
    obtain ⟨i, hi, j, hj, hne, hnij, hmass⟩ := hex
    have hnonneg (x : V) : 0 ≤ shiftWeight w i j x := by
      by_cases hxj : x = j
      · simp [hxj, shiftWeight, hne.symm]
      by_cases hxi : x = i
      · simpa [shiftWeight, hxj, hxi, hne] using add_nonneg (hw i) (hw j)
      · simpa [shiftWeight, hxj, hxi] using hw x
    have hsmall : positiveVertices (shiftWeight w i j) ⊂ s := by
      have hsub : positiveVertices (shiftWeight w i j) ⊆ s := by
        intro x hx
        by_cases hxi : x = i
        · exact hxi.symm ▸ hi
        by_cases hxj : x = j
        · exact hxj.symm ▸ hj
        rw [← hs]
        simpa [positiveVertices, shiftWeight, hxi, hxj] using hx
      exact (ssubset_iff_of_subset hsub).mpr
        ⟨j, hj, by simp [positiveVertices, shiftWeight, hne.symm]⟩
    obtain ⟨z, hz, heq, hle, hc'⟩ := ih _ hsmall _ hnonneg rfl
    refine ⟨z, hz, heq.trans (sum_shiftWeight w i j), le_trans ?_ hle, hc'⟩
    rw [edgeForm_shiftWeight G w hnij]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg zero_le_two (hw j)) (sub_nonneg.mpr hmass))

/-- On a clique, the missing terms of the square of the total mass are exactly
the diagonal terms. -/
lemma edgeForm_of_clique (w : V → ℝ) (s : Finset V) (hs : G.IsClique (s : Set V))
    (hw : ∀ i, i ∉ s → w i = 0) :
    edgeForm G w w = (∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, w i ^ 2 := by
  classical
  have hmass (i : V) (hi : i ∈ s) : neighborMass G w i = (∑ j ∈ s, w j) - w i := by
    rw [← sum_erase_eq_sub hi]
    symm
    refine sum_subset ?_ ?_
    · intro j hj
      obtain ⟨hne, hj'⟩ := mem_erase.mp hj
      exact (G.mem_neighborFinset i j).mpr (hs hi hj' hne.symm)
    · intro j hj h
      exact hw j fun hj' ↦ h (mem_erase.mpr ⟨((G.mem_neighborFinset i j).mp hj).ne.symm, hj'⟩)
  calc
    _ = ∑ i ∈ s, w i * neighborMass G w i := by
      symm
      exact sum_subset (subset_univ s) fun i _ hi ↦ by rw [hw i hi, zero_mul]
    _ = ∑ i ∈ s, (w i * (∑ j ∈ s, w j) - w i ^ 2) := by
      exact sum_congr rfl fun i hi ↦ by rw [hmass i hi, mul_sub, sq]
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, sq]

/-- Homogeneous Motzkin–Straus bound, for any upper bound `r` on clique size. -/
theorem motzkin_straus (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) {r : ℕ} (hr : G.cliqueNum ≤ r) :
    (r : ℝ) * edgeForm G w w ≤ ((r : ℝ) - 1) * (∑ i, w i) ^ 2 := by
  obtain ⟨z, hz, hsum, hle, hc⟩ := concentrate_on_clique G w hw
  let s := positiveVertices z
  have hzero (i : V) (hi : i ∉ s) : z i = 0 := by
    exact le_antisymm (not_lt.mp fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)) (hz _)
  have heq : ∑ i ∈ s, z i = ∑ i, w i :=
    (sum_subset (subset_univ s) (fun i _ h ↦ hzero i h)).trans hsum
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) z
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard : (#s : ℝ) ≤ r := by exact_mod_cast hc.card_le_cliqueNum.trans hr
  have hs := hcs.trans (mul_le_mul_of_nonneg_right hcard
    (sum_nonneg (fun i _ ↦ sq_nonneg (z i))))
  refine le_trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg r)) ?_
  rw [edgeForm_of_clique G z s hc hzero, ← heq]
  linarith

/-- The third proof of (1). Constant weights of one give the degree sum. -/
theorem turan_motzkin_straus {r : ℕ} (hr : 0 < r) (hG : G.CliqueFree (r + 1)) :
    2 * r * #G.edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 := by
  have hc : G.cliqueNum ≤ r := by
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    exact Nat.le_of_not_gt fun h ↦ hs.not_cliqueFree (hG.mono h)
  have h := motzkin_straus G (fun _ ↦ 1) (fun _ ↦ zero_le_one) hc
  simp [edgeForm, neighborMass, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges] at h
  have ht : 2 * (r : ℝ) * #G.edgeFinset ≤ ((r - 1 : ℕ) : ℝ) * Fintype.card V ^ 2 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
    linarith
  exact_mod_cast ht

/-- The maximum of the original objective on probability distributions is
attained by putting uniform mass on any largest clique. -/
theorem motzkin_straus_max [Nonempty V] :
    IsGreatest {x : ℝ | ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        edgeForm G w w / 2 = x}
      ((1 - 1 / (G.cliqueNum : ℝ)) / 2) := by
  classical
  have hk : (0 : ℝ) < G.cliqueNum :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
  constructor
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    let w : V → ℝ := fun i ↦ if i ∈ s then (G.cliqueNum : ℝ)⁻¹ else 0
    have hzero (i : V) (hi : i ∉ s) : w i = 0 := ite_eq_right hi
    have hsum : ∑ i ∈ s, w i = 1 := by
      rw [sum_congr rfl (g := fun _ ↦ (G.cliqueNum : ℝ)⁻¹) (fun _ hi ↦ ite_eq_left hi),
        sum_const, hs.card_eq, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']
    refine ⟨w, fun i ↦ ?_, ?_, ?_⟩
    · by_cases hi : i ∈ s
      · simp [w, hi]
      · exact le_of_eq (hzero i hi).symm
    · exact (sum_subset (subset_univ s) (fun i _ h ↦ hzero i h)).symm.trans hsum
    · have hsq : ∑ i ∈ s, w i ^ 2 = (G.cliqueNum : ℝ)⁻¹ := by
        calc
          _ = ∑ i ∈ s, w i * (G.cliqueNum : ℝ)⁻¹ := by
            refine sum_congr rfl fun i hi ↦ ?_
            rw [sq, show w i = (G.cliqueNum : ℝ)⁻¹ from ite_eq_left hi]
          _ = _ := by rw [← sum_mul, hsum, one_mul]
      rw [edgeForm_of_clique G w s hs.isClique hzero, hsum, hsq, one_pow, one_div]
  · rintro x ⟨w, hw, hsum, rfl⟩
    have h := motzkin_straus G w hw le_rfl
    rw [hsum, one_pow, mul_one] at h
    apply div_le_div_of_nonneg_right _ zero_le_two
    apply le_of_mul_le_mul_left _ hk
    rwa [mul_sub, mul_one, one_div, mul_inv_cancel₀ hk.ne']

end chapter41

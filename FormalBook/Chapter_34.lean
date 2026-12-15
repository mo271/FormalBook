/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import FormalBook.Ch34.BressoudZeilberger
public import FormalBook.Ch34.Glaisher
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Topology.Instances.Int

/-!
# Identities versus bijections

We work coefficientwise in integer formal power series. Marking each distinct part
with a factor of `y` gives both (6) and (10). The companion modules contain both bijections.
Glaisher's bijection proves (7). The Bressoud–Zeilberger involution proves (9),
which determines the inverse series in (8). We use Mathlib's definitions of
partitions and the pentagonal series, without using its pentagonal number theorem.
-/

public section

namespace chapter34

open Finset Nat.Partition PowerSeries PowerSeries.WithPiTopology

/-- Equation (4). Each factor records the multiplicity of one possible part. -/
theorem partition_product :
    (∏' i : ℕ, ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) =
      PowerSeries.mk (fun n ↦ (Fintype.card (Nat.Partition n) : ℤ)) := by
  simpa [restricted] using (powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ ↦ True)).symm

/-- Equation (5), omitting the even factors. -/
theorem odd_product :
    (∏' i : ℕ, if ¬Even (i + 1) then ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) =
      PowerSeries.mk (fun n ↦ (#(odds n) : ℤ)) :=
  (powerSeriesMk_card_restricted_eq_tprod ℤ (¬Even ·)).symm

/-- The coefficient of degree `n` counts partitions into distinct parts, with each
partition weighted by `y` raised to its number of parts. -/
theorem marked_product (y : ℤ) :
    (∏' i : ℕ, (1 + y • X ^ (i + 1) : ℤ⟦X⟧)) =
      PowerSeries.mk (fun n ↦ ∑ p ∈ distincts n, y ^ p.parts.card) := by
  let f : ℕ → ℕ → ℤ := fun _ m ↦ if m < 2 then y else 0
  trans genFun f
  · rw [genFun_eq_tprod]
    apply tprod_congr
    intro i
    rw [tsum_eq_single 0]
    · simp only [f, zero_add, Nat.one_lt_ofNat, ite_true, mul_one]
      rfl
    · intro j hj
      simp only [f, ite_eq_right (show ¬j + 1 < 2 by omega)]
      exact zero_smul ℤ _
  · ext n
    rw [coeff_genFun, coeff_mk, ← countRestricted_two, countRestricted, sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [f, Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply,
      prod_ite_zero, prod_const, Multiset.mem_toFinset]
    split_ifs with h
    · have hmem : p ∈ countRestricted n 2 := mem_filter.mpr ⟨mem_univ _, h⟩
      rw [countRestricted_two] at hmem
      rw [Multiset.toFinset_card_of_nodup (mem_filter.mp hmem).2]
    · rfl

/-- Equations (6) and (7). The two descriptions give the same generating function. -/
theorem distinct_product :
    (∏' i : ℕ, (1 + X ^ (i + 1) : ℤ⟦X⟧)) =
      PowerSeries.mk (fun n ↦ (#(distincts n) : ℤ)) := by
  simpa using marked_product 1

theorem odd_eq_distinct :
    (∏' i : ℕ, if ¬Even (i + 1) then ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) =
      ∏' i : ℕ, (1 + X ^ (i + 1) : ℤ⟦X⟧) := by
  simp_rw [odd_product, distinct_product, card_odds_eq_card_distincts_bijective]

open BressoudZeilberger in
/-- Equation (9), including the constant term. Reindex the convolution over the
pentagonal numbers and apply the sign-reversing involution. -/
theorem partition_recurrence (n : ℕ) :
    ∑ k ∈ range (n + 1), (pentagonalSeries ℤ).coeff k *
      (Fintype.card (Nat.Partition (n - k)) : ℤ) = if n = 0 then 1 else 0 := by
  let f (j : Index n) := b j.val
  have hf : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (neg_injective (pentagonal_injective h))
  have hs : univ.image f ⊆ range (n + 1) := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le j.property)
  trans ∑ j : Index n, (j.val.negOnePow : ℤ) * Fintype.card (Nat.Partition (n - b j.val))
  · rw [← sum_subset hs, sum_image hf.injOn]
    · apply sum_congr rfl
      intro j _
      simp only [f, b, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg, Int.cast_id]
    · intro k hk hnot
      have hk' : k ∉ Set.range pentagonal := by
        rintro ⟨j, rfl⟩
        have hj : b (-j) ≤ n := by
          simpa [b] using Nat.le_of_lt_succ (mem_range.mp hk)
        exact hnot (mem_image.mpr ⟨⟨-j, hj⟩, mem_univ _, by simp [f, b]⟩)
      rw [coeff_pentagonalSeries_eq_zero ℤ hk', zero_mul]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact signed_recurrence_zero
    · rw [ite_eq_right hn.ne']
      exact signed_recurrence hn

/-- The recurrence says that the pentagonal series inverts the partition series. -/
theorem pentagonal_mul_partitions :
    pentagonalSeries ℤ * PowerSeries.mk (fun n ↦ (Fintype.card (Nat.Partition n) : ℤ)) = 1 := by
  ext n
  rw [coeff_mul, coeff_one]
  simp only [coeff_mk]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (pentagonalSeries ℤ).coeff i * (Fintype.card (Nat.Partition j) : ℤ)) n).trans
    (partition_recurrence n)

/-- Each geometric series in (4) cancels the corresponding factor in (8). -/
theorem partitions_mul_euler_product :
    PowerSeries.mk (fun n ↦ (Fintype.card (Nat.Partition n) : ℤ)) *
      (∏' i : ℕ, (1 - X ^ (i + 1) : ℤ⟦X⟧)) = 1 := by
  have h : Multipliable fun i : ℕ ↦ ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) := by
    simpa using multipliable_powerSeriesMk_card_restricted ℤ (fun _ ↦ True)
  rw [← partition_product, ← h.tprod_mul (multipliable_one_sub_X_pow ℤ)]
  have he (i : ℕ) : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) = 1 := by
    simp_rw [pow_mul]
    apply tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    simp
  simp_rw [he, tprod_one]

/-- Equation (8) follows by uniqueness of the inverse. -/
theorem euler_product_eq_pentagonal :
    (∏' i : ℕ, (1 - X ^ (i + 1) : ℤ⟦X⟧)) = pentagonalSeries ℤ :=
  (left_inv_eq_right_inv pentagonal_mul_partitions partitions_mul_euler_product).symm

/-- Equation (8), using the single integer index from page 244.
The book's `b(j)` is `pentagonal (-j)`. -/
theorem pentagonal_theorem :
    (∏' i : ℕ, (1 - X ^ (i + 1) : ℤ⟦X⟧)) =
      ∑' j : ℤ, (j.negOnePow : ℤ⟦X⟧) * X ^ pentagonal j := by
  rw [euler_product_eq_pentagonal, pentagonalSeries_eq_tsum]

/-- Even-length distinct partitions minus odd-length distinct partitions. -/
def imbalance (n : ℕ) : ℤ :=
  (#{p ∈ distincts n | Even p.parts.card} : ℤ) - #{p ∈ distincts n | Odd p.parts.card}

/-- Equation (10), followed by comparison with Euler's product. -/
theorem imbalance_eq_coeff (n : ℕ) : imbalance n = (pentagonalSeries ℤ).coeff n := by
  have h := marked_product (-1)
  simp only [neg_smul, one_smul, ← sub_eq_add_neg, euler_product_eq_pentagonal] at h
  rw [h, coeff_mk, imbalance, ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rcases Nat.even_or_odd p.parts.card with he | ho
  · simp [he, he.neg_one_pow, ← Nat.not_even_iff_odd]
  · simp [ho, ho.neg_one_pow, Nat.not_even_iff_odd.mpr ho]

theorem imbalance_pentagonal (j : ℤ) : imbalance (pentagonal j) = j.negOnePow := by
  rw [imbalance_eq_coeff, coeff_pentagonalSeries_pentagonal]
  exact Int.cast_id

theorem imbalance_eq_zero_iff (n : ℕ) : imbalance n = 0 ↔ n ∉ Set.range pentagonal := by
  rw [imbalance_eq_coeff, coeff_pentagonalSeries_eq_zero_iff]

end chapter34

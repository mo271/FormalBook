/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Glaisher's bijection

For an odd part `i` of multiplicity `m`, take one part `2^k * i` for each set bit
`k` of `m`. Uniqueness of the decomposition into a power of two and an odd part
ensures distinctness. The inverse replaces each part by copies of its odd factor.

This proves identity (7) of Chapter 34 independently of generating functions.
-/

open Finset Nat Nat.Partition

namespace chapter34

namespace Glaisher

variable {n i j k l : ℕ}

/-- Remove all factors of two from a part. -/
def oddPart (x : ℕ) : ℕ := x / 2 ^ x.factorization 2

lemma exponent (hi : Odd i) (k : ℕ) : (2 ^ k * i).factorization 2 = k := by
  have h : ¬2 ∣ i := mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hi)
  have hi' : i ≠ 0 := fun e ↦ h (by simp [e])
  rw [factorization_mul (pow_ne_zero _ Nat.two_pos.ne') hi', Finsupp.add_apply,
    factorization_pow_self prime_two, factorization_eq_zero_of_not_dvd h, add_zero]

lemma oddPart_mul (hi : Odd i) (k : ℕ) : oddPart (2 ^ k * i) = i := by
  rw [oddPart, exponent hi, Nat.mul_div_cancel_left _ (Nat.pow_pos Nat.two_pos)]

lemma odd_oddPart {x : ℕ} (hx : 0 < x) : Odd (oddPart x) := by
  obtain ⟨k, i, hi, rfl⟩ := exists_eq_two_pow_mul_odd hx.ne'
  rwa [oddPart_mul hi]

lemma reconstruct (x : ℕ) : 2 ^ x.factorization 2 * oddPart x = x := by
  obtain rfl | hx := Nat.eq_zero_or_pos x
  · simp [oddPart]
  obtain ⟨k, i, hi, rfl⟩ := exists_eq_two_pow_mul_odd hx.ne'
  rw [oddPart_mul hi, exponent hi]

lemma factor_unique (hi : Odd i) (hj : Odd j) (h : 2 ^ k * i = 2 ^ l * j) :
    i = j ∧ k = l := by
  constructor
  · simpa only [oddPart_mul hi, oddPart_mul hj] using congrArg oddPart h
  · simpa only [exponent hi, exponent hj] using congrArg (fun x ↦ x.factorization 2) h

lemma odd_of_mem (p : ↥(odds n)) (hi : i ∈ p.val.parts) : Odd i :=
  Nat.not_even_iff_odd.mp ((mem_filter.mp p.property).2 i hi)

/-- Collect the distinct parts specified by the binary digits of each count. -/
def packedParts (p : ↥(odds n)) : Finset ℕ :=
  p.val.parts.toFinset.biUnion fun i ↦
    (p.val.parts.count i).bitIndices.toFinset.image fun k ↦ 2 ^ k * i

lemma sum_packedParts (p : ↥(odds n)) : ∑ x ∈ packedParts p, x = n := by
  unfold packedParts
  rw [sum_biUnion]
  · conv_rhs => rw [← p.val.parts_sum, sum_multiset_count]
    refine sum_congr rfl fun i hi ↦ ?_
    have hoi := odd_of_mem p (Multiset.mem_toFinset.mp hi)
    rw [sum_image]
    · rw [← sum_mul, sum_toFinset_bitIndices_two_pow, smul_eq_mul]
    · exact fun _ _ _ _ h ↦ (factor_unique hoi hoi h).2
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hxi
    obtain ⟨l, _, h⟩ := mem_image.mp hxj
    exact hij (factor_unique (odd_of_mem p (Multiset.mem_toFinset.mp hi))
      (odd_of_mem p (Multiset.mem_toFinset.mp hj)) h.symm).1

lemma mem_packedParts (p : ↥(odds n)) (hi : Odd i) :
    2 ^ k * i ∈ packedParts p ↔ k ∈ (p.val.parts.count i).bitIndices.toFinset := by
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp h
    obtain ⟨l, hl, h⟩ := mem_image.mp hj'
    obtain ⟨rfl, rfl⟩ := factor_unique (odd_of_mem p (Multiset.mem_toFinset.mp hj)) hi h
    exact hl
  · intro hk
    have him : i ∈ p.val.parts := by
      by_contra h
      simp [Multiset.count_eq_zero_of_notMem h] at hk
    exact mem_biUnion.mpr ⟨i, Multiset.mem_toFinset.mpr him, mem_image.mpr ⟨k, hk, rfl⟩⟩

/-- Pack equal odd parts according to the bits of their multiplicities. -/
def pack (p : ↥(odds n)) : ↥(distincts n) :=
  ⟨⟨(packedParts p).val, by
      intro x hx
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp (show x ∈ packedParts p from hx)
      obtain ⟨k, _, rfl⟩ := mem_image.mp h
      exact Nat.mul_pos (Nat.pow_pos Nat.two_pos) (p.val.parts_pos (Multiset.mem_toFinset.mp hi)),
    (Finset.sum_val _).trans (sum_packedParts p)⟩,
    mem_filter.mpr ⟨mem_univ _, (packedParts p).nodup⟩⟩

/-- Replace a part by a power of two copies of its odd factor. -/
def splitPart (x : ℕ) : Multiset ℕ :=
  Multiset.replicate (2 ^ x.factorization 2) (oddPart x)

lemma split_sum (x : ℕ) : (splitPart x).sum = x := by
  rw [splitPart, Multiset.sum_replicate, smul_eq_mul, reconstruct]

lemma split_odd (q : ↥(distincts n)) (hi : i ∈ q.val.parts.bind splitPart) : Odd i := by
  obtain ⟨x, hx, hi⟩ := Multiset.mem_bind.mp hi
  rw [Multiset.eq_of_mem_replicate hi]
  exact odd_oddPart (q.val.parts_pos hx)

/-- Unpack a partition into distinct parts by splitting off powers of two. -/
def unpack (q : ↥(distincts n)) : ↥(odds n) :=
  ⟨⟨q.val.parts.bind splitPart,
    fun hi ↦ by obtain ⟨a, ha⟩ := split_odd q hi; omega,
    by simp [Multiset.sum_bind, split_sum, q.val.parts_sum]⟩,
    mem_filter.mpr ⟨mem_univ _, fun _ hi ↦ Nat.not_even_iff_odd.mpr (split_odd q hi)⟩⟩

lemma digits_unpack (q : ↥(distincts n)) (i : ℕ) :
    ((unpack q).val.parts.count i).bitIndices.toFinset =
      (q.val.parts.toFinset.filter (fun x ↦ oddPart x = i)).image
        (fun x ↦ x.factorization 2) := by
  let s := q.val.parts.toFinset.filter (fun x ↦ oddPart x = i)
  have hinj : Set.InjOn (fun x : ℕ ↦ x.factorization 2) (s : Set ℕ) := by
    intro x hx y hy hxy
    change x.factorization 2 = y.factorization 2 at hxy
    calc
      x = 2 ^ x.factorization 2 * oddPart x := (reconstruct x).symm
      _ = 2 ^ y.factorization 2 * oddPart y := by
        rw [hxy, (mem_filter.mp hx).2, (mem_filter.mp hy).2]
      _ = y := reconstruct y
  have hc : (unpack q).val.parts.count i =
      ∑ k ∈ s.image (fun x ↦ x.factorization 2), 2 ^ k := by
    change Multiset.count i (q.val.parts.bind splitPart) = _
    rw [Multiset.count_bind, sum_image hinj]
    unfold s
    rw [sum_filter]
    simp only [splitPart, Multiset.count_replicate]
    have hn : q.val.parts.Nodup := (mem_filter.mp q.property).2
    rw [Finset.sum, Multiset.toFinset_val, hn.dedup]
  rw [hc, toFinset_bitIndices_sum_two_pow]

lemma mem_digits_unpack (q : ↥(distincts n)) (hi : Odd i) :
    k ∈ ((unpack q).val.parts.count i).bitIndices.toFinset ↔ 2 ^ k * i ∈ q.val.parts := by
  rw [digits_unpack]
  constructor
  · intro hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨hx', hh⟩ := mem_filter.mp hx
    rw [← hh, reconstruct]
    exact Multiset.mem_toFinset.mp hx'
  · intro hx
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx, oddPart_mul hi k⟩,
      exponent hi k⟩

theorem unpack_pack (p : ↥(odds n)) : unpack (pack p) = p := by
  apply Subtype.ext
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro i
  by_cases hi : Odd i
  · apply Finset.equivBitIndices.injective
    ext k
    exact (mem_digits_unpack (pack p) hi).trans (mem_packedParts p hi)
  · rw [Multiset.count_eq_zero_of_notMem (fun h ↦ hi (odd_of_mem (unpack (pack p)) h)),
      Multiset.count_eq_zero_of_notMem (fun h ↦ hi (odd_of_mem p h))]

theorem pack_unpack (q : ↥(distincts n)) : pack (unpack q) = q := by
  apply Subtype.ext
  apply Nat.Partition.ext
  have hn : q.val.parts.Nodup := (mem_filter.mp q.property).2
  apply (Multiset.Nodup.toFinset_inj (packedParts (unpack q)).nodup hn)
  ext x
  rw [Multiset.mem_toFinset, Multiset.mem_toFinset]
  obtain rfl | hx := Nat.eq_zero_or_pos x
  · exact iff_of_false (fun h ↦ (Nat.lt_irrefl 0) ((pack (unpack q)).val.parts_pos h))
      (fun h ↦ (Nat.lt_irrefl 0) (q.val.parts_pos h))
  obtain ⟨k, i, hi, rfl⟩ := exists_eq_two_pow_mul_odd hx.ne'
  exact (mem_packedParts (unpack q) hi).trans (mem_digits_unpack q hi)

end Glaisher

/-- **Glaisher's bijection** from odd to distinct partitions, including `n = 0`. -/
def glaisher (n : ℕ) : ↥(odds n) ≃ ↥(distincts n) where
  toFun := Glaisher.pack
  invFun := Glaisher.unpack
  left_inv := Glaisher.unpack_pack
  right_inv := Glaisher.pack_unpack

theorem card_odds_eq_card_distincts_bijective (n : ℕ) : #(odds n) = #(distincts n) := by
  simpa using Fintype.card_congr (glaisher n)

end chapter34

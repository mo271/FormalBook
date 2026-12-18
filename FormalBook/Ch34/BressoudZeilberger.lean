/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The Bressoud–Zeilberger involution

We pair two weighted partitions of the same total size. At index `j` the partition
consists of a largest part `m` and a remainder `r`. At index `j + 1` we raise all
parts of `r` by one and add `c` ones, where `m = #r + c + 3j + 2`.

We allow a virtual largest part 0 when the partition is empty. This makes the
formula work at both endpoints of the range of pentagonal numbers. The empty
partition at index zero is the sole exception and contributes the constant term.

* D. Bressoud and D. Zeilberger, *Bijecting Euler's partitions-recurrence* (1985).
-/

namespace chapter34.BressoudZeilberger

open Multiset

variable {p r : Multiset ℕ} {m c n : ℕ} {j : ℤ}

/-- The book uses a plus sign in the linear term of the pentagonal number. -/
def b (j : ℤ) := pentagonal (-j)

lemma b_succ (j : ℤ) : (b (j + 1) : ℤ) = b j + 3 * j + 2 := by
  unfold b
  linarith [two_mul_natCast_pentagonal_neg j, two_mul_natCast_pentagonal_neg (j + 1)]

/-- All parts of the multiset are positive. -/
def Positive (p : Multiset ℕ) : Prop := ∀ x ∈ p, 0 < x

/-- The largest part, or zero when the multiset is empty. -/
def largest (p : Multiset ℕ) : ℕ := p.toFinset.sup id

/-- Remove one occurrence of the largest part. -/
def rest (p : Multiset ℕ) : Multiset ℕ := p.erase (largest p)

/-- Insert a distinguished part, ignoring zero. -/
def put (m : ℕ) (r : Multiset ℕ) := if m = 0 then r else m ::ₘ r

/-- Increase each part by one and adjoin `c` parts equal to one. -/
def raiseParts (r : Multiset ℕ) (c : ℕ) :=
  r.map Nat.succ + replicate c 1

/-- Delete the one-parts and decrease the remaining parts by one. -/
def lowerParts (p : Multiset ℕ) :=
  (p.filter (· ≠ 1)).map Nat.pred

lemma le_largest {x : ℕ} (h : x ∈ p) : x ≤ largest p :=
  Finset.le_sup (f := id) (mem_toFinset.mpr h)

lemma largest_mem (h : p ≠ 0) : largest p ∈ p := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_zero h
  have hh : p.toFinset.Nonempty := ⟨x, mem_toFinset.mpr hx⟩
  have := Finset.sup_mem_of_nonempty (f := id) hh
  simpa [largest] using this

lemma parts_zero (hp : Positive p) (h : largest p = 0) : p = 0 := by
  by_contra hn
  have := hp _ (largest_mem hn)
  omega

lemma decompose (hp : Positive p) : put (largest p) (rest p) = p := by
  by_cases h : largest p = 0
  · rw [parts_zero hp h]
    simp [put, rest, largest]
  · rw [put, ite_eq_right h, rest, cons_erase (largest_mem (by
      rintro rfl
      simp [largest] at h))]

lemma largest_put (h : largest r ≤ m) : largest (put m r) = m := by
  unfold put
  split
  · omega
  · simp [largest]
    exact fun _ hx ↦ (le_largest hx).trans h

lemma rest_put (hr : Positive r) (h : largest r ≤ m) : rest (put m r) = r := by
  rw [rest, largest_put h, put]
  split
  · have hh : largest r = 0 := by omega
    rw [parts_zero hr hh]
    simp
  · simp

lemma lower_raise (hr : Positive r) : lowerParts (raiseParts r c) = r := by
  have h : (r.map Nat.succ).filter (· ≠ 1) = r.map Nat.succ := by
    refine filter_eq_self.mpr ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have := hr y hy
    omega
  have h' : (replicate c 1).filter (· ≠ 1) = 0 :=
    filter_eq_nil.mpr fun _ hx ↦ not_not.mpr (eq_of_mem_replicate hx)
  simp [lowerParts, raiseParts, filter_add, h, h', map_map]

lemma raise_lower (hp : Positive p) : raiseParts (lowerParts p) (p.count 1) = p := by
  have h : (p.filter (· ≠ 1)).map (Nat.succ ∘ Nat.pred) = p.filter (· ≠ 1) := by
    conv_rhs => rw [← map_id (p.filter (· ≠ 1))]
    apply map_congr rfl
    intro x hx
    have := hp x (mem_filter.mp hx).1
    exact Nat.succ_pred_eq_of_pos this
  rw [raiseParts, lowerParts, map_map, h, ← Multiset.filter_eq', add_comm]
  exact filter_add_not _ _

lemma positive_lower (hp : Positive p) : Positive (lowerParts p) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  obtain ⟨hy, hy'⟩ := mem_filter.mp hy
  have := hp y hy
  change 0 < y - 1
  omega

lemma positive_raise (r : Multiset ℕ) (c : ℕ) : Positive (raiseParts r c) := by
  intro x hx
  rcases mem_add.mp hx with hx | hx
  · obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    omega
  · rw [eq_of_mem_replicate hx]
    decide

lemma positive_put (hr : Positive r) (m : ℕ) : Positive (put m r) := by
  unfold put
  split
  · exact hr
  intro x hx
  rcases mem_cons.mp hx with rfl | hx
  · omega
  exact hr _ hx

lemma card_raise (r : Multiset ℕ) (c : ℕ) : card (raiseParts r c) = card r + c := by
  simp [raiseParts]

lemma sum_raise (r : Multiset ℕ) (c : ℕ) :
    (raiseParts r c).sum = r.sum + card r + c := by
  have h : (r.map Nat.succ).sum = r.sum + card r := by
    induction r using Multiset.induction_on with
    | empty => simp
    | cons x r ih => simp only [map_cons, sum_cons, card_cons, ih]; omega
  simp [raiseParts, h]

lemma sum_put (m : ℕ) (r : Multiset ℕ) : (put m r).sum = m + r.sum := by
  unfold put
  split <;> simp_all

lemma largest_raise (h : largest r ≤ m) : largest (raiseParts r c) ≤ m + 1 := by
  apply Finset.sup_le
  intro x hx
  change x ≤ m + 1
  rcases mem_add.mp (mem_toFinset.mp hx) with hx | hx
  · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact Nat.succ_le_succ ((le_largest hy).trans h)
  · rw [eq_of_mem_replicate hx]
    omega

/-- The two branches on a pair consisting of the integer index and the partition. -/
def step (x : ℤ × Multiset ℕ) : ℤ × Multiset ℕ :=
  let j := x.1
  let p := x.2
  if (largest p : ℤ) ≤ card p + 3 * j then
    (j - 1, put ((card p : ℤ) + 3 * j - 1).toNat (lowerParts p))
  else
    (j + 1, raiseParts (rest p) ((largest p : ℤ) - card (rest p) - 3 * j - 2).toNat)

lemma step_put (hr : Positive r) (h : largest r ≤ m)
    (he : (m : ℤ) = card r + (c : ℤ) + 3 * j + 2) :
    step (j, put m r) = (j + 1, raiseParts r c) := by
  have hc : card (put m r) ≤ card r + 1 := by
    unfold put
    split <;> simp
  simp only [step, largest_put h, rest_put hr h]
  rw [ite_eq_right (by omega), show ((m : ℤ) - card r - 3 * j - 2).toNat = c by omega]

lemma step_raise (hr : Positive r) (h : largest r ≤ m)
    (he : (m : ℤ) = card r + (c : ℤ) + 3 * j + 2) :
    step (j + 1, raiseParts r c) = (j, put m r) := by
  have := largest_raise (c := c) h
  simp only [step, card_raise, lower_raise hr]
  rw [ite_eq_left (by omega), add_sub_cancel_right,
    show (((card r + c : ℕ) : ℤ) + 3 * (j + 1) - 1).toNat = m by omega]

/-- The state at index `j` is a partition of `n - b j`. Keeping the total as
an equality prevents a spurious empty partition when `b j > n`. -/
def Valid (n : ℕ) (x : ℤ × Multiset ℕ) : Prop :=
  Positive x.2 ∧ x.2.sum + b x.1 = n

lemma paired {x : ℤ × Multiset ℕ} (hn : 0 < n) (hx : Valid n x) :
    ∃ (j : ℤ) (r : Multiset ℕ) (m c : ℕ), Positive r ∧ largest r ≤ m ∧
      (m : ℤ) = card r + (c : ℤ) + 3 * j + 2 ∧
      (x = (j, put m r) ∨ x = (j + 1, raiseParts r c)) := by
  obtain ⟨j, p⟩ := x
  change Positive p ∧ p.sum + b j = n at hx
  obtain ⟨hp, hw⟩ := hx
  by_cases h : (largest p : ℤ) ≤ card p + 3 * j
  · have ht : 1 ≤ (card p : ℤ) + 3 * j := by
      by_contra! hh
      have hz := parts_zero hp (by omega)
      subst p
      rw [card_zero] at hh h
      have hj : j = 0 := by omega
      subst j
      have hb : b 0 = 0 := by simp [b, pentagonal_def]
      rw [sum_zero, hb] at hw
      omega
    let m := ((card p : ℤ) + 3 * j - 1).toNat
    refine ⟨j - 1, lowerParts p, m, p.count 1, positive_lower hp, ?_, ?_,
      Or.inr (by rw [sub_add_cancel, raise_lower hp])⟩
    · apply Finset.sup_le
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp (mem_toFinset.mp hx)
      have := le_largest (mem_filter.mp hy).1
      change y - 1 ≤ m
      omega
    · have hcard := card_raise (lowerParts p) (p.count 1)
      rw [raise_lower hp] at hcard
      omega
  · let c := ((largest p : ℤ) - card (rest p) - 3 * j - 2).toNat
    refine ⟨j, rest p, largest p, c, fun x hx ↦ hp x (erase_subset _ _ hx), ?_, ?_,
      Or.inl (by rw [decompose hp])⟩
    · apply Finset.sup_le
      intro x hx
      exact le_largest (erase_subset _ _ (mem_toFinset.mp hx))
    · by_cases hz : largest p = 0
      · have := parts_zero hp hz
        subst p
        simp [c, rest, largest] at *
        omega
      · have hcard := congrArg Multiset.card (decompose hp)
        rw [put, ite_eq_right hz, card_cons] at hcard
        omega

lemma step_spec {x : ℤ × Multiset ℕ} (hn : 0 < n) (hx : Valid n x) :
    Valid n (step x) ∧ step (step x) = x ∧
      (step x).1.negOnePow = -x.1.negOnePow := by
  obtain ⟨j, r, m, c, hr, h, he, hx'⟩ := paired hn hx
  have hw : (put m r).sum + b j = (raiseParts r c).sum + b (j + 1) := by
    rw [sum_put, sum_raise]
    have := b_succ j
    omega
  rcases hx' with rfl | rfl
  · rw [step_put hr h he, step_raise hr h he]
    exact ⟨⟨positive_raise _ _, hw.symm.trans hx.2⟩, rfl, Int.negOnePow_succ _⟩
  · rw [step_raise hr h he, step_put hr h he]
    refine ⟨⟨positive_put hr _, hw.trans hx.2⟩, rfl, ?_⟩
    simp [Int.negOnePow_succ]

/-- The finite set of admissible integer indices, with no truncation of the endpoints. -/
abbrev Index (n : ℕ) := { j : ℤ // b j ≤ n }

noncomputable instance indexFintype (n : ℕ) : Fintype (Index n) :=
  Fintype.ofInjective
    (fun j : Index n ↦ (⟨b j.val, Nat.lt_succ_of_le j.property⟩ : Fin (n + 1))) (by
      intro i j h
      exact Subtype.ext (neg_injective (pentagonal_injective (congrArg Fin.val h))))

/-- Partition data with the index made explicit. -/
abbrev Family (n : ℕ) := Σ j : Index n, Nat.Partition (n - b j.val)

/-- Encode an indexed partition as a valid integer and multiset pair. -/
def encode (x : Family n) : {x // Valid n x} :=
  ⟨(x.1.val, x.2.parts), fun _ h ↦ x.2.parts_pos h,
    by simp only [x.2.parts_sum, Nat.sub_add_cancel x.1.property]⟩

/-- Recover the indexed partition from a valid integer and multiset pair. -/
def decode (x : {x // Valid n x}) : Family n :=
  ⟨⟨x.val.1, by have := x.property.2; omega⟩,
    ⟨x.val.2, fun {i} hi ↦ x.property.1 i hi, Nat.eq_sub_of_add_eq x.property.2⟩⟩

lemma decode_encode (x : Family n) : decode (encode x) = x := rfl
lemma encode_decode (x : {x // Valid n x}) : encode (decode x) = x := rfl

/-- Bressoud and Zeilberger's involution on the disjoint union of partition sets. -/
def involution (hn : 0 < n) (x : Family n) : Family n :=
  decode ⟨step (encode x).val, (step_spec hn (encode x).property).1⟩

theorem involutive (hn : 0 < n) : Function.Involutive (involution hn) := by
  intro x
  unfold involution
  apply Eq.trans _ (decode_encode x)
  exact congrArg decode (Subtype.ext (step_spec hn (encode x).property).2.1)

theorem sign_reversing (hn : 0 < n) (x : Family n) :
    (involution hn x).1.val.negOnePow = -x.1.val.negOnePow :=
  (step_spec hn (encode x).property).2.2

/-- The signed form of the even-index versus odd-index partition recurrence. -/
theorem signed_recurrence (hn : 0 < n) :
    ∑ j : Index n, (j.val.negOnePow : ℤ) *
      Fintype.card (Nat.Partition (n - b j.val)) = 0 := by
  let f := fun x : Family n ↦ (x.1.val.negOnePow : ℤ)
  let e : Equiv.Perm (Family n) := (involutive hn).toPerm
  have h : (∑ x, f x) = -∑ x, f x := by
    conv_lhs => rw [← Equiv.sum_comp e f]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ((involution hn x).1.val.negOnePow : ℤ) = -_
    rw [sign_reversing]
    rfl
  have hz : (∑ x, f x) = 0 := by omega
  rw [Fintype.sum_sigma] at hz
  simpa [f, mul_comm] using hz

/-- For size zero only the empty partition with index zero contributes. -/
theorem signed_recurrence_zero :
    ∑ j : Index 0, (j.val.negOnePow : ℤ) *
      Fintype.card (Nat.Partition (0 - b j.val)) = 1 := by
  let z : Index 0 := ⟨0, by simp [b, pentagonal_def]⟩
  have hz (j : Index 0) : j = z := by
    have h : b j.val = b z.val := by
      have := j.property
      have := z.property
      omega
    exact Subtype.ext (neg_injective (pentagonal_injective h))
  rw [Finset.sum_eq_single z]
  · simp [z, Fintype.card_unique]
  · exact fun i _ h ↦ (h (hz i)).elim
  · simp

end chapter34.BressoudZeilberger

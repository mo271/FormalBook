/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import FormalBook.Chapter_36
import FormalBook.Chapter_24
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Permanents and the power of entropy

We use entropy in bits in the appendix. For the proof of Brégman's theorem we work with
unnormalized weights and natural logarithms. Multiplying the entropy by the total mass and
by `log 2` avoids a normalization at each step of the chain rule.
-/

open Finset Real

noncomputable section

namespace chapter37

variable {α β : Type*}

/-! ## The entropy bound for arbitrary positive weights -/

/-- The tangent-line inequality for `-x log x`, including its equality condition. -/
private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * log y ≤ x * log x + (y - x) ∧
      (x * log y = x * log x + (y - x) ↔ x = y) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne', mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at h
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    by_contra hn
    have hne : y / x ≠ 1 := fun e => hn ((div_eq_one_iff_eq hx.ne').mp e).symm
    have hlt := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hy hx) hne) hx
    rw [log_div hy.ne' hx.ne', mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at hlt
    linarith
  · rintro rfl
    simp

private lemma massBound {s : Finset α} (hs : s.Nonempty) (w : α → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) {m : ℝ} (hm : ∑ i ∈ s, w i = m) :
    m * log m ≤ (∑ i ∈ s, w i * log (w i)) + m * log s.card ∧
      (m * log m = (∑ i ∈ s, w i * log (w i)) + m * log s.card ↔
        ∀ i ∈ s, w i = m / s.card) := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hp : 0 < m := hm ▸ sum_pos hw hs
  have ht := fun i hi => tangent (hw i hi) (div_pos hp hn)
  have he := sum_eq_sum_iff_of_le (fun i hi => (ht i hi).1)
  have hl := sum_le_sum (fun i hi => (ht i hi).1)
  rw [← sum_mul, hm, log_div hp.ne' hn.ne', sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne', hm, sub_self, add_zero] at hl he
  refine ⟨by linarith, ?_⟩
  rw [show (m * log m = (∑ i ∈ s, w i * log (w i)) + m * log s.card) ↔
      m * (log m - log s.card) = ∑ i ∈ s, w i * log (w i) by rw [mul_sub, sub_eq_iff_eq_add],
    he]
  exact forall_congr' fun i => forall_congr' fun hi => by
    simpa only [log_div hp.ne' hn.ne'] using (ht i hi).2

/-! ## Appendix, facts (A), (B) and (C) -/

section Entropy

variable [Fintype α] [Fintype β]

/-- Shannon entropy in bits. A zero-weight outcome contributes zero. -/
def entropy (p : α → ℝ) : ℝ := -(∑ i, p i * log (p i)) / log 2

/-- Outcomes of positive probability. -/
def support (p : α → ℝ) : Finset α := univ.filter fun i => 0 < p i

/-- Fact (A), with equality exactly for the uniform distribution on the support. -/
theorem entropy_le_log_support (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    entropy p ≤ log (support p).card / log 2 ∧
      (entropy p = log (support p).card / log 2 ↔
        ∀ i ∈ support p, p i = 1 / (support p).card) := by
  have hz : ∀ i ∉ support p, p i = 0 := by
    intro i hi
    exact le_antisymm (not_lt.mp fun h' => hi (mem_filter.mpr ⟨mem_univ i, h'⟩)) (hp i)
  have hm : ∑ i ∈ support p, p i = 1 := by
    rw [sum_subset (subset_univ _) (fun i _ hi => hz i hi), h]
  have hs : (support p).Nonempty := by
    by_contra! he
    simp [he] at hm
  obtain ⟨hl, he⟩ := massBound hs p (fun _ hi => (mem_filter.mp hi).2) hm
  have hc : ∑ i ∈ support p, p i * log (p i) = ∑ i, p i * log (p i) :=
    sum_subset (subset_univ _) fun i _ hi => by rw [hz i hi, zero_mul]
  rw [hc, log_one, mul_zero, one_mul] at hl he
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold entropy
  rw [div_le_div_iff_of_pos_right h2, div_left_inj' h2.ne', ← he]
  exact ⟨by linarith, by constructor <;> intro ha <;> linarith⟩

/-- Conditional distribution of the second coordinate at a given first outcome. -/
def conditional (p : α → β → ℝ) (i : α) (j : β) : ℝ := p i j / ∑ k, p i k

/-- Average entropy in bits of the conditional distributions. -/
def conditionalEntropy (p : α → β → ℝ) : ℝ :=
  ∑ i, (∑ j, p i j) * entropy (conditional p i)

/-- Fact (B), the chain rule for a pair of finite random variables. -/
theorem entropy_chain (p : α → β → ℝ) (hp : ∀ i j, 0 ≤ p i j) :
    entropy (fun x : α × β => p x.1 x.2) =
      entropy (fun i => ∑ j, p i j) + conditionalEntropy p := by
  unfold conditionalEntropy entropy
  rw [Fintype.sum_prod_type, ← sum_neg_distrib, ← sum_neg_distrib, sum_div, sum_div,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  let m := ∑ j, p i j
  have hz (j : β) (hj : p i j ≠ 0) : 0 < m :=
    lt_of_lt_of_le ((hp i j).lt_of_ne (Ne.symm hj))
      (single_le_sum (fun k _ => hp i k) (mem_univ j))
  have he : ∑ j, p i j * log (p i j) =
      m * log m + m * ∑ j, conditional p i j * log (conditional p i j) := by
    rw [show m * log m = ∑ j, p i j * log m from sum_mul _ _ _, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    change _ = _ + m * (p i j / m * log (p i j / m))
    by_cases hj : p i j = 0
    · simp [hj]
    · rw [log_div hj (hz j hj).ne', ← mul_assoc, mul_div_cancel₀ _ (hz j hj).ne']
      ring
  rw [he]
  change _ = -(m * log m) / _ + m * _
  ring

/-- Fact (C), grouping the conditional distributions by the size of their support.
The finite image lists precisely the sizes encountered, including size zero for null rows. -/
theorem conditionalEntropy_le (p : α → β → ℝ) (hp : ∀ i j, 0 ≤ p i j) :
    let d := fun i => (support (conditional p i)).card
    conditionalEntropy p ≤
      ∑ k ∈ univ.image d, (∑ i with d i = k, ∑ j, p i j) * (log k / log 2) := by
  intro d
  have he : (∑ k ∈ univ.image d, (∑ i with d i = k, ∑ j, p i j) * (log k / log 2)) =
      ∑ i, (∑ j, p i j) * (log (d i) / log 2) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image d) (g := d)
      (fun i hi => mem_image_of_mem d hi) (fun i => (∑ j, p i j) * (log (d i) / log 2))]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [he]
  refine sum_le_sum fun i _ => ?_
  have hi : 0 ≤ ∑ j, p i j := sum_nonneg fun j _ => hp i j
  rcases hi.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · have hq : ∑ j, conditional p i j = 1 := by
      simp only [conditional, ← sum_div, div_self h.ne']
    exact mul_le_mul_of_nonneg_left
      (entropy_le_log_support _ (fun j => div_nonneg (hp i j) h.le) hq).1 h.le

/-- A conditional row contributes nonnegative entropy, vanishing exactly when its
positive entries (if any) take up the entire row mass. -/
private lemma row_entropy (q : β → ℝ) (hq : ∀ j, 0 ≤ q j) :
    let m := ∑ j, q j
    let h := m * entropy (fun j => q j / m)
    0 ≤ h ∧ (h = 0 ↔ ∀ j, 0 < q j → q j = m) := by
  intro m h
  have hm (j) : q j ≤ m := single_le_sum (fun k _ => hq k) (mem_univ j)
  let t := fun j => q j * (log m - log (q j))
  have he : h = (∑ j, t j) / log 2 := by
    unfold h entropy
    rw [← mul_div_assoc, mul_neg, mul_sum, ← sum_neg_distrib]
    refine congrArg (· / log 2) (sum_congr rfl fun j _ => ?_)
    unfold t
    rcases (hq j).eq_or_lt with h' | h'
    · simp [← h']
    · have hpos := h'.trans_le (hm j)
      rw [log_div h'.ne' hpos.ne', ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
      ring
  have ht (j) : 0 ≤ t j := by
    unfold t
    rcases (hq j).eq_or_lt with h' | h'
    · simp [← h']
    exact mul_nonneg h'.le (sub_nonneg.mpr (log_le_log h' (hm j)))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [he, div_eq_zero_iff, or_iff_left h2.ne', sum_eq_zero_iff_of_nonneg (fun j _ => ht j)]
  refine ⟨div_nonneg (sum_nonneg fun j _ => ht j) h2.le, ?_⟩
  constructor
  · intro hz j hj
    have hl := sub_eq_zero.mp ((mul_eq_zero.mp (hz j (mem_univ j))).resolve_left hj.ne')
    exact le_antisymm (hm j) ((log_le_log_iff (hj.trans_le (hm j)) hj).mp hl.le)
  · intro hu j _
    unfold t
    rcases (hq j).eq_or_lt with h' | h'
    · rw [← h', zero_mul]
    rw [hu j h', sub_self, mul_zero]

/-- On the support, the second outcome is determined by the first exactly when
the conditional entropy vanishes. This also handles rows of mass zero. -/
theorem conditionalEntropy_eq_zero_iff (p : α → β → ℝ) (hp : ∀ i j, 0 ≤ p i j) :
    conditionalEntropy p = 0 ↔ ∀ i j k, 0 < p i j → 0 < p i k → j = k := by
  classical
  unfold conditionalEntropy conditional
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => (row_entropy (p i) (hp i)).1)]
  constructor
  · intro h i j k hj hk
    have he := (row_entropy (p i) (hp i)).2.mp (h i (mem_univ i)) j hj
    by_contra hne
    have ht := single_le_sum (f := p i) (fun u _ => hp i u)
      (mem_erase.mpr ⟨Ne.symm hne, mem_univ k⟩)
    linarith [sum_erase_add univ (p i) (mem_univ j)]
  · intro h i _
    apply (row_entropy (p i) (hp i)).2.mpr
    intro j hj
    symm
    apply sum_eq_single_of_mem j (mem_univ _)
    intro k _ hne
    exact le_antisymm (not_lt.mp fun hk => hne (h i k j hk hj)) (hp i k)

/-- Initial segment of a sequence of observations. -/
def history (X : ℕ → α → β) (n : ℕ) (ω : α) : Fin n → β := fun j => X j ω

variable [DecidableEq β]

/-- Joint probability mass of an observation history. -/
def historyMass (p : α → ℝ) (X : ℕ → α → β) (n : ℕ) (x : Fin n → β) : ℝ :=
  ∑ ω with history X n ω = x, p ω

/-- Joint mass of the first `n` observations and the next observation. -/
def stepMass (p : α → ℝ) (X : ℕ → α → β) (n : ℕ) (x : Fin n → β) (y : β) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => history X n ω = x) with X n ω = y, p ω

/-- Fact (B) for a finite sequence of random variables on a common sample space. -/
theorem entropy_chain_sequence (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (X : ℕ → α → β) (n : ℕ) :
    entropy (historyMass p X n) =
      ∑ j ∈ range n, conditionalEntropy (stepMass p X j) := by
  induction n with
  | zero =>
    have h (x : Fin 0 → β) : historyMass p X 0 x = 1 := by
      unfold historyMass
      rw [filter_true_of_mem (fun _ _ => Subsingleton.elim _ _), hs]
    simp [entropy, h]
  | succ n ih =>
    let e : (Fin (n + 1) → β) ≃ (Fin n → β) × β :=
      (Fin.snocEquiv (fun _ => β)).symm.trans (Equiv.prodComm _ _)
    have he (v : Fin (n + 1) → β) :
        historyMass p X (n + 1) v = stepMass p X n (e v).1 (e v).2 := by
      unfold historyMass stepMass
      rw [filter_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext ω
      simp only [mem_filter, mem_univ, true_and]
      rw [← e.injective.eq_iff, Prod.ext_iff]
      rfl
    have hm (x) : ∑ y, stepMass p X n x y = historyMass p X n x :=
      sum_fiberwise _ (X n) p
    have h : entropy (historyMass p X (n + 1)) =
        entropy (fun v : (Fin n → β) × β => stepMass p X n v.1 v.2) := by
      unfold entropy
      rw [Fintype.sum_equiv e (fun v => historyMass p X (n + 1) v *
          log (historyMass p X (n + 1) v))
        (fun v => stepMass p X n v.1 v.2 * log (stepMass p X n v.1 v.2))
        (by intro v; rw [he])]
    rw [h, entropy_chain (stepMass p X n) (fun _ _ => sum_nonneg fun ω _ => hp ω),
      sum_range_succ, ← ih]
    simp_rw [hm]

end Entropy

/-! ## Revealing the rows of a perfect matching -/

open Equiv

variable {ι : Type*} [LinearOrder ι]

/-- Number of members of `D` not yet seen when we reach `i` in the order given by `τ`. -/
def remaining (D : Finset ι) (τ : Perm ι) (i : ι) : ℕ :=
  (D.filter fun j => τ i ≤ τ j).card

/-- Each rank occurs once in a fixed order. -/
private lemma sum_log_remaining (D : Finset ι) (τ : Perm ι) :
    ∑ i ∈ D, log (remaining D τ i) = log (Nat.factorial D.card) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hD
    · simp
    obtain ⟨i, hi, hmin⟩ := D.exists_min_image τ hD
    have hfirst : remaining D τ i = D.card := by
      rw [remaining, filter_true_of_mem hmin]
    have hrest : ∑ j ∈ D.erase i, log (remaining D τ j) =
        ∑ j ∈ D.erase i, log (remaining (D.erase i) τ j) := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      have hlt : τ i < τ j := (hmin j hj).lt_of_ne (τ.injective.ne hne.symm)
      have he : D.filter (fun k => τ j ≤ τ k) = (D.erase i).filter (fun k => τ j ≤ τ k) := by
        ext k
        simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨⟨fun e => hlt.not_ge (e ▸ h.2), h.1⟩, h.2⟩,
          fun h => ⟨h.1.2, h.2⟩⟩
      simp only [remaining, he]
    have hfact : Nat.factorial D.card = D.card * Nat.factorial (D.erase i).card := by
      conv_lhs => rw [← card_erase_add_one hi, Nat.factorial_succ]
      rw [card_erase_add_one hi]
    have hn := card_pos.mpr hD
    rw [← sum_erase_add _ _ hi, hfirst, hrest, ih _ (erase_ssubset hi), hfact, Nat.cast_mul,
      log_mul (by positivity) (by positivity), add_comm]

variable [Fintype ι]

/-- Relabelling the order by a swap shows that any member of `D` has the same average
logarithmic rank. Summing over the members evaluates this common average. -/
theorem sum_orders_log_remaining (D : Finset ι) {i : ι} (hi : i ∈ D) :
    ∑ τ : Perm ι, log (remaining D τ i) =
      Fintype.card (Perm ι) * ((D.card : ℝ)⁻¹ * log (Nat.factorial D.card)) := by
  have hn : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨i, hi⟩
  have hconst (j : ι) (hj : j ∈ D) : ∑ τ : Perm ι, log (remaining D τ j) =
      ∑ τ : Perm ι, log (remaining D τ i) := by
    refine Fintype.sum_equiv (Equiv.mulRight (swap i j)) _ _ fun τ => ?_
    have he : remaining D τ j = remaining D (τ * swap i j) i := by
      refine card_bijective (swap i j) (swap i j).bijective fun k => ?_
      have hk : swap i j k ∈ D ↔ k ∈ D := by
        by_cases hki : k = i
        · simp [hki, hi, hj]
        by_cases hkj : k = j
        · simp [hkj, hi, hj]
        rw [swap_apply_of_ne_of_ne hki hkj]
      simp only [mem_filter, hk, Perm.mul_apply, swap_apply_left, swap_apply_self]
    exact congrArg (fun n : ℕ => log n) he
  apply mul_left_cancel₀ hn.ne'
  calc
    _ = ∑ j ∈ D, ∑ τ : Perm ι, log (remaining D τ j) := by
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_log_remaining, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_left_comm (D.card : ℝ), ← mul_assoc (D.card : ℝ), mul_inv_cancel₀ hn.ne', one_mul]

/-- For a row `i` and matching `σ`, the rows matched to neighbors of `i`. -/
def competitors (A : ι → Finset ι) (σ : Perm ι) (i : ι) : Finset ι :=
  univ.filter fun j => σ j ∈ A i

lemma card_competitors (A : ι → Finset ι) (σ : Perm ι) (i : ι) :
    (competitors A σ i).card = (A i).card :=
  card_bijective σ σ.bijective fun j => by simp [competitors]

/-- Equation (3) and its support bound, iterated over all unrevealed rows `U`. The matchings
in `S` agree outside `U`, so splitting by the first row in `U` gives the conditional samples. -/
private lemma reveal (A : ι → Finset ι) (τ : Perm ι) (U : Finset ι) (S : Finset (Perm ι))
    (hS : S.Nonempty) (hA : ∀ σ ∈ S, ∀ i, σ i ∈ A i)
    (hU : ∀ σ ∈ S, ∀ ρ ∈ S, ∀ j ∉ U, σ j = ρ j) :
    S.card * log S.card ≤ ∑ σ ∈ S, ∑ i ∈ U, log (remaining (competitors A σ i) τ i) := by
  induction U using Finset.strongInductionOn generalizing S with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | h
    · have h1 : S.card ≤ 1 := card_le_one.mpr fun σ hσ ρ hρ =>
        Equiv.ext fun j => hU σ hσ ρ hρ j (notMem_empty _)
      simp [le_antisymm h1 (card_pos.mpr hS)]
    obtain ⟨i, hi, hmin⟩ := U.exists_min_image τ h
    let f := fun σ : Perm ι => σ i
    let T := S.image f
    let B := fun x => S.filter fun σ => f σ = x
    have hT : T.Nonempty := hS.image f
    have hB (x) (hx : x ∈ T) : (B x).Nonempty := by
      obtain ⟨σ, hσ, he⟩ := mem_image.mp hx
      exact ⟨σ, mem_filter.mpr ⟨hσ, he⟩⟩
    have hw (x) (hx : x ∈ T) : 0 < ((B x).card : ℝ) := by
      exact_mod_cast card_pos.mpr (hB x hx)
    have hm : ∑ x ∈ T, ((B x).card : ℝ) = S.card := by
      have hb : ∑ x ∈ T, (B x).card = S.card := by
        unfold B
        rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ hσ =>
          mem_image_of_mem f hσ)]
      exact_mod_cast hb
    have havail (σ) (hσ : σ ∈ S) : T.card ≤ remaining (competitors A σ i) τ i := by
      rw [← card_image_of_injective T σ.symm.injective]
      apply card_le_card
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hx
      have hu : σ.symm (ρ i) ∈ U := by
        by_contra he
        have hji := hU σ hσ ρ hρ _ he
        rw [σ.apply_symm_apply] at hji
        exact he ((ρ.injective hji) ▸ hi)
      exact mem_filter.mpr ⟨by simpa [f, competitors] using hA ρ hρ i, hmin _ hu⟩
    apply (massBound hT _ hw hm).1.trans
    have hsum : ∑ x ∈ T, ((B x).card : ℝ) * log (B x).card ≤
        ∑ σ ∈ S, ∑ j ∈ U.erase i, log (remaining (competitors A σ j) τ j) := by
      rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := f)
        (fun _ hσ => mem_image_of_mem f hσ)
        (fun σ => ∑ j ∈ U.erase i, log (remaining (competitors A σ j) τ j))]
      refine sum_le_sum fun x hx => ih _ (erase_ssubset hi) (B x) (hB x hx)
        (fun σ hσ => hA σ (mem_filter.mp hσ).1) ?_
      intro σ hσ ρ hρ j hj
      obtain ⟨hσ, hs⟩ := mem_filter.mp hσ
      obtain ⟨hρ, hr⟩ := mem_filter.mp hρ
      by_cases he : j = i
      · subst j
        exact hs.trans hr.symm
      exact hU σ hσ ρ hρ j fun hj' => hj (mem_erase.mpr ⟨he, hj'⟩)
    apply (add_le_add_left hsum _).trans
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun σ hσ => ?_
    rw [← sum_erase_add U _ hi]
    exact add_le_add le_rfl (log_le_log (by exact_mod_cast card_pos.mpr hT)
      (by exact_mod_cast havail σ hσ))

/-- Equation (1). Average the cost of revealing a matching over all orders of the rows. -/
theorem log_card_matchings_le (A : ι → Finset ι) (S : Finset (Perm ι)) (hS : S.Nonempty)
    (hA : ∀ σ ∈ S, ∀ i, σ i ∈ A i) :
    log S.card ≤ ∑ i, ((A i).card : ℝ)⁻¹ * log (Nat.factorial (A i).card) := by
  have hp : 0 < (Fintype.card (Perm ι) : ℝ) := by positivity
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  apply (mul_le_mul_iff_of_pos_left hs).mp
  apply (mul_le_mul_iff_of_pos_left hp).mp
  have h := sum_le_sum (s := univ) fun τ _ =>
    reveal A τ univ S hS hA (by simp)
  rw [sum_const, nsmul_eq_mul, card_univ, sum_comm] at h
  apply h.trans_eq
  rw [mul_left_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun σ hσ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : i ∈ competitors A σ i := by simp [competitors, hA σ hσ i]
  rw [sum_orders_log_remaining _ hi, card_competitors]

/-- Brégman's bound in the bipartite graph formulation. -/
theorem card_matchings_le (A : ι → Finset ι) (S : Finset (Perm ι))
    (hA : ∀ σ ∈ S, ∀ i, σ i ∈ A i) :
    (S.card : ℝ) ≤ ∏ i, (Nat.factorial (A i).card : ℝ) ^ ((A i).card : ℝ)⁻¹ := by
  have hp (i : ι) : 0 < (Nat.factorial (A i).card : ℝ) := by positivity
  have hpow (i : ι) : 0 < (Nat.factorial (A i).card : ℝ) ^ ((A i).card : ℝ)⁻¹ :=
    Real.rpow_pos_of_pos (hp i) _
  have hpos := prod_pos (s := univ) fun i _ => hpow i
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa using hpos.le
  apply (log_le_log_iff (by exact_mod_cast card_pos.mpr hs) hpos).mp
  rw [log_prod (fun i _ => (hpow i).ne')]
  simp_rw [log_rpow (hp _)]
  exact log_card_matchings_le A S hs hA

/-- Each perfect matching contributes exactly one to the permanent of a zero-one matrix. -/
theorem permanent_eq_card_matchings {ι : Type*} [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι ℕ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.permanent = (univ.filter fun σ : Perm ι => ∀ i, M i (σ i) = 1).card := by
  rw [← M.permanent_transpose, Matrix.permanent, card_filter]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply]
  split_ifs with h
  · exact prod_eq_one fun i _ => h i
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) ((hM i (σ i)).resolve_right hi)

/-- Theorem 1 (Brégman's theorem). The reciprocal of zero is taken to be zero in `ℝ`.
If a row vanishes there are no perfect matchings and the bound still holds. -/
theorem bregman (M : Matrix ι ι ℕ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (M.permanent : ℝ) ≤
      ∏ i, (Nat.factorial (∑ j, M i j) : ℝ) ^ ((∑ j, M i j : ℕ) : ℝ)⁻¹ := by
  let A := fun i => univ.filter fun j => M i j = 1
  have hrow (i) : ∑ j, M i j = (A i).card := by
    unfold A
    rw [card_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases hM i j with h | h <;> simp [h]
  rw [permanent_eq_card_matchings M hM]
  simp_rw [hrow]
  exact card_matchings_le A _ fun σ hσ i => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2 i⟩

/-- A zero-one matrix made of `m` all-ones diagonal blocks of size `k`. -/
def blocks (m k : ℕ) : Matrix (Fin m × Fin k) (Fin m × Fin k) ℕ :=
  Matrix.of fun i j => if i.1 = j.1 then 1 else 0

/-- Each perfect matching independently chooses a permutation in each block. -/
theorem permanent_blocks (m k : ℕ) : (blocks m k).permanent = k.factorial ^ m := by
  let f := fun σ : Fin m → Perm (Fin k) => Equiv.prodCongrRight σ
  have hf : Function.Injective f := by
    intro σ ρ he
    funext i
    apply Equiv.ext
    intro j
    exact congrArg (fun e : Perm (Fin m × Fin k) => (e (i, j)).2) he
  have hM : ∀ i j, blocks m k i j = 0 ∨ blocks m k i j = 1 := by
    intro i j
    simp only [blocks, Matrix.of_apply]
    split <;> simp
  have he : (univ.filter fun σ : Perm (Fin m × Fin k) =>
      ∀ i, blocks m k i (σ i) = 1) = univ.image f := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, blocks, Matrix.of_apply, ite_eq_left_iff,
      zero_ne_one, imp_false, not_not, mem_image]
    constructor
    · intro h
      let g := fun i j => (σ (i, j)).2
      have hinj (i) : Function.Injective (g i) := by
        intro j l hjl
        have hσ : σ (i, j) = σ (i, l) :=
          Prod.ext ((h (i, j)).symm.trans (h (i, l))) hjl
        exact congrArg Prod.snd (σ.injective hσ)
      refine ⟨fun i => Equiv.ofBijective (g i) (Finite.injective_iff_bijective.mp (hinj i)), ?_⟩
      exact Equiv.ext fun i => Prod.ext (h i) rfl
    · rintro ⟨ρ, rfl⟩ i
      rfl
  rw [permanent_eq_card_matchings _ hM, he, card_image_of_injective _ hf, card_univ,
    Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- Brégman's bound is sharp for any number of equal-sized all-ones diagonal blocks. -/
theorem bregman_sharp (m k : ℕ) (hk : 0 < k) :
    ((blocks m k).permanent : ℝ) =
      ∏ i, (Nat.factorial (∑ j, blocks m k i j) : ℝ) ^
        ((∑ j, blocks m k i j : ℕ) : ℝ)⁻¹ := by
  have hrow (i) : ∑ j, blocks m k i j = k := by
    rw [Fintype.sum_prod_type, sum_eq_single_of_mem i.1 (mem_univ _)]
    · simp [blocks]
    intro x _ hne
    simp [blocks, Ne.symm hne]
  simp_rw [hrow, permanent_blocks, Nat.cast_pow, prod_const, card_univ, Fintype.card_prod,
    Fintype.card_fin]
  rw [← rpow_mul_natCast (by positivity), Nat.cast_mul,
    mul_left_comm (k : ℝ)⁻¹, inv_mul_cancel₀ (by positivity), mul_one, rpow_natCast]

/-! ## Counting Latin squares -/

open chapter36 Function

variable {n k : ℕ}

/-- The two bounds for a regular zero-one matrix. Scaling by the reciprocal of its
common degree gives the doubly stochastic matrix needed for Chapter 24. -/
theorem regular_permanent_bounds (M : Matrix (Fin n) (Fin n) ℕ) (hk : 0 < k)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hr : ∀ i, ∑ j, M i j = k) (hc : ∀ j, ∑ i, M i j = k) :
    (k : ℝ) ^ n * (n.factorial / (n : ℝ) ^ n) ≤ M.permanent ∧
      (M.permanent : ℝ) ≤ (k.factorial : ℝ) ^ ((n : ℝ) / k) := by
  constructor
  · let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M i j
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have hN : (k : ℝ)⁻¹ • N ∈ doublyStochastic ℝ (Fin n) := by
      rw [mem_doublyStochastic_iff_sum]
      simp only [N, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← mul_sum, ← Nat.cast_sum,
        hr, hc, inv_mul_cancel₀ hk', and_true, implies_true]
      intros
      positivity
    have h := Matrix.permanent_conjecture _ hN
    rw [Matrix.permanent_smul, Fintype.card_fin, inv_pow] at h
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k : ℝ) ^ n)).trans_eq
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ hk')]
    simp only [N, Matrix.permanent, Matrix.of_apply, Nat.cast_sum, Nat.cast_prod]
  · have h := bregman M hM
    simp_rw [hr, prod_const, card_univ, Fintype.card_fin] at h
    rwa [div_eq_mul_inv, mul_comm, rpow_mul_natCast (by positivity)]

/-- All Latin squares of order `n`, with entries, rows and columns each indexed by `Fin n`. -/
def latinSquares (n : ℕ) : Finset (Fin n → Fin n → Fin n) := by
  classical
  exact univ.filter IsLatin

/-- All completions of the rows of `f` indexed by `s`. -/
def completions (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n) :=
  (latinSquares n).filter fun g => ∀ i ∈ s, g i = f i

/-- Permutations that can serve as the next row. -/
def nextRows (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n) :=
  univ.filter fun σ : Perm (Fin n) => ∀ j, σ j ∉ s.image fun i => f i j

variable {s : Finset (Fin n)} {f : Fin n → Fin n → Fin n}

/-- The number of choices for the next row is the permanent of the allowed-entry matrix. -/
theorem nextRows_bounds (hf : IsRectangle s f) (hk : n - s.card = k) (hk' : 0 < k) :
    (k : ℝ) ^ n * (n.factorial / (n : ℝ) ^ n) ≤ (nextRows s f).card ∧
      ((nextRows s f).card : ℝ) ≤ (k.factorial : ℝ) ^ ((n : ℝ) / k) := by
  let M : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun j x => if x ∉ s.image (fun i => f i j) then 1 else 0
  have hM : ∀ i j, M i j = 0 ∨ M i j = 1 := by
    intro i j
    simp only [M, Matrix.of_apply]
    split <;> simp
  have hr (j) : ∑ x, M j x = k := by
    have he : (univ.filter fun x => x ∉ s.image (fun i => f i j)) =
        (s.image fun i => f i j)ᶜ := by ext; simp
    simp only [M, Matrix.of_apply]
    rw [← card_filter, he, card_compl, card_image_of_injOn (hf.col j), Fintype.card_fin, hk]
  have hc (x) : ∑ j, M j x = k := by
    simp only [M, Matrix.of_apply]
    rw [← card_filter, hf.count_missing, Fintype.card_fin, hk]
  have he : M.permanent = (nextRows s f).card := by
    rw [permanent_eq_card_matchings M hM]
    simp [M, nextRows]
  rw [← he]
  exact regular_permanent_bounds M hk' hM hr hc

/-- Split the completions into disjoint classes according to a currently unfilled row. -/
theorem card_completions {i : Fin n} (hi : i ∉ s) :
    (completions s f).card =
      ∑ σ ∈ nextRows s f, (completions (insert i s) (update f i σ)).card := by
  classical
  let C := fun σ : Perm (Fin n) => completions (insert i s) (update f i σ)
  have he (σ : Perm (Fin n)) (g) :
      g ∈ C σ ↔ g ∈ completions s f ∧ g i = σ := by
    simp only [C, completions, mem_filter, forall_mem_insert, update_self]
    have hu : (∀ j ∈ s, g j = update f i σ j) ↔ ∀ j ∈ s, g j = f j := by
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    rw [hu]
    tauto
  have hdis : (nextRows s f : Set (Perm (Fin n))).PairwiseDisjoint C := by
    intro σ _ ρ _ hne
    refine disjoint_left.mpr fun g hσ hρ => hne (Equiv.ext fun j => ?_)
    exact congrFun (((he σ g).mp hσ).2.symm.trans ((he ρ g).mp hρ).2) j
  have hu : completions s f = (nextRows s f).biUnion C := by
    ext g
    rw [mem_biUnion]
    refine ⟨fun hg => ?_, fun ⟨σ, _, hσ⟩ => ((he σ g).mp hσ).1⟩
    obtain ⟨hg', hgs⟩ := mem_filter.mp hg
    have hL : IsRectangle univ g := (mem_filter.mp hg').2
    let σ := Equiv.ofBijective (g i) (Finite.injective_iff_bijective.mp (hL.row i (mem_univ i)))
    refine ⟨σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, (he σ g).mpr ⟨hg, rfl⟩⟩
    intro j hj
    obtain ⟨l, hl, hlj⟩ := mem_image.mp hj
    have hli : l = i := hL.col j (mem_univ l) (mem_univ i) (by
      change g l j = g i j
      rw [hgs l hl]
      exact hlj)
    exact hi (hli ▸ hl)
  rw [hu, card_biUnion hdis]

/-- Row-by-row bounds, allowing a fixed initial rectangle of any height. -/
theorem completions_bounds (hf : IsRectangle s f) (hk : n - s.card = k) :
    (∏ j ∈ range k, ((j + 1 : ℕ) : ℝ) ^ n * (n.factorial / (n : ℝ) ^ n)) ≤
      (completions s f).card ∧
    ((completions s f).card : ℝ) ≤
      ∏ j ∈ range k, ((j + 1).factorial : ℝ) ^ ((n : ℝ) / (j + 1 : ℕ)) := by
  induction k generalizing s f with
  | zero =>
    have hs : s = univ := (card_eq_iff_eq_univ _).mp
      (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin]; omega))
    subst s
    have he : completions univ f = {f} := by
      ext g
      simp only [completions, latinSquares, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => funext fun i => h.2 i trivial, by rintro rfl; exact ⟨hf, fun _ _ => rfl⟩⟩
    simp [he]
  | succ k ih =>
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
      (show s.card < (univ : Finset (Fin n)).card by rw [card_univ, Fintype.card_fin]; omega)
    have h' (σ) (hσ : σ ∈ nextRows s f) :=
      ih (hf.insert_row hi σ.injective (mem_filter.mp hσ).2)
        (by rw [card_insert_of_notMem hi]; omega)
    obtain ⟨hl, hu⟩ := nextRows_bounds hf hk (by omega)
    rw [card_completions hi, Nat.cast_sum, prod_range_succ, prod_range_succ]
    constructor
    · apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun σ hσ => (h' σ hσ).1
    · apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun σ hσ => (h' σ hσ).2

/-- Theorem 2. Two-sided bounds for the number of Latin squares of order `n`. -/
theorem latinSquares_bounds (n : ℕ) :
    (n.factorial : ℝ) ^ (2 * n) / (n : ℝ) ^ (n ^ 2) ≤ (latinSquares n).card ∧
      ((latinSquares n).card : ℝ) ≤
        ∏ j ∈ range n, ((j + 1).factorial : ℝ) ^ ((n : ℝ) / (j + 1 : ℕ)) := by
  let f := fun i j : Fin n => j
  have hf : IsRectangle ∅ f := ⟨by simp, by simp⟩
  have h := completions_bounds hf (show n - (∅ : Finset (Fin n)).card = n by simp)
  have hc : completions ∅ f = latinSquares n := by simp [completions]
  rw [hc, prod_mul_distrib, prod_pow, ← Nat.cast_prod, ← Nat.factorial_eq_prod_range_add_one,
    prod_const, card_range, div_pow, ← pow_mul, mul_div_assoc', ← pow_add, ← two_mul, ← sq] at h
  exact h

/-! ## The asymptotic formula -/

open Filter Topology

/-- The logarithmic form of the estimates (5), obtained by the tangent bound in
the two possible orders for the arguments `n` and `n + 1`. -/
private lemma factorial_estimates (hn : 0 < n) :
    n * log n - n ≤ log n.factorial ∧
      log n.factorial ≤ (n + 1 : ℝ) * log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have hq : 0 < (n : ℝ) + 1 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul hq.ne' (by positivity)]
    constructor
    · linarith [(tangent hp hq).1]
    · linarith [(tangent hq hp).1]

private def correction (n : ℕ) : ℝ := log n.factorial / n - log n

private lemma tendsto_correction : Tendsto correction atTop (𝓝 (-1)) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => -1 + log n / n + (n : ℝ)⁻¹) atTop (𝓝 (-1 : ℝ)) := by
    simpa only [add_zero, Function.comp_apply, id_eq] using
      ((tendsto_const_nhds (x := (-1 : ℝ))).add
        (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht)).add
          (tendsto_inv_atTop_zero.comp ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [correction, le_sub_iff_add_le, le_div_iff₀ hp]
    linarith [(factorial_estimates hn).1]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [correction, sub_le_iff_le_add, div_le_iff₀ hp]
    field_simp
    linarith [(factorial_estimates hn).2]

private lemma latinSquares_pos (hn : 0 < n) : 0 < ((latinSquares n).card : ℝ) :=
  lt_of_lt_of_le (by positivity) (latinSquares_bounds n).1

/-- The logarithm of the normalized count is squeezed between twice the correction
and the correction plus its Cesàro average. This avoids separate harmonic sum estimates. -/
private lemma log_latinSquares_bounds (hn : 0 < n) :
    let x := log (((latinSquares n).card : ℝ) ^ ((n : ℝ) ^ 2)⁻¹ / n)
    2 * correction n ≤ x ∧
      x ≤ correction n + (n : ℝ)⁻¹ * ∑ j ∈ range n, correction (j + 1) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL := latinSquares_pos hn
  obtain ⟨hl, hu⟩ := latinSquares_bounds n
  dsimp only
  rw [log_div (by positivity) hp.ne', log_rpow hL]
  constructor
  · have h := log_le_log (by positivity) hl
    rw [log_div (by positivity) (by positivity), log_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow] at h
    unfold correction
    field_simp
    linarith
  · have h := log_le_log hL hu
    rw [log_prod (fun j _ => by positivity)] at h
    have he (j : ℕ) : log (((j + 1).factorial : ℝ) ^ ((n : ℝ) / (j + 1 : ℕ))) =
        n * (log (j + 1).factorial / (j + 1 : ℕ)) := by
      rw [log_rpow (by positivity)]
      ring
    simp_rw [he, ← mul_sum] at h
    have hsum : ∑ j ∈ range n, log (j + 1 : ℕ) = log n.factorial := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, log_prod (by intros; positivity)]
    unfold correction
    rw [sum_sub_distrib, hsum]
    field_simp
    linarith

/-- Corollary of Theorem 2. The normalized `n²`-th root tends to `1 / e²`. -/
theorem tendsto_latinSquares :
    Tendsto (fun n : ℕ => ((latinSquares n).card : ℝ) ^ ((n : ℝ) ^ 2)⁻¹ / n)
      atTop (𝓝 (1 / (exp 1) ^ 2)) := by
  have hc : Tendsto (fun j : ℕ => correction (j + 1)) atTop (𝓝 (-1)) :=
    tendsto_correction.comp (tendsto_add_atTop_nat 1)
  have hlo := tendsto_correction.const_mul 2
  have hup := tendsto_correction.add hc.cesaro
  rw [show (2 : ℝ) * -1 = -2 by norm_num] at hlo
  rw [show (-1 : ℝ) + -1 = -2 by norm_num] at hup
  have ht : Tendsto (fun n : ℕ => log (((latinSquares n).card : ℝ) ^ ((n : ℝ) ^ 2)⁻¹ / n))
      atTop (𝓝 (-2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    · filter_upwards [eventually_gt_atTop 0] with n hn using (log_latinSquares_bounds hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (log_latinSquares_bounds hn).2
  rw [one_div, sq, ← exp_add, ← exp_neg, show -(1 + 1 : ℝ) = -2 by norm_num]
  apply ht.rexp.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := latinSquares_pos hn
  exact exp_log (by positivity)

/-! ## The question strategy interpretation of entropy

A binary word records the successive yes/no answers on the way to an outcome.
No such word can be a prefix of the word for a different outcome. We allow a zero-length
word for a deterministic source and work on the support for the upper bound.
-/

section Coding

/-- An injective prefix-free binary code. -/
def IsCode (c : α → List Bool) : Prop := ∀ i j, c i <+: c j → i = j

private def words (m : ℕ) : Finset (List Bool) :=
  univ.image (List.ofFn : (Fin m → Bool) → List Bool)

private lemma card_words (m : ℕ) : (words m).card = 2 ^ m := by
  rw [words, card_image_of_injective _ List.ofFn_injective, card_univ]
  simp

private lemma mem_words (w : List Bool) (m : ℕ) : w ∈ words m ↔ w.length = m := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, _, rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · subst m
    exact mem_image.mpr ⟨w.get, mem_univ _, List.ofFn_get _⟩

/-- Greedy construction of a prefix-free code. Add a longest word last, counting
the forbidden extensions of all shorter words by Kraft's sum. -/
private lemma realize_lengths (s : Finset α) (l : α → ℕ)
    (h : ∑ i ∈ s, (1 / 2 : ℝ) ^ l i ≤ 1) :
    ∃ c : α → List Bool, (∀ i ∈ s, (c i).length = l i) ∧
      ∀ i ∈ s, ∀ j ∈ s, c i <+: c j → i = j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => [], by simp⟩
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image l hs
    let t := s.erase a
    have ht : ∑ i ∈ t, (1 / 2 : ℝ) ^ l i < 1 := by
      rw [← sum_erase_add _ _ ha] at h
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h
    obtain ⟨c, hl, hc⟩ := ih t (erase_ssubset ha) ht.le
    let bad := fun i => (words (l a - l i)).image (fun w => c i ++ w)
    have hcard : (t.biUnion bad).card < (words (l a)).card := by
      apply lt_of_le_of_lt card_biUnion_le
      rw [card_words]
      have hbad (i : α) : (bad i).card ≤ 2 ^ (l a - l i) :=
        card_image_le.trans_eq (card_words _)
      apply lt_of_le_of_lt (sum_le_sum (fun i _ => hbad i))
      suffices (∑ i ∈ t, (2 : ℝ) ^ (l a - l i)) < (2 : ℝ) ^ l a by exact_mod_cast this
      have he : ∑ i ∈ t, (2 : ℝ) ^ (l a - l i) =
          2 ^ l a * ∑ i ∈ t, (1 / 2 : ℝ) ^ l i := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [pow_sub₀ _ (by norm_num) (hmax _ (mem_of_mem_erase hi)), one_div, inv_pow]
      rw [he]
      exact mul_lt_of_lt_one_right (by positivity) ht
    obtain ⟨w, hw, hgood⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hlen := (mem_words _ _).mp hw
    have hnew (i) (hi : i ∈ t) : ¬ c i <+: w := by
      rintro ⟨v, hv⟩
      apply hgood
      refine mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨v, (mem_words _ _).mpr ?_, hv⟩⟩
      rw [← hv, List.length_append, hl i hi] at hlen
      omega
    let d := update c a w
    have hd : d a = w := update_self ..
    have hold (i) (hi : i ∈ t) : d i = c i := update_of_ne (mem_erase.mp hi).1 ..
    refine ⟨d, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · by_cases he : i = a
      · rw [he, hd, hlen]
      rw [hold i (mem_erase.mpr ⟨he, hi⟩), hl i (mem_erase.mpr ⟨he, hi⟩)]
    · by_cases hia : i = a
      · subst i
        by_cases hja : j = a
        · exact hja.symm
        have hj' : j ∈ t := mem_erase.mpr ⟨hja, hj⟩
        rw [hd, hold j hj'] at hij
        have he := hij.eq_of_length_le (by rw [hl j hj', hlen]; exact hmax j hj)
        exact (hnew j hj' (he.symm ▸ List.prefix_refl _)).elim
      have hi' : i ∈ t := mem_erase.mpr ⟨hia, hi⟩
      rw [hold i hi'] at hij
      by_cases hja : j = a
      · rw [hja, hd] at hij
        exact (hnew i hi' hij).elim
      have hj' : j ∈ t := mem_erase.mpr ⟨hja, hj⟩
      rw [hold j hj'] at hij
      exact hc i hi' j hj' hij

variable [Fintype α]

/-- Expected number of questions for a binary code. -/
def cost (p : α → ℝ) (c : α → List Bool) : ℝ := ∑ i, p i * (c i).length

/-- The loaded die example. First ask which half contains the answer, then whether
it is the first outcome in that half. Only the remaining outcomes need a third bit. -/
theorem loaded_die :
    let p : Fin 6 → ℝ := ![1 / 3, 1 / 8, 1 / 8, 1 / 6, 1 / 8, 1 / 8]
    let c : Fin 6 → List Bool := ![[false, false], [false, true, false], [false, true, true],
      [true, false], [true, true, false], [true, true, true]]
    IsCode c ∧ cost p c = 5 / 2 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · norm_num [cost, Fin.sum_univ_succ]

/-- Shannon's lower bound, allowing null outcomes and incomplete trees. -/
theorem entropy_le_cost (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {c : α → List Bool} (hc : IsCode c) : entropy p ≤ cost p c := by
  have hinj : Injective c := fun i j he => hc i j (by rw [he])
  have hfree : InformationTheory.IsPrefixFree (α := Bool) (univ.image c) := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact congrArg c (hc i j hxy)
  have hk := hfree.finsetSum_one_div_card_pow_length_le_one
  rw [sum_image hinj.injOn] at hk
  norm_num only [Fintype.card_bool, Nat.cast_ofNat] at hk
  have hterm (i : α) : -(p i * (c i).length) * log 2 ≤
      p i * log (p i) + ((1 / 2 : ℝ) ^ (c i).length - p i) := by
    rcases (hp i).eq_or_lt with h | h
    · rw [← h]
      simp only [zero_mul, neg_zero, sub_zero, zero_add]
      positivity
    have ht := (tangent h (by positivity : 0 < (1 / 2 : ℝ) ^ (c i).length)).1
    rw [log_pow, one_div, log_inv] at ht
    linarith
  have h := sum_le_sum (s := univ) (fun i _ => hterm i)
  rw [← sum_mul, sum_neg_distrib, sum_add_distrib, sum_sub_distrib, hs] at h
  rw [entropy, cost, div_le_iff₀ (log_pos (by norm_num))]
  linarith

/-- The ceiling of the information content is realizable by a prefix-free code. -/
theorem exists_short_code (p : α → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    ∃ c, IsCode c ∧ cost p c < entropy p + 1 := by
  let l := fun i => ⌈-log (p i) / log 2⌉₊
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hk : ∑ i, (1 / 2 : ℝ) ^ l i ≤ 1 := by
    apply le_trans _ hs.le
    refine sum_le_sum fun i _ => ?_
    apply (log_le_log_iff (by positivity) (hp i)).mp
    rw [log_pow, one_div, log_inv]
    have h := (div_le_iff₀ h2).mp (Nat.le_ceil (-log (p i) / log 2))
    unfold l
    linarith
  obtain ⟨c, hl, hc⟩ := realize_lengths univ l hk
  have hne : (univ : Finset α).Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hs
    exact zero_ne_one hs
  refine ⟨c, fun i j => hc i (mem_univ i) j (mem_univ j), ?_⟩
  calc
    cost p c < ∑ i, (-(p i * log (p i)) / log 2 + p i) := by
      refine sum_lt_sum_of_nonempty hne fun i hi => ?_
      have h1 := (single_le_sum (fun j _ => (hp j).le) hi).trans_eq hs
      have hq := Nat.ceil_lt_add_one
        (div_nonneg (neg_nonneg.mpr (log_nonpos (hp i).le h1)) h2.le)
      rw [hl _ hi]
      exact (mul_lt_mul_of_pos_left hq (hp i)).trans_eq (by ring)
    _ = entropy p + 1 := by rw [sum_add_distrib, ← sum_div, sum_neg_distrib, hs, entropy]

/-- The expected number of questions for an optimal code. -/
def minimumCost (p : α → ℝ) : ℝ := sInf {r | ∃ c, IsCode c ∧ cost p c = r}

/-- A minimizing strategy exists. Below the cost of a fixed code only finitely many
length vectors can occur, since the source has positive mass at each outcome. -/
theorem minimumCost_attained (p : α → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    ∃ c, IsCode c ∧ cost p c = minimumCost p := by
  obtain ⟨d, hd, _⟩ := exists_short_code p hp hs
  let S := {r | ∃ c, IsCode c ∧ cost p c = r}
  let T := S ∩ Set.Iic (cost p d)
  let B := fun i => Set.Iic ⌊cost p d / p i⌋₊
  let f := fun l : α → ℕ => ∑ i, p i * l i
  have hf : T.Finite := by
    refine ((Set.Finite.pi (t := B) fun _ => Set.finite_Iic _).image f).subset ?_
    rintro r ⟨⟨c, _, rfl⟩, h⟩
    refine ⟨fun i => (c i).length, ?_, rfl⟩
    intro i _
    apply Nat.le_floor
    rw [le_div_iff₀ (hp i), mul_comm]
    exact (single_le_sum (f := fun j => p j * (c j).length)
      (fun j _ => mul_nonneg (hp j).le (by positivity)) (mem_univ i)).trans h
  have hd' : cost p d ∈ T := ⟨⟨d, hd, rfl⟩, le_rfl⟩
  obtain ⟨r, hr, hmin⟩ := T.exists_min_image id hf ⟨_, hd'⟩
  have hleast : IsLeast S r := by
    refine ⟨hr.1, fun x hx => ?_⟩
    rcases le_total x (cost p d) with h | h
    · exact hmin x ⟨hx, h⟩
    exact (hmin _ hd').trans h
  change sInf S ∈ S
  rw [hleast.csInf_eq]
  exact hr.1

/-- An optimal binary question strategy costs less than one bit above entropy. -/
theorem minimumCost_bounds (p : α → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    entropy p ≤ minimumCost p ∧ minimumCost p < entropy p + 1 := by
  obtain ⟨c, hc, he⟩ := minimumCost_attained p hp hs
  obtain ⟨d, hd, hu⟩ := exists_short_code p hp hs
  have hl (c) (hc : IsCode c) := entropy_le_cost p (fun i => (hp i).le) hs hc
  refine ⟨(hl c hc).trans_eq he, lt_of_le_of_lt ?_ hu⟩
  unfold minimumCost
  refine csInf_le ⟨entropy p, ?_⟩ ⟨d, hd, rfl⟩
  rintro r ⟨b, hb, rfl⟩
  exact hl b hb

/-- Joint probability mass function of `n` independent repetitions of the source. -/
def repeated (p : α → ℝ) (n : ℕ) (x : Fin n → α) : ℝ := ∏ i, p (x i)

/-- Independence adds entropies, including for the empty sample. -/
theorem repeated_entropy (p : α → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (n : ℕ) :
    (∑ x, repeated p n x) = 1 ∧ entropy (repeated p n) = n * entropy p := by
  induction n with
  | zero => simp [repeated, entropy]
  | succ n ih =>
    let e := Fin.consEquiv fun _ : Fin (n + 1) => α
    let q := fun i x => p i * repeated p n x
    have he (v : α × (Fin n → α)) : q v.1 v.2 = repeated p (n + 1) (e v) := by
      unfold repeated
      rw [Fin.prod_univ_succ]
      simp [e, q, repeated]
    have hm (i) : ∑ x, q i x = p i := by
      simp only [q, ← mul_sum, ih.1, mul_one]
    constructor
    · rw [← Fintype.sum_equiv e (fun v => q v.1 v.2) _ he, Fintype.sum_prod_type]
      simp only [hm, hs]
    · have hq (i x) : 0 ≤ q i x :=
        mul_nonneg (hp i).le (prod_nonneg fun _ _ => (hp _).le)
      have hd : entropy (repeated p (n + 1)) = entropy (fun v : α × (Fin n → α) => q v.1 v.2) := by
        unfold entropy
        rw [Fintype.sum_equiv e (fun v => q v.1 v.2 * log (q v.1 v.2))
          (fun x => repeated p (n + 1) x * log (repeated p (n + 1) x)) (by intro v; rw [he])]
      have hc (i) : conditional q i = repeated p n := by
        funext x
        rw [conditional, hm]
        exact mul_div_cancel_left₀ _ (hp i).ne'
      rw [hd, entropy_chain q hq, conditionalEntropy]
      simp_rw [hm, hc, ih.2, ← sum_mul, hs, Nat.cast_succ]
      ring

/-- Shannon's noiseless coding theorem for repeated independent finite sources. -/
theorem tendsto_minimumCost (p : α → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    Tendsto (fun n : ℕ => minimumCost (repeated p n) / n) atTop (𝓝 (entropy p)) := by
  have h (n : ℕ) := minimumCost_bounds (repeated p n)
    (fun x => prod_pos fun i _ => hp (x i)) (repeated_entropy p hp hs n).1
  have hu : Tendsto (fun n : ℕ => entropy p + (n : ℝ)⁻¹) atTop (𝓝 (entropy p)) := by
    simpa only [add_zero, comp_apply] using
      (tendsto_const_nhds (x := entropy p)).add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity), mul_comm, ← (repeated_entropy p hp hs n).2]
    exact (h n).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity), mul_comm,
      ← (repeated_entropy p hp hs n).2]
    exact (h n).2.le

end Coding

end chapter37

/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Shuffling cards

We use finite uniform sample spaces. The two shuffles can be treated together by
recording one bit on each card at each step of the inverse process. For a riffle these
bits are independent. For top-in-at-random, exactly one card gets a zero. This gives
the coupon collector bound by running the shuffle backwards, instead of tracking the
original bottom card as in the book.
-/

open Finset Equiv

namespace chapter31

noncomputable section

variable {Ω G : Type*}

/-- Total variation on a finite state space. -/
def variation [Fintype G] (P Q : G → ℝ) : ℝ := (∑ x, |P x - Q x|) / 2

/-- Uniform probability on a finite space. -/
def uniform (G : Type*) [Fintype G] : G → ℝ := fun _ ↦ 1 / Fintype.card G

/-- Law of a random variable on a finite uniform sample space. -/
def law [Fintype Ω] [DecidableEq G] (X : Ω → G) (x : G) : ℝ :=
  (#{w | X w = x} : ℝ) / Fintype.card Ω

section Variation

variable [Fintype G] [Nonempty G]

theorem sum_uniform : ∑ x : G, uniform G x = 1 := by
  have h : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  simp [uniform, h.ne']

omit [Nonempty G] in
theorem sum_law [Fintype Ω] [Nonempty Ω] [DecidableEq G] (X : Ω → G) :
    ∑ x, law X x = 1 := by
  have h : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  unfold law
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  simp [h.ne']

/-- If a common part of mass `r` is uniform, only the remaining mass
can contribute to the distance to uniformity. -/
theorem variation_le_of_uniform_part (P : G → ℝ) (hP : ∑ x, P x = 1)
    (r : ℝ) (hr : r ≤ 1) (h : ∀ x, r * uniform G x ≤ P x) :
    variation P (uniform G) ≤ 1 - r := by
  have h' (x : G) : r * uniform G x ≤ uniform G x :=
    mul_le_of_le_one_left (by unfold uniform; positivity) hr
  unfold variation
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ∑ x, (P x + uniform G x - 2 * (r * uniform G x)) := by
      exact sum_le_sum fun x _ ↦ abs_le.mpr (by constructor <;> linarith [h x, h' x])
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_uniform, hP]
      ring

/-- **Strong uniform stopping bound**, at a fixed horizon. The event `s` is
that the process has stopped by that time. The hypothesis counts the same number
of stopped histories at every final state. This includes the case of no stops. -/
theorem variation_le_of_uniform_on [Fintype Ω] [Nonempty Ω] [DecidableEq G]
    (X : Ω → G) (s : Finset Ω)
    (hs : ∀ x y, #{w ∈ s | X w = x} = #{w ∈ s | X w = y}) :
    variation (law X) (uniform G) ≤ 1 - (#s : ℝ) / Fintype.card Ω := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine variation_le_of_uniform_part _ (sum_law X) _ ?_ ?_
  · rw [div_le_one hΩ]
    exact_mod_cast card_le_univ s
  intro x
  have hcard : #s = Fintype.card G * #{w ∈ s | X w = x} := by
    calc
      #s = ∑ y, #{w ∈ s | X w = y} :=
        card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
      _ = ∑ _y : G, #{w ∈ s | X w = x} := sum_congr rfl fun y _ ↦ hs y x
      _ = _ := by simp
  unfold uniform law
  rw [hcard, Nat.cast_mul]
  calc
    _ = (#{w ∈ s | X w = x} : ℝ) / Fintype.card Ω := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hΩ.le
      exact_mod_cast card_le_card (filter_subset_filter (fun w ↦ X w = x) (subset_univ s))

omit [Nonempty G] in
/-- Half the `ℓ¹` distance is the largest difference in probabilities of an event. -/
theorem variation_isGreatest (P Q : G → ℝ) (hp : ∑ x, P x = 1) (hq : ∑ x, Q x = 1) :
    IsGreatest {r : ℝ | ∃ s : Finset G, r = |(∑ x ∈ s, P x) - ∑ x ∈ s, Q x|}
      (variation P Q) := by
  classical
  have aux (P Q : G → ℝ) (hp : ∑ x, P x = 1) (hq : ∑ x, Q x = 1) :
      variation P Q = ∑ x, max (P x - Q x) 0 := by
    calc
      _ = ((∑ x, |P x - Q x|) + ∑ x, (P x - Q x)) / 2 := by
        rw [sum_sub_distrib, hp, hq, sub_self, add_zero]; rfl
      _ = _ := by
        rw [← sum_add_distrib, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), sum_mul]
        apply sum_congr rfl
        intro x _
        rcases le_total (P x - Q x) 0 with h | h
        · rw [abs_of_nonpos h, max_eq_right h]; ring
        · rw [abs_of_nonneg h, max_eq_left h]; ring
  have ub (P Q : G → ℝ) (hp : ∑ x, P x = 1) (hq : ∑ x, Q x = 1) (s : Finset G) :
      (∑ x ∈ s, P x) - ∑ x ∈ s, Q x ≤ variation P Q := by
    rw [aux P Q hp hq, ← sum_sub_distrib]
    exact (sum_le_sum (fun x _ ↦ le_max_left (P x - Q x) 0)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ le_max_right _ _))
  constructor
  · refine ⟨univ.filter (fun x ↦ 0 ≤ P x - Q x), ?_⟩
    rw [aux P Q hp hq, ← sum_sub_distrib, sum_filter]
    simp_rw [← max_def']
    exact (abs_of_nonneg (sum_nonneg fun _ _ ↦ le_max_right _ _)).symm
  · rintro _ ⟨s, rfl⟩
    refine abs_le.mpr ⟨?_, ub P Q hp hq s⟩
    have h : variation Q P = variation P Q := by simp [variation, abs_sub_comm]
    linarith [ub Q P hq hp s]

end Variation

section Stopping

variable [Group G] [Fintype G]

/-- One step of the random walk with shuffle distribution `Q`. -/
def evolve (Q P : G → ℝ) (x : G) : ℝ := ∑ g, P (x * g⁻¹) * Q g

/-- A strong uniform stopping rule in terms of its probability masses.
`active k x` is the mass at `x` that has not stopped *before* time `k`.
The rule removes mass `p k` at that time, equally from every state. The remaining
mass evolves by the original transition probabilities. -/
structure StrongUniformRule (Q P : G → ℝ) where
  /-- Mass at each state that has not stopped before the given time. -/
  active : ℕ → G → ℝ
  /-- Total mass stopped at the given time, distributed uniformly over the states. -/
  p : ℕ → ℝ
  initial : active 0 = P
  nonneg : ∀ k, 0 ≤ p k
  available : ∀ k x, p k * uniform G x ≤ active k x
  step : ∀ k, active (k + 1) = evolve Q (fun x ↦ active k x - p k * uniform G x)

/-- **Strong uniform stopping lemma.** The variation distance after `k` steps
is bounded by the probability of not yet having stopped. The missing mass
`1 - ∑ j ≤ k, p j` needs no conditioning on null events. -/
theorem strong_uniform_bound {Q P : G → ℝ} (hQ : ∑ x, Q x = 1) (hP : ∑ x, P x = 1)
    (T : StrongUniformRule Q P) (k : ℕ) :
    variation ((evolve Q)^[k] P) (uniform G) ≤ 1 - ∑ j ∈ range (k + 1), T.p j := by
  have total (i : ℕ) : ∑ x, ((evolve Q)^[i] P) x = 1 := by
    induction i with
    | zero => exact hP
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      unfold evolve
      rw [sum_comm]
      apply Eq.trans _ hQ
      apply sum_congr rfl
      intro g _
      rw [← sum_mul]
      conv_rhs => rw [← one_mul (Q g)]
      have hs := Equiv.sum_comp (Equiv.mulRight g⁻¹) ((evolve Q)^[i] P)
      rw [ih] at hs
      exact congrArg (· * Q g) hs
  have split (i : ℕ) (x : G) :
      ((evolve Q)^[i] P) x = T.active i x + (∑ j ∈ range i, T.p j) * uniform G x := by
    induction i generalizing x with
    | zero => simp [T.initial]
    | succ i ih =>
      rw [Function.iterate_succ_apply', T.step, sum_range_succ]
      change (∑ g, ((evolve Q)^[i] P) (x * g⁻¹) * Q g) = _
      simp_rw [ih]
      unfold evolve uniform
      rw [← mul_one (((∑ j ∈ range i, T.p j) + T.p i) * (1 / (Fintype.card G : ℝ))),
        ← hQ, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
  have h (x : G) : (∑ j ∈ range (k + 1), T.p j) * uniform G x ≤
      ((evolve Q)^[k] P) x := by
    rw [split, sum_range_succ, add_mul, add_comm]
    exact add_le_add_left (T.available k x) _
  refine variation_le_of_uniform_part _ (total k) _ ?_ h
  have hs := sum_le_sum (s := univ) (fun x _ ↦ h x)
  rwa [← mul_sum, sum_uniform, mul_one, total] at hs

end Stopping

/-- **Reeds' inversion lemma** in its deterministic form. Inverting each
outcome permutes the terms in the variation distance. -/
theorem variation_inv [Group G] [Fintype G] [DecidableEq G] [Fintype Ω] (X : Ω → G) :
    variation (law fun w ↦ (X w)⁻¹) (uniform G) = variation (law X) (uniform G) := by
  unfold variation
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x ↦ ?_
  simp [law, uniform, inv_eq_iff_eq_inv]

variable {n k : ℕ} {A : Type}

/-- The product of `k` shuffles. Sampling the word uniformly means that
the choices in different rounds are independent and uniform. -/
def walk [Group G] (step : A → G) (k : ℕ) (w : Fin k → A) : G :=
  (List.ofFn (step ∘ w)).prod

theorem walk_cons [Group G] (step : A → G) (w : Fin k → A) (a : A) :
    walk step (k + 1) (Fin.cons a w) = step a * walk step k w := by
  simp [walk, List.ofFn_succ, Function.comp_def]

/-- Each card receives one bit per inverse shuffle, most recent bit first. -/
def key (d : A → Fin n → Fin 2) (w : Fin k → A) (i : Fin n) : Lex (Fin k → Fin 2) :=
  toLex fun t ↦ d (w t) i

private lemma key_cons (d : A → Fin n → Fin 2) (w : Fin k → A) (a : A) (i : Fin n) :
    key d (Fin.cons a w) i = toLex (Fin.cons (d a i) (ofLex (key d w i))) := by
  unfold key
  rw [toLex.injective.eq_iff]
  funext t
  cases t using Fin.cases <;> simp

private lemma sorted_pair {B : Type} [LinearOrder B] (f : Fin n → B)
    {i j : Fin n} (h : i < j) :
    f (Tuple.sort f i) < f (Tuple.sort f j) ∨
      f (Tuple.sort f i) = f (Tuple.sort f j) ∧ Tuple.sort f i < Tuple.sort f j := by
  rcases (Tuple.monotone_sort f h.le).lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', (Tuple.eq_sort_iff.mp rfl).2 i j h h'⟩

/-- Stable sorting by a new bit prepends that bit to the sort key. -/
theorem sort_key_cons (d : A → Fin n → Fin 2) (w : Fin k → A) (a : A) :
    Tuple.sort (key d (Fin.cons a w)) =
      Tuple.sort (key d w) * Tuple.sort (d a ∘ Tuple.sort (key d w)) := by
  let p := Tuple.sort (key d w)
  let q := Tuple.sort (d a ∘ p)
  have pair {i j : Fin n} (hij : i < j) :
      key d (Fin.cons a w) (p (q i)) < key d (Fin.cons a w) (p (q j)) ∨
      key d (Fin.cons a w) (p (q i)) = key d (Fin.cons a w) (p (q j)) ∧
        p (q i) < p (q j) := by
    rw [key_cons, key_cons]
    have lt_iff (b c : Fin 2) (x y : Fin k → Fin 2) :
        toLex (Fin.cons b x : Fin (k + 1) → Fin 2) < toLex (Fin.cons c y) ↔
          b < c ∨ b = c ∧ toLex x < toLex y :=
      Fin.pi_lex_lt_cons_cons (α := fun _ ↦ Fin 2) (· < ·)
    rw [lt_iff, toLex.injective.eq_iff, Fin.cons_inj]
    rcases sorted_pair (d a ∘ p) hij with h | ⟨e, h⟩
    · exact Or.inl (Or.inl h)
    rcases sorted_pair (key d w) h with h' | ⟨e', h'⟩
    · exact Or.inl (Or.inr ⟨e, h'⟩)
    · exact Or.inr ⟨⟨e, congrArg ofLex e'⟩, h'⟩
  apply Eq.symm
  refine Tuple.eq_sort_iff.mpr ⟨monotone_iff_forall_lt.mpr ?_, ?_⟩
  · intro i j h
    exact (pair h).elim le_of_lt (fun hh ↦ hh.1.le)
  · intro i j h e
    exact ((pair h).resolve_left e.not_lt).2

/-- The forward shuffle inverts the stable sort that moves all the
zero-labelled cards to the front. -/
def shuffle (d : A → Fin n → Fin 2) (a : A) : Perm (Fin n) :=
  (Tuple.sort (d a))⁻¹

/-- Sorting by the labels accumulated on the cards gives the inverse of
the original walk after a bijective change of the random choices.
The change accounts for the current positions of the cards. -/
theorem walk_eq_inv_sort (d : A → Fin n → Fin 2)
    (e : Perm (Fin n) → Perm A) (he : ∀ p a, d (e p a) = d a ∘ p) (k : ℕ) :
    ∃ b : Perm (Fin k → A),
      ∀ w, walk (shuffle d) k (b w) = (Tuple.sort (key d w))⁻¹ := by
  induction k with
  | zero =>
    refine ⟨Equiv.refl _, fun w ↦ ?_⟩
    have h : Monotone (key d w) := fun _ _ _ ↦ le_of_eq (Subsingleton.elim _ _)
    rw [Tuple.sort_eq_refl_iff_monotone.mpr h]
    simp [walk, ← Equiv.Perm.one_def]
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    let c := Fin.consEquiv (n := k) (fun _ ↦ A)
    let e' := Equiv.prodCongrLeft fun w : Fin k → A ↦ e (Tuple.sort (key d w))
    refine ⟨c.symm.trans (e'.trans ((Equiv.prodCongr (Equiv.refl A) b).trans c)), ?_⟩
    intro w
    obtain ⟨⟨a, t⟩, rfl⟩ := c.surjective w
    rw [Equiv.trans_apply, c.symm_apply_apply]
    change walk (shuffle d) (k + 1) (Fin.cons (e (Tuple.sort (key d t)) a) (b t)) =
      (Tuple.sort (key d (Fin.cons a t)))⁻¹
    rw [walk_cons, hb, shuffle, he, sort_key_cons, mul_inv_rev]

/-- Changing the names of the cards commutes with sorting when no keys
are tied. -/
private lemma sort_relabel {B : Type} [LinearOrder B] {f : Fin n → B}
    (hf : Function.Injective f) (p : Perm (Fin n)) :
    Tuple.sort (f ∘ p) = p⁻¹ * Tuple.sort f := by
  have h := Tuple.comp_perm_comp_sort_eq_comp_sort (f := f) (σ := p)
  rw [eq_inv_mul_iff_mul_eq]
  ext1 i
  exact hf (congrFun h i)

/-- The card names act transitively on the permutations. Thus any
relabeling-invariant set of histories with distinct keys gives uniform output. -/
theorem variation_shuffle_le [Fintype A] [Nonempty A] (d : A → Fin n → Fin 2)
    (e : Perm (Fin n) → Perm A) (he : ∀ p a, d (e p a) = d a ∘ p)
    (s : Finset (Fin k → A)) (hs : ∀ w ∈ s, Function.Injective (key d w))
    (hrel : ∀ p w, w ∈ s → e p ∘ w ∈ s) :
    variation (law (walk (shuffle d) k)) (uniform _) ≤
      1 - (#s : ℝ) / Fintype.card (Fin k → A) := by
  obtain ⟨b, hb⟩ := walk_eq_inv_sort d e he k
  let X := fun w : Fin k → A ↦ Tuple.sort (key d w)
  have hlaw : law (walk (shuffle d) k) = law (fun w ↦ (X w)⁻¹) := by
    funext x
    unfold law
    congr 2
    exact (card_bijective b b.bijective (fun w ↦ by simp [hb, X])).symm
  rw [hlaw, variation_inv]
  apply variation_le_of_uniform_on X s
  have aux (x y : Perm (Fin n)) : #{w ∈ s | X w = x} ≤ #{w ∈ s | X w = y} := by
    let p := x * y⁻¹
    refine card_le_card_of_injOn (fun w ↦ e p ∘ w) ?_ ?_
    · intro w hw
      obtain ⟨hw, h⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hrel p w hw, ?_⟩
      have hk : key d (e p ∘ w) = key d w ∘ p := by
        funext i
        simp [key, he]
      change Tuple.sort (key d w) = x at h
      unfold X
      rw [hk, sort_relabel (hs w hw), h]
      simp [p]
    · intro w _ u _ h
      funext i
      exact (e p).injective (congrFun h i)
  exact fun x y ↦ le_antisymm (aux x y) (aux y x)

section Riffle

/-- **Birthday paradox.** Count injective assignments of `n` balls to `K`
boxes, including the case `n > K` in which the product vanishes. -/
theorem birthday (n K : ℕ) (hK : 0 < K) :
    (K.descFactorial n : ℝ) / (K : ℝ) ^ n =
      ∏ i ∈ range n, (1 - (i : ℝ) / K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  by_cases hn : n ≤ K
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : (K : ℝ) ^ n = ∏ _i ∈ range n, (K : ℝ) := by simp
    rw [hpow, ← prod_div_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sub ((mem_range.mp hi).le.trans hn), sub_div, div_self hK'.ne']
  · have h : K < n := lt_of_not_ge hn
    rw [Nat.descFactorial_of_lt h, Nat.cast_zero, zero_div]
    exact (prod_eq_zero (mem_range.mpr h) (by rw [div_self hK'.ne', sub_self])).symm

/-- One Gilbert–Shannon–Reeds shuffle. Each bit string specifies the
interleaving of the two packets, including the cases of an empty packet. -/
def riffle (n : ℕ) : (Fin n → Fin 2) → Perm (Fin n) := shuffle id

/-- **Theorem 2.** After `k` shuffles, variation distance is at most
the collision probability for `n` cards in `2^k` boxes. -/
theorem riffle_bound (n k : ℕ) :
    variation (law (walk (riffle n) k)) (uniform _) ≤
      1 - ∏ i ∈ range n, (1 - (i : ℝ) / 2 ^ k) := by
  classical
  let e (p : Perm (Fin n)) := p.symm.arrowCongr (Equiv.refl (Fin 2))
  let s : Finset (Fin k → Fin n → Fin 2) := {w | Function.Injective (Function.swap w)}
  have h := variation_shuffle_le (n := n) id e (fun _ _ ↦ rfl) s
    (fun w hw ↦ fun _ _ heq ↦ (mem_filter.mp hw).2 (toLex.injective heq))
    (fun p w hw ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.comp p.injective⟩)
  let b : {w : Fin k → Fin n → Fin 2 // Function.Injective (Function.swap w)} ≃
      (Fin n ↪ (Fin k → Fin 2)) :=
    { toFun := fun w ↦ ⟨Function.swap w.val, w.property⟩
      invFun := fun f ↦ ⟨Function.swap f, f.injective⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hs : #s = (2 ^ k).descFactorial n := by
    unfold s
    rw [← Fintype.card_subtype, Fintype.card_congr b, Fintype.card_embedding_eq]
    simp
  have hw : Fintype.card (Fin k → Fin n → Fin 2) = (2 ^ k) ^ n := by
    simp [← pow_mul, mul_comm n k]
  rw [hs, hw, Nat.cast_pow, birthday n (2 ^ k) (by positivity)] at h
  simpa [riffle] using h

end Riffle

section Top

/-- Expected waiting time for a new coupon, with `r` the probability
of drawing an old coupon. The first possible waiting time is one. -/
theorem geometric_wait {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun j : ℕ ↦ (j + 1 : ℝ) * r ^ j * (1 - r)) (1 / (1 - r)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hr])).mul_right (1 - r)
  have he : 1 / (1 - r) ^ (1 + 1) * (1 - r) = 1 / (1 - r) := by
    have hh := sub_pos.mpr hr'
    norm_num
    field_simp
  rw [he] at h
  simpa using h

/-- Adding the successive geometric waiting times gives `n Hₙ`. -/
theorem coupon_expectation (n : ℕ) :
    (∑ i ∈ range n, ∑' j : ℕ, (j + 1 : ℝ) * ((i : ℝ) / n) ^ j * (1 - (i : ℝ) / n)) =
      (n : ℝ) * harmonic n := by
  unfold harmonic
  rw [Rat.cast_sum, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hi'
  have hj : n - 1 - i < n := by omega
  have hlt : ((n - 1 - i : ℕ) : ℝ) / n < 1 := by
    rw [div_lt_one hn]
    exact_mod_cast hj
  rw [(geometric_wait (by positivity) hlt).tsum_eq, Rat.cast_inv, Rat.cast_natCast]
  have he : 1 - ((n - 1 - i : ℕ) : ℝ) / n = ((i + 1 : ℕ) : ℝ) / n := by
    rw [sub_div' hn.ne']
    have hsum : ((n - 1 - i : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) = n := by
      exact_mod_cast (show n - 1 - i + (i + 1) = n by omega)
    rw [one_mul, sub_eq_of_eq_add' hsum.symm]
  rw [he, one_div, inv_div, div_eq_mul_inv]

/-- The selected card is the only one with a zero bit. -/
def singleBit (a i : Fin n) : Fin 2 := if i = a then 0 else 1

/-- A top-in-at-random shuffle. Its inverse moves the card at position
`a` to the front, preserving the order of the other cards. -/
def top (n : ℕ) : Fin n → Perm (Fin n) := shuffle singleBit

theorem top_apply_self [NeZero n] (a : Fin n) : top n a a = 0 := by
  let p := Tuple.sort (singleBit a)
  have h : singleBit a (p 0) ≤ singleBit a (p (p.symm a)) :=
    Tuple.monotone_sort (singleBit a) (Fin.zero_le (p.symm a))
  rw [p.apply_symm_apply] at h
  have ha : p 0 = a := by
    by_contra hn
    simp [singleBit, hn] at h
  change p.symm a = 0
  exact p.symm_apply_eq.mpr ha.symm

theorem top_strictMonoOn (a : Fin n) :
    StrictMonoOn (top n a) {i | i ≠ a} := by
  let p := Tuple.sort (singleBit a)
  intro i hi j hj hij
  change p.symm i < p.symm j
  by_contra! h
  rcases h.lt_or_eq with h' | h'
  · have hb : singleBit a (p (p.symm j)) = singleBit a (p (p.symm i)) := by
      simp [singleBit, show i ≠ a from hi, show j ≠ a from hj]
    have hji := (Tuple.eq_sort_iff.mp rfl).2 _ _ h' hb
    exact hij.not_ge (by simpa [p] using hji.le)
  · exact hij.ne (p.symm.injective h'.symm)

/-- In `k` independent drawings from `n` coupons, the number of histories
missing at least one coupon is at most `n (n-1)^k`. -/
theorem coupon_count (n k : ℕ) :
    #{w : Fin k → Fin n | ¬Function.Surjective w} ≤ n * (n - 1) ^ k := by
  classical
  let miss (i : Fin n) : Finset (Fin k → Fin n) := {w | ∀ t, w t ≠ i}
  have hm (i : Fin n) : #(miss i) = (n - 1) ^ k := by
    let b : {w : Fin k → Fin n // ∀ t, w t ≠ i} ≃ (Fin k → {x : Fin n // x ≠ i}) :=
      { toFun := fun w t ↦ ⟨w.val t, w.property t⟩
        invFun := fun w ↦ ⟨fun t ↦ (w t).val, fun t ↦ (w t).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    unfold miss
    rw [← Fintype.card_subtype, Fintype.card_congr b, Fintype.card_fun,
      Fintype.card_subtype_compl (fun x ↦ x = i), Fintype.card_subtype_eq]
    simp
  calc
    _ ≤ #(univ.biUnion miss) := by
      apply card_le_card
      intro w hw
      have hw' := (mem_filter.mp hw).2
      unfold Function.Surjective at hw'
      push Not at hw'
      obtain ⟨i, hi⟩ := hw'
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    _ ≤ ∑ i, #(miss i) := card_biUnion_le
    _ = _ := by simp [hm]

/-- Coupon collector estimate in the book's time window. -/
theorem coupon_estimate {c : ℝ} (hn : 0 < n)
    (hk : (n : ℝ) * Real.log n + c * n ≤ k) :
    (n : ℝ) * (1 - 1 / (n : ℝ)) ^ k ≤ Real.exp (-c) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hi : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one h).mpr hn')
  calc
    _ ≤ (n : ℝ) * Real.exp (-(1 / (n : ℝ))) ^ k := by
      gcongr
      linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
    _ = Real.exp (Real.log n - k / n) := by
      rw [← Real.exp_nat_mul, Real.exp_sub, Real.exp_log h, mul_neg,
        ← mul_div_assoc, mul_one, Real.exp_neg]
      simp only [div_eq_mul_inv]
    _ ≤ _ := by
      rw [Real.exp_le_exp, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h]
      linarith

/-- **Theorem 1**, first in terms of the exact union bound on the
coupon collector's tail. -/
theorem top_coupon_bound [NeZero n] (k : ℕ) :
    variation (law (walk (top n) k)) (uniform _) ≤
      (n : ℝ) * (1 - 1 / (n : ℝ)) ^ k := by
  let s : Finset (Fin k → Fin n) := {w | Function.Surjective w}
  have he (p : Perm (Fin n)) (a : Fin n) : singleBit (p.symm a) = singleBit a ∘ p := by
    funext i
    simp [singleBit, Equiv.eq_symm_apply]
  have hs (w) (hw : w ∈ s) : Function.Injective (key singleBit w) := by
    intro i j h
    obtain ⟨t, ht⟩ := (mem_filter.mp hw).2 i
    have e : singleBit (w t) i = singleBit (w t) j :=
      congrArg (fun x : Lex (Fin k → Fin 2) ↦ ofLex x t) h
    by_contra hij
    simp [ht, singleBit, Ne.symm hij] at e
  have h := variation_shuffle_le singleBit (fun p ↦ p.symm) he s hs
    (fun p w hw ↦ mem_filter.mpr ⟨mem_univ _, p.symm.surjective.comp (mem_filter.mp hw).2⟩)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : #s + #{w : Fin k → Fin n | ¬Function.Surjective w} = n ^ k := by
    rw [show s = univ.filter (fun w : Fin k → Fin n ↦ Function.Surjective w) from rfl,
      card_filter_add_card_filter_not, card_univ]
    simp
  have hcount : n ^ k ≤ #s + n * (n - 1) ^ k := hc ▸ Nat.add_le_add_left (coupon_count n k) _
  have hreal : (n : ℝ) ^ k ≤ (#s : ℝ) + n * ((n : ℝ) - 1) ^ k := by
    simpa [Nat.cast_sub hn] using (Nat.cast_le (α := ℝ)).mpr hcount
  refine h.trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  rw [show 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / n by rw [sub_div, div_self hn'.ne'],
    div_pow, ← mul_div_assoc, sub_le_iff_le_add, ← add_div, one_le_div (by positivity)]
  linarith

/-- After at least `n log n + c n` top-in-at-random shuffles, the variation
distance to uniform is at most `exp (-c)`. In particular this holds at the
ceiling used in the book. -/
theorem top_bound [NeZero n] {c : ℝ} (hk : (n : ℝ) * Real.log n + c * n ≤ k) :
    variation (law (walk (top n) k)) (uniform _) ≤ Real.exp (-c) :=
  (top_coupon_bound k).trans (coupon_estimate (Nat.pos_of_ne_zero (NeZero.ne n)) hk)

end Top

end

end chapter31

/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching, Nick Kuhn
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.GroupTheory.ClassEquation
import Mathlib.Algebra.GroupWithZero.Action.Center

@[expose] public section

open Finset Subring Polynomial Complex BigOperators Nat
/-!
# Every finite division ring is a field

Formalization of Chapter 6 of *Proofs from THE BOOK* (Wedderburn's Little Theorem):
every finite division ring is commutative, proved via the class equation,
centralizer subspaces over the center, and cyclotomic polynomials.
-/


-- Define cyclotomic polynomials and check their basic properties


-- TODO: find the appropriate lemmas for use in the end of the proof...
example (i j : ℕ) (gj: 0 ≠ j) (h: i ∣ j): i ≤ j:= by
  rcases h with ⟨c, h₀⟩
  rcases em (c = 0) with hc | h
  · by_contra
    rw [hc] at h₀
    exact gj h₀.symm
  · calc
      i ≤ i*c := le_mul_of_le_of_one_le rfl.ge (zero_lt_iff.mpr h)
      _ = j := h₀.symm

lemma le_abs_of_dvd {i j : ℤ} (gj: 0 ≠ j) (h: i ∣ j) : |i| ≤ |j| := by
  rcases h with ⟨c, h₀⟩
  rcases em (c = 0) with hc | h
  · by_contra
    rw [hc, mul_zero] at h₀
    exact gj h₀.symm
  · calc
      |i| = |i| * 1 := by simp
      _ ≤ |i| * |c| := by gcongr 1; exact Int.one_le_abs h
      _ = |i * c| := (abs_mul i c).symm
      _ = |j| := by rw [h₀.symm]

/-- The `n`-th cyclotomic polynomial over the integers. -/
noncomputable
def phi (n : ℕ) : ℤ[X] := cyclotomic n ℤ

lemma phi_dvd (n : ℕ) : phi n ∣ X ^ n - 1 := by
  rw [phi]
  exact cyclotomic.dvd_X_pow_sub_one n ℤ

lemma phi_div_2 (n : ℕ) (k : ℕ) (h₂ : k ∣ n) (h₃ : k < n) :
    (X ^ k - 1) * (phi n)∣ (X ^ n - 1) :=
  X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (Nat.mem_properDivisors.mpr ⟨h₂, h₃⟩)


variable {R : Type _}  [DecidableEq R] [DivisionRing R]

/-- For every primitive `n`-th root of unity `lamb` with `1 < n` and every `q : ℕ`,
    `|(X - lamb).eval q| > q - 1`. -/
theorem h_lamb_gt_q_sub_one (q n : ℕ) (hn : 1 < n) (lamb : ℂ) :
    lamb ∈ primitiveRoots n ℂ → ‖(X - C lamb).eval (q : ℂ)‖ > (q : ℝ) - 1 := by
  intro h
  have hprim : IsPrimitiveRoot lamb n := (mem_primitiveRoots (by omega)).mp h
  have h_norm : ‖lamb‖ = 1 := hprim.norm'_eq_one (by omega)
  have h_ne_one : lamb ≠ 1 := hprim.ne_one (by omega)
  simp only [eval_sub, eval_X, eval_C]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, zero_sub, norm_neg, h_norm]
    norm_num
  · have hnorm_sq : lamb.re ^ 2 + lamb.im ^ 2 = 1 := by
      have hsq : Complex.normSq lamb = 1 := by
        rw [Complex.normSq_eq_norm_sq, h_norm, one_pow]
      rw [Complex.normSq_apply, ← sq, ← sq] at hsq
      exact hsq
    have h_re_lt : lamb.re < 1 := by
      by_contra hnot
      have hge : 1 ≤ lamb.re := not_lt.mp hnot
      have hre : lamb.re = 1 := by nlinarith
      have him : lamb.im = 0 := by nlinarith
      exact h_ne_one (Complex.ext hre him)
    have h_diff_sq : ‖(q : ℂ) - lamb‖ ^ 2 = ((q : ℝ) - lamb.re) ^ 2 + lamb.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, natCast_re, sub_im, natCast_im, zero_sub, mul_neg, neg_mul, neg_neg, sq]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hq_sub_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have h_sq_gt : ((q : ℝ) - 1) ^ 2 < ‖(q : ℂ) - lamb‖ ^ 2 := by
      rw [h_diff_sq]
      nlinarith
    nlinarith [norm_nonneg ((q : ℂ) - lamb)]

lemma div_of_qpoly_div (k n q : ℕ) (hq : 1 < q) (hk : 0 < k) (hn : 0 < n)
    (H : q ^ k - 1 ∣ q ^ n - 1) : k ∣ n := by
  revert H
  revert hn
  have : ∀ (n : ℕ), (∀ m < n, 0 < m → q ^ k - 1 ∣ q ^ m - 1 → k ∣ m) →
      0 < n → q ^ k - 1 ∣ q ^ n - 1 → k ∣ n := by
    intro m h hm H
    have hq' := zero_lt_of_lt hq
    by_cases hkeqm : k = m
    · exact Eq.dvd hkeqm

    have hkm : k ≤ m := by
      have : 0 < q ^ m - 1 := by
        have : 1 < q ^ m := by
          calc
            _ < q := hq
            _ = q^1 := (Nat.pow_one q).symm
            _ ≤ q ^ m := (pow_le_pow_iff_right₀ hq).mpr hm
        exact Nat.sub_pos_of_lt this
      have : q ^ k - 1 ≤ q ^ m - 1 := Nat.le_of_dvd this H
      have :  q ^ k ≤ q ^ m  := by
        simpa [Nat.sub_add_cancel <| one_le_pow m q hq'] using (this)
      exact (pow_le_pow_iff_right₀ hq).mp (this)

    have : q ^ m - 1 = q^(m - k)*(q ^ k - 1) + (q^(m - k) - 1) := by
      zify
      simp [one_le_pow m q hq', one_le_pow k q hq', one_le_pow (m - k) q hq']
      rw [mul_sub, mul_one]
      ring_nf
      simp only [add_right_inj]
      exact (pow_sub_mul_pow (q : ℤ) hkm).symm

    have h1 : q ^ k - 1 ∣ q ^ (m - k) - 1 :=
      (Nat.dvd_add_iff_right ((q ^ k - 1).dvd_mul_left _) ).mpr (this ▸ H)

    have hmk : m - k < m := by
      zify
      rw [cast_sub]
      linarith
      exact hkm
    have h0mk : 0 < m - k := Nat.sub_pos_of_lt <| Nat.lt_of_le_of_ne hkm hkeqm
    convert Nat.dvd_add_self_right.mpr (h (m - k) hmk h0mk h1)
    exact Nat.eq_add_of_sub_eq hkm rfl
  exact Nat.strongRecOn n this

/-- The centralizer of an element `x` is isomorphic to the stabilizer of `x`
under the conjugation action. -/
@[nolint defsWithUnderscore]
def ConjAct_stabilizer_centralizer_eq :
    ∀ x : Rˣ,  Set.centralizer {x} ≃ MulAction.stabilizer (ConjAct Rˣ) x := by
  intro x
  exact {
    toFun:= by
      refine fun g ↦ ⟨ (ConjAct.toConjAct (g : Rˣ)), MulAction.mem_stabilizer_iff.mpr ?_⟩
      rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
      exact (eq_mul_inv_of_mul_eq (g.2 x rfl)).symm
    invFun := by
      refine fun g ↦ ⟨ (ConjAct.ofConjAct (g : ConjAct Rˣ)), Set.mem_centralizer_iff.mpr
        fun m hm ↦ ((eq_mul_of_mul_inv_eq ?_).symm)⟩
      rw [← ConjAct.smul_def, hm]
      exact g.2
    left_inv := congrFun rfl
    right_inv := congrFun rfl}

lemma orbit_stabilizer [Fintype R] (A: ConjClasses Rˣ) [Fintype A.carrier] :
  Fintype.card Rˣ = (Fintype.card A.carrier) *
    (Fintype.card (Set.centralizer {ConjClasses.exists_rep A|>.choose})) := by
  classical
  let a := ConjClasses.exists_rep A|>.choose
  have ha : ConjClasses.mk a = A := ConjClasses.exists_rep A|>.choose_spec
  have horbit : MulAction.orbit (ConjAct Rˣ) a = A.carrier := by
    rw [ConjAct.orbit_eq_carrier_conjClasses, ha]
  have e_orbit : (MulAction.orbit (ConjAct Rˣ) a : Set Rˣ) ≃ (A.carrier : Set Rˣ) :=
    Set.equivOfEq horbit
  have e_stab : (MulAction.stabilizer (ConjAct Rˣ) a : Set (ConjAct Rˣ)) ≃
      (Set.centralizer {a} : Set Rˣ) :=
    (ConjAct_stabilizer_centralizer_eq a).symm
  have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct Rˣ) a
  have h2 : Fintype.card Rˣ = Fintype.card (ConjAct Rˣ) :=
    (Fintype.card_congr ConjAct.toConjAct.toEquiv).symm
  rw [h2, ← h1, Fintype.card_congr e_orbit]
  congr 1
  exact Fintype.card_congr e_stab

section wedderburn

/-- Nonzero elements of the centralizer of `a : Rˣ` in `R` correspond bijectively to
    elements of the unit centralizer `Set.centralizer {a}` in `Rˣ`. -/
private lemma card_centralizer_units_add_one (a : Rˣ)
    [Fintype (Subalgebra.centralizer (Subring.center R) {(a : R)})]
    [Fintype (Set.centralizer ({a} : Set Rˣ))] :
    Fintype.card (Set.centralizer ({a} : Set Rˣ)) + 1 =
      Fintype.card (Subalgebra.centralizer (Subring.center R) {(a : R)}) := by
  let C := Subalgebra.centralizer (Subring.center R) {(a : R)}
  let e : Option (Set.centralizer ({a} : Set Rˣ)) ≃ C := {
    toFun := fun
      | none => 0
      | some u => ⟨(u.1 : R), fun b hb => by
          rw [Set.mem_singleton_iff.mp hb]
          exact congrArg Units.val (u.2 a rfl)⟩
    invFun := fun x =>
      if hx : (x : R) = 0 then none
      else some ⟨Units.mk0 (x : R) hx, fun b hb => by
        rw [Set.mem_singleton_iff.mp hb]
        exact Units.ext (x.2 (a : R) rfl)⟩
    left_inv := fun
      | none => by simp
      | some u => by
        simp only [Units.ne_zero, ↓reduceDIte, Option.some.injEq]
        ext
        simp
    right_inv := fun x => by
      by_cases hx : (x : R) = 0
      · simp only [hx, ↓reduceDIte]; exact Subtype.ext hx.symm
      · simp only [hx, ↓reduceDIte]; exact Subtype.ext (by simp)
  }
  rw [← Fintype.card_option]
  exact Fintype.card_congr e

/-- If `a : Rˣ` is not central, its centralizer is a proper subalgebra of `R`. -/
private lemma centralizer_card_lt [Fintype R] {a : Rˣ}
    (ha : a ∉ Subgroup.center Rˣ)
    [Fintype (Subalgebra.centralizer (Subring.center R) {(a : R)})] :
    Fintype.card (Subalgebra.centralizer (Subring.center R) {(a : R)}) < Fintype.card R := by
  rw [Subgroup.mem_center_iff] at ha
  have hne : ∃ g : Rˣ, g * a ≠ a * g := by
    by_contra hall
    exact ha fun g => by_contra fun h => hall ⟨g, h⟩
  obtain ⟨g, hg⟩ := hne
  have hnotmem : (g : R) ∉ Subalgebra.centralizer (Subring.center R) {(a : R)} := by
    intro hmem
    exact hg (Units.ext (hmem (a : R) rfl).symm)
  refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (g : R)
  rw [← hx] at hnotmem
  exact hnotmem x.2

/-- Every noncentral conjugacy class `A` in `Rˣ` has centralizer of dimension `m` over `Z`
    with `0 < m < n`, `m ∣ n`, and `|A| * (q^m - 1) = q^n - 1`. -/
private lemma noncenter_centralizer_dim [Fintype R] {n : ℕ}
    (h_card : Fintype.card R = Fintype.card (Subring.center R) ^ n) (hn : 0 < n)
    {A : ConjClasses Rˣ} (hA : A ∈ ConjClasses.noncenter Rˣ) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m ∣ n ∧
      (Fintype.card A.carrier) * (Fintype.card (Subring.center R) ^ m - 1) =
        Fintype.card (Subring.center R) ^ n - 1 := by
  classical
  set q := Fintype.card (Subring.center R)
  have hq : 1 < q := Fintype.one_lt_card_iff.mpr (exists_pair_ne (Subring.center R))
  let a : Rˣ := (ConjClasses.exists_rep A).choose
  have ha : ConjClasses.mk a = A := (ConjClasses.exists_rep A).choose_spec
  let C := Subalgebra.centralizer (Subring.center R) {(a : R)}
  obtain ⟨m, hm_card⟩ := VectorSpace.card_fintype (Subring.center R) C
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero] at hm_card
    have hgt : 1 < Fintype.card C := Fintype.one_lt_card
    omega
  have ha_not_center : a ∉ Subgroup.center Rˣ := fun hc => by
    have hnc : ConjClasses.mk a ∈ (ConjClasses.noncenter Rˣ)ᶜ :=
      (ConjClasses.mk_bijOn Rˣ).mapsTo hc
    rw [ha] at hnc
    exact hnc hA
  have hm_lt : m < n := by
    have hlt_card : Fintype.card C < Fintype.card R := centralizer_card_lt ha_not_center
    rw [hm_card, h_card] at hlt_card
    exact (Nat.pow_lt_pow_iff_right hq).mp hlt_card
  have h_cent : Fintype.card (Set.centralizer ({a} : Set Rˣ)) = q ^ m - 1 := by
    have h1 : Fintype.card (Set.centralizer ({a} : Set Rˣ)) + 1 = q ^ m := by
      rw [card_centralizer_units_add_one a, hm_card]
    omega
  have h_R : Fintype.card Rˣ = q ^ n - 1 := by
    have h1 : Fintype.card Rˣ + 1 = q ^ n := by
      rw [← Fintype.card_eq_card_units_add_one R, h_card]
    omega
  have horb : (Fintype.card A.carrier) * (q ^ m - 1) = q ^ n - 1 := by
    have h := orbit_stabilizer A
    rw [h_R] at h
    convert h.symm using 2
    exact h_cent.symm
  have hdvd : m ∣ n :=
    div_of_qpoly_div m n q hq hm_pos hn ⟨Fintype.card A.carrier, by rw [mul_comm, horb]⟩
  exact ⟨m, hm_pos, hm_lt, hdvd, horb⟩

/-- The product bound `|Φₙ(q)| > q - 1` for `n > 1` and `q ≥ 2`, deduced directly from
    `h_lamb_gt_q_sub_one` following the book's proof. -/
private lemma natAbs_phi_eval_gt (q n : ℕ) (hq : 2 ≤ q) (hn : 1 < n) :
    ((phi n).eval (q : ℤ)).natAbs > q - 1 := by
  have hn0 : n ≠ 0 := by omega
  have hmap : Polynomial.map (Int.castRingHom ℂ) (phi n) =
      ∏ lamb ∈ primitiveRoots n ℂ, (X - C lamb) := by
    dsimp only [phi]
    rw [map_cyclotomic]
    exact cyclotomic_eq_prod_X_sub_primitiveRoots (isPrimitiveRoot_exp n hn0)
  have heval : (((phi n).eval (q : ℤ) : ℤ) : ℂ) =
      ∏ lamb ∈ primitiveRoots n ℂ, (X - C lamb).eval (q : ℂ) := by
    have hqcast : (Int.castRingHom ℂ) (q : ℤ) = (q : ℂ) := by
      simp only [Int.coe_castRingHom, Int.cast_natCast]
    have h1 := congrArg (Polynomial.eval (q : ℂ)) hmap
    rw [← hqcast, Polynomial.eval_map_apply, hqcast, eval_prod] at h1
    simp only [Int.coe_castRingHom] at h1
    exact h1
  have hnorm : (((phi n).eval (q : ℤ)).natAbs : ℝ) =
      ∏ lamb ∈ primitiveRoots n ℂ, ‖(X - C lamb).eval (q : ℂ)‖ := by
    have h1 := congrArg norm heval
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
      norm_prod] at h1
    exact h1
  have hne : (primitiveRoots n ℂ).Nonempty :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / n),
      (mem_primitiveRoots (by omega)).mpr (isPrimitiveRoot_exp n hn0)⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hprod_gt : ∏ _lamb ∈ primitiveRoots n ℂ, ((q : ℝ) - 1) <
      ∏ lamb ∈ primitiveRoots n ℂ, ‖(X - C lamb).eval (q : ℂ)‖ :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => by linarith)
      (fun lamb hl => h_lamb_gt_q_sub_one q n hn lamb hl) hne
  have hprod_ge : (q : ℝ) - 1 ≤ ∏ _lamb ∈ primitiveRoots n ℂ, ((q : ℝ) - 1) := by
    rw [Finset.prod_const]
    exact le_self_pow₀ hq1 (Finset.card_ne_zero.mpr hne)
  have hreal : ((q - 1 : ℕ) : ℝ) < (((phi n).eval (q : ℤ)).natAbs : ℝ) := by
    rw [hnorm, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  exact_mod_cast hreal

/-- For each noncentral conjugacy class `A`, `Φₙ(q)` divides `|A|`. -/
private lemma phi_eval_dvd_noncenter_card [Fintype R] {n : ℕ}
    (h_card : Fintype.card R = Fintype.card (Subring.center R) ^ n) (hn : 0 < n)
    {A : ConjClasses Rˣ} (hA : A ∈ ConjClasses.noncenter Rˣ) :
    (phi n).eval (Fintype.card (Subring.center R) : ℤ) ∣ (Fintype.card A.carrier : ℤ) := by
  set q := Fintype.card (Subring.center R) with hq_def
  have hq : 1 < q := Fintype.one_lt_card_iff.mpr (exists_pair_ne (Subring.center R))
  obtain ⟨m, hm_pos, hm_lt, hm_dvd, horb⟩ := noncenter_centralizer_dim h_card hn hA
  rw [← hq_def] at horb
  have hdvd_poly := eval_dvd (x := (q : ℤ)) (phi_div_2 n m hm_dvd hm_lt)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hdvd_poly
  have hcast_orb : ((q : ℤ) ^ m - 1) * (Fintype.card A.carrier : ℤ) = (q : ℤ) ^ n - 1 := by
    have hq_pow : ∀ k, 1 ≤ q ^ k := fun k => one_le_pow k q (by omega)
    have h := congrArg (Nat.cast (R := ℤ)) horb
    simp only [Nat.cast_mul, Nat.cast_sub (hq_pow m), Nat.cast_sub (hq_pow n),
      Nat.cast_pow, Nat.cast_one] at h
    linarith
  rw [← hcast_orb] at hdvd_poly
  have hqm_ne : (q : ℤ) ^ m - 1 ≠ 0 := by
    have h1 : 1 < q ^ m := one_lt_pow₀ hq (by omega)
    have h2 : (1 : ℤ) < (q : ℤ) ^ m := by exact_mod_cast h1
    omega
  exact (mul_dvd_mul_iff_left hqm_ne).mp hdvd_poly

/-- The class equation for `Rˣ` cast to `ℤ`. -/
private lemma class_eq_int [Fintype R] [Fintype (ConjClasses.noncenter Rˣ)]
    [∀ A : ConjClasses Rˣ, Fintype A.carrier] {n : ℕ}
    (h_card : Fintype.card R = Fintype.card (Subring.center R) ^ n) :
    let q := Fintype.card (Subring.center R)
    ((q : ℤ) - 1) + ∑ A ∈ (ConjClasses.noncenter Rˣ).toFinset,
      (Fintype.card A.carrier : ℤ) = (q : ℤ) ^ n - 1 := by
  classical
  intro q
  have hq : 1 ≤ q :=
    Nat.le_of_lt (Fintype.one_lt_card_iff.mpr (exists_pair_ne (Subring.center R)))
  have h_R : Fintype.card Rˣ = q ^ n - 1 := by
    have h1 : Fintype.card Rˣ + 1 = q ^ n := by
      rw [← Fintype.card_eq_card_units_add_one R, h_card]
    omega
  have h_Z : Fintype.card (Subgroup.center Rˣ) = q - 1 := by
    have h1 : Fintype.card (Subring.center R)ˣ + 1 = q :=
      (Fintype.card_eq_card_units_add_one (Subring.center R)).symm
    have heq : Fintype.card (Subgroup.center Rˣ) = Fintype.card (Subring.center R)ˣ :=
      Fintype.card_congr (Subgroup.centerUnitsEquivUnitsCenter R).toEquiv
    omega
  have hclass := Group.card_center_add_sum_card_noncenter_eq_card Rˣ
  rw [h_Z, h_R] at hclass
  have h1 := congrArg (Nat.cast (R := ℤ)) hclass
  simp only [Nat.cast_add, Nat.cast_sub hq, Nat.cast_sub (one_le_pow n q hq),
    Nat.cast_pow, Nat.cast_one, Nat.cast_sum, Set.toFinset_card] at h1
  exact h1

/-- **Wedderburn's Little Theorem**: every finite division ring is a field. -/
theorem wedderburn (h : Fintype R) : IsField R := by
  classical
  let Z := Subring.center R
  obtain ⟨n, h_card⟩ := VectorSpace.card_fintype Z R
  set q := Fintype.card Z
  have hq : 2 ≤ q := Fintype.one_lt_card_iff.mpr (exists_pair_ne Z)
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0, pow_zero] at h_card
    obtain ⟨x, y, hxy⟩ := exists_pair_ne R
    exact hxy (Fintype.card_le_one_iff.mp (Nat.le_of_eq h_card) x y)
  by_cases hn1 : n = 1
  · rw [hn1, pow_one] at h_card
    have hsurj : Function.Surjective (Subtype.val : Z → R) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, h_card.symm⟩ |>.2
    refine ⟨exists_pair_ne R, fun a b => ?_, fun {a} ha => ⟨a⁻¹, mul_inv_cancel₀ ha⟩⟩
    obtain ⟨za, rfl⟩ := hsurj a
    exact (Subring.mem_center_iff.mp za.2 b).symm
  · have hn_gt : 1 < n := by omega
    have hclass_int := class_eq_int h_card
    have hdvd_qn : (phi n).eval (q : ℤ) ∣ (q : ℤ) ^ n - 1 := by
      have h1 := eval_dvd (x := (q : ℤ)) (phi_dvd n)
      rw [eval_sub, eval_pow, eval_X, eval_one] at h1
      exact h1
    have hdvd_sum : (phi n).eval (q : ℤ) ∣
        ∑ A ∈ (ConjClasses.noncenter Rˣ).toFinset, (Fintype.card A.carrier : ℤ) :=
      Finset.dvd_sum fun A hA =>
        phi_eval_dvd_noncenter_card h_card hn_pos (Set.mem_toFinset.mp hA)
    have hdvd_q1 : (phi n).eval (q : ℤ) ∣ (q : ℤ) - 1 := by
      rw [← hclass_int] at hdvd_qn
      exact (Int.dvd_add_left hdvd_sum).mp hdvd_qn
    have hle := le_abs_of_dvd (by omega : (0 : ℤ) ≠ (q : ℤ) - 1) hdvd_q1
    have hgt := natAbs_phi_eval_gt q n hq hn_gt
    have habs : |(phi n).eval (q : ℤ)| = (((phi n).eval (q : ℤ)).natAbs : ℤ) :=
      Int.abs_eq_natAbs _
    have hq_abs : |(q : ℤ) - 1| = (q : ℤ) - 1 := abs_of_nonneg (by omega)
    rw [habs, hq_abs] at hle
    omega

end wedderburn

/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Distributions.Uniform

@[expose] public section

open SimpleGraph Finset
/-!
# Probability makes counting (sometimes) easy

## Structure
  - Theorem 1
    - proof
  - Ramsey Numbers
  - Theorem 2
    - proof
  - Triangle-free graphs with high chromatic number (TODO)
  - Theorem 3
    - proof
  - Theorem 4 (TODO : Define crossing number)
-/


section
namespace chapter45

variable {α : Type _} [DecidableEq α] {X : Finset α}
variable {d : ℕ} {h_d : d ≥ 2}

/-- `𝓕` is a collection of `d`-sets of `X`-/
@[nolint defsWithUnderscore]
def two_colorable (𝓕 : Finset (Finset X)) :=
  ∃ c : X → Fin 2, ∀ A : Finset X,
  A ∈ 𝓕 → ∃ x y : A, (c (x : X) = (0 : Fin 2)) ∧ (c y = (1 : Fin 2))



theorem remark_1 {d : ℕ} : ∃ α : Type, ∃ X : Finset α, ∃ 𝓕 : Finset (Finset X),
  (∀ A ∈ 𝓕, A.card = d) ∧  ¬ two_colorable 𝓕 := by
  use Fin (2 * d + 1)
  use univ
  use (Finset.powerset univ).filter (Finset.card · = d)
  simp only [univ_eq_attach, mem_filter, mem_powerset, and_imp, imp_self, implies_true, true_and]
  unfold two_colorable
  push Not
  intro coloring
  by_cases h : d ≤ (Finset.univ.filter (coloring · = 1)).card
  · refine (Finset.exists_subset_card_eq h).imp ?_
    simp +contextual [Finset.subset_iff]
  · simp_all only [Fin.isValue, univ_eq_attach, not_le, mem_filter, mem_powerset, ne_eq,
    Subtype.forall, mem_univ, forall_true_left]
    have : d ≤ (Finset.univ.filter (coloring · = 0)).card := by
      rw [← not_lt]
      intro h_2
      have : ∀ a, coloring a = 1 ↔ coloring a ≠ 0 := by omega
      simp only [this, filter_not, card_sdiff, card_attach, card_univ, Fintype.card_fin] at h
      simp only [attach_eq_univ, Finset.inter_univ] at h
      omega
    refine (Finset.exists_subset_card_eq this).imp ?_
    simp +contextual [Finset.subset_iff]

omit [DecidableEq α] in
theorem remark_2 {𝓕 𝓢 : Finset (Finset X)}
  (h₁ : two_colorable 𝓕)  (h₂ : 𝓢 ⊆ 𝓕) : two_colorable 𝓢 := by
  apply h₁.imp ?_
  intro coloring h₃ A Amem
  exact h₃ A (h₂ Amem)


open ENNReal NNReal

protected lemma ENNReal.mul_inv_eq_iff_eq_mul {a b c: ENNReal}
  (h0 : b ≠ 0) (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) :
  a * b⁻¹ = c ↔ a = c * b := by
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    lift c to ℝ≥0 using hc
    norm_cast at h0; norm_cast
    apply mul_inv_eq_iff_eq_mul₀ h0

open MeasureTheory

theorem MeasureTheory.measure_biUnion_lt_sum_of_inter {β : Type _}
  [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
  {P : Measure β} [IsFiniteMeasure P] (s : Finset α) (t : α → Finset β)
  (h : ∃ i j : s, i ≠ j ∧  P (t i ∩ t j) ≠ 0)
  : P (s.biUnion t) < ∑ x ∈ s, P (t x) := by
    obtain ⟨i,j,inej,h⟩ := h
    set t' : α → Finset β := (fun x => if x = i then t i \ t j else t x) with tdef
    have eq : s.biUnion t = s.biUnion t' := by
      grind only [= mem_biUnion, = mem_sdiff, cases eager Subtype, cases Or]
    simp only [eq,coe_biUnion, mem_coe, gt_iff_lt]
    apply lt_of_le_of_lt (@MeasureTheory.measure_biUnion_finset_le _ _ _ _ _ P s (fun x => t' x))
    rw [← sum_erase_add s _ i.prop, ← sum_erase_add s _ i.prop]
    apply ENNReal.add_lt_add_of_le_of_lt
    · simp only [ne_eq, sum_eq_top, mem_erase, measure_ne_top, and_false, exists_false,
      not_false_eq_true]
    · apply sum_le_sum
      intro _i idef
      apply MeasureTheory.measure_mono
      grind only [= Set.subset_def, = mem_erase, cases eager Subtype]
    · dsimp [t']
      simp only [↓reduceIte, coe_sdiff]
      rw [← @MeasureTheory.measure_sdiff_add_inter _ _ P (t j) (t i)
        (Set.Finite.measurableSet <| finite_toSet (t j))]
      apply ENNReal.lt_add_right (by apply measure_ne_top) h



theorem theorem_1 {h_d : d ≥ 2} (𝓕 : Finset (Finset X))
  (H_𝓕 : ∀ (A : Finset X), A ∈ 𝓕 → A.card = d)
  : 𝓕.card ≤ 2 ^ (d-1) → two_colorable 𝓕 := by
  intro bnd
  by_cases base :  2 ≤ 𝓕.card
  · have I : Fintype ({ x // x ∈ X } → Fin 2) := (by apply Fintype.ofFinite)
    set P : Measure (X → Fin 2) := (PMF.uniformOfFintype (X → Fin 2)).toMeasure with Pdef
    set E : (Finset X) → Finset (X → Fin 2) :=
      (fun A => {c | ∀ x ∈ A, ∀ y ∈ A, c x = c y}) with Edef
    have probaEA (A : Finset X) (hA : A ∈ 𝓕) : P (E A) = (1 / 2)^(@Nat.cast ℤ _ (d-1)) := by
      have forComp : d ≤ #X := by
        rw [← H_𝓕 A hA] ; convert (card_le_univ A) ; simp only [Fintype.card_coe]
      rw [Pdef, PMF.toMeasure_uniformOfFintype_apply]
      · nth_rw 2 [← Nat.card_eq_fintype_card]
        rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,Fintype.card_coe]
        simp only [coe_sort_coe, Fintype.card_coe]
        have sizeEA : #(E A) = 2 ^ (#X - #A + 1) := by
          have : A.Nonempty := by
            rw [← card_pos, (H_𝓕 A hA)] ; omega
          let S0 : Finset (↥X → Fin 2) := {c ∈ Finset.univ | ∀ x ∈ A, c x = 0}
          let S1 : Finset (↥X → Fin 2) := {c ∈ Finset.univ | ∀ x ∈ A, c x = 1}
          have hdisj : Disjoint S0 S1 := by
            refine Finset.disjoint_left.mpr ?_
            intro c hc₀ hc₁
            obtain ⟨a, ah⟩ := this
            have h0 := (Finset.mem_filter.mp hc₀).2 a ah
            have h1 := (Finset.mem_filter.mp hc₁).2 a ah
            rw [h0] at h1
            revert h1; decide
          have charaEA : E A = S0.disjUnion S1 hdisj := by
            ext c
            simp only [E, S0, S1, mem_filter, mem_univ, true_and, mem_disjUnion]
            constructor
            · intro h
              obtain ⟨a, ha⟩ := this
              by_cases hc0 : c a = 0
              · left; intro x hx
                have := h x hx a ha
                rw [this, hc0]
              · right; intro x hx
                have hca1 : c a = 1 := by
                  have : c a = 0 ∨ c a = 1 := by
                    generalize hc : c a = val
                    fin_cases val <;> simp
                  rcases this with h0 | h1
                  · contradiction
                  · exact h1
                have := h x hx a ha
                rw [this, hca1]
            · rintro (h | h) x hx y hy
              · rw [h x hx, h y hy]
              · rw [h x hx, h y hy]
          have cardComp {i} : #{c : { x // x ∈ X } → Fin 2 | ∀ x ∈ A, c x = i} = 2 ^ (#X - #A) := by
            rw [show #X = Fintype.card X from by simp only [Fintype.card_coe]]
            rw [← card_compl]
            have main : #{c : { x // x ∈ X } → Fin 2 | ∀ x ∈ A, c x = i}
              = Nat.card ({x // x ∈ Aᶜ} → Fin 2) := by
                rw [Nat.card_eq_fintype_card,← card_univ,eq_comm]
                apply card_bij (fun k _ => (fun x => if hx : x ∈ Aᶜ then k ⟨x,hx⟩ else i ))
                · intro k _
                  simp only [Subtype.forall, mem_compl, dite_not, mem_filter, mem_univ,
                    dite_eq_left_iff, true_and]
                  grind
                · intro k _ q _ H
                  rw [funext_iff] at H
                  simp only [mem_compl, dite_not, Subtype.forall] at H
                  funext x
                  specialize H x.val (by simp only [coe_mem])
                  rw [dite_eq_right
                      (by simp only [Subtype.coe_eta]; exact mem_compl.mp x.property),
                    dite_eq_right
                      (by simp only [Subtype.coe_eta]; exact mem_compl.mp x.property)] at H
                  convert H
                · intro k kdef
                  use (fun x => k x.val)
                  simp only [mem_compl, dite_eq_ite, ite_not, mem_univ, exists_const]
                  funext x
                  grind only [= mem_filter, mem_univ, cases eager Subtype, cases Or]
            rwa [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe] at main
          have hcardS0 : #S0 = #{c : { x // x ∈ X } → Fin 2 | ∀ x ∈ A, c x = 0} := rfl
          have hcardS1 : #S1 = #{c : { x // x ∈ X } → Fin 2 | ∀ x ∈ A, c x = 1} := rfl
          rw [pow_add, pow_one, mul_two, charaEA, card_disjUnion, hcardS0, hcardS1,
            cardComp, cardComp]
        simp only [Nat.cast_pow, Nat.cast_ofNat, one_div]
        rw [sizeEA]
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        rw [div_eq_mul_inv, ENNReal.mul_inv_eq_iff_eq_mul (by simp) (by simp) (by simp)
              (by rw [← show (2 : ENNReal)⁻¹ ^ (d-1) =
                2⁻¹ ^ (@Nat.cast ℤ _ (d-1)) from by simp] ; simp)]
        rw [@Nat.cast_sub _ _ 1 d (by omega), Nat.cast_one, ENNReal.inv_zpow' 2 (d-1)]
        rw [show (2 : ENNReal) ^ #X = 2 ^ (#X : ℤ) from by rw [zpow_natCast]]
        rw [show (2 : ENNReal) ^ (#X - #A + 1) =
            2 ^ (@Nat.cast ℤ _ (#X - #A + 1)) from by rw [zpow_natCast]]
        rw [← ENNReal.zpow_add (by simp) (by simp)]
        rw [neg_sub, H_𝓕 A hA]
        congr 1
        simp only [Nat.cast_add, Nat.cast_one, @Nat.cast_sub _ _ d #X forComp]
        ring
      · exact Set.Finite.measurableSet <| finite_toSet (E A)
    have unionBound : P (𝓕.biUnion E) < ∑ A ∈ 𝓕, P (E A) := by
      apply MeasureTheory.measure_biUnion_lt_sum_of_inter
      obtain ⟨Ah,Ahdef,Ahprop⟩ := exists_subset_card_eq base
      obtain ⟨x,y,xney,Aha⟩ := card_eq_two.mp Ahprop
      rw [Aha] at Ahdef
      use ⟨x, Ahdef (by simp only [mem_insert, mem_singleton, true_or])⟩
      use ⟨y, Ahdef (by simp only [mem_insert, mem_singleton, or_true])⟩
      simp only [ne_eq, Subtype.mk.injEq]
      refine' ⟨xney,_⟩
      simp only [Pdef, PMF.toMeasure_apply_fintype, sum_eq_zero_iff, mem_univ,
        Set.indicator_apply_eq_zero, Set.mem_inter_iff, mem_coe, PMF.uniformOfFintype_apply,
        ENNReal.inv_eq_zero, natCast_ne_top, imp_false, not_and, forall_const, not_forall,
        Decidable.not_not]
      use (fun _ => 0)
      grind only [= subset_iff, = mem_filter, mem_univ, cases eager Subtype, cases Or]
    rw [sum_congr rfl probaEA,sum_const] at unionBound
    replace unionBound := lt_of_lt_of_le unionBound
      (smul_le_smul_of_nonneg_right bnd (by simp only [one_div, zpow_natCast, zero_le]))
    simp only [one_div, zpow_natCast, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat] at unionBound
    rw [← ENNReal.inv_pow, ENNReal.mul_inv_cancel (Ne.symm (NeZero.ne' (2 ^ (d - 1))))
      (Ne.symm (not_eq_of_beq_eq_false rfl))] at unionBound
    rw [← @prob_add_prob_compl _ _ P (𝓕.biUnion E) _ (by exact Finset.measurableSet (𝓕.biUnion E)),
      add_comm, ← coe_compl] at unionBound
    replace unionBound := ENNReal.sub_lt_of_lt_add (le_refl _) unionBound
    rw [tsub_self,Pdef,PMF.toMeasure_apply_finset,
      sum_congr rfl (fun x _ => PMF.uniformOfFintype_apply x), sum_const] at unionBound
    simp only [nsmul_eq_mul, CanonicallyOrderedAdd.mul_pos, Nat.cast_pos, card_pos, ENNReal.inv_pos,
      ne_eq, natCast_ne_top, not_false_eq_true, and_true] at unionBound
    obtain ⟨c,cdef⟩ := unionBound
    use c
    intro A Adef
    simp only [mem_compl, mem_biUnion, not_exists, not_and] at cdef
    specialize cdef A Adef
    simp only [Edef, mem_filter, mem_univ, true_and, not_forall] at cdef
    obtain ⟨a,adef,b,bdef,neq⟩ := cdef
    set Q := (c a) with Qdef
    -- fin_cases Q --fails ...
    rcases (show Q = 0 ∨ Q = 1 from by grind) with K | K
    · use ⟨a,adef⟩
      use ⟨b,bdef⟩
      grind only [cases eager Subtype]
    · use ⟨b,bdef⟩
      use ⟨a,adef⟩
      grind only [cases eager Subtype]
  · simp only [not_le] at base
    interval_cases q : 𝓕.card
    · use (fun _ => 0)
      intro A ohno
      exact False.elim ((card_ne_zero_of_mem ohno) q)
    · obtain ⟨A,Adef⟩ := card_eq_one.mp q
      rw [Adef]
      specialize H_𝓕 A (by rw [Adef] ; exact mem_singleton_self _)
      rw [← H_𝓕] at h_d
      obtain ⟨Ah,Ahdef,Ahprop⟩ := exists_subset_card_eq h_d
      obtain ⟨x,y,xney,Aha⟩ := card_eq_two.mp Ahprop
      rw [Aha] at Ahdef
      use (fun z => if z = x then 0 else 1)
      intro B Bdef
      rw [mem_singleton] at Bdef
      rw [← Bdef] at Ahdef
      use ⟨x, Ahdef (by simp only [mem_insert, mem_singleton, true_or])⟩
      use ⟨y, Ahdef (by simp only [mem_insert, mem_singleton, or_true])⟩
      simp only [↓reduceIte, Fin.isValue, ite_eq_right_iff, zero_ne_one, imp_false, true_and]
      exact ne_comm.mp xney


/-! Ramsey Numbers and Theorem 2-/

/--
A complete graph `G` on `N` vertices has the Ramsey property `R(m, n)`, if for each two-coloring of
the edges of `G`, either there is a complete subgraph on `m` vertices  of the first color, or there
is a complete subgraph on `n` vertices in the second color. -/
@[nolint defsWithUnderscore]
def ramsey_property (m n : ℕ) (N : ℕ) :=
  ∀ c : (completeGraph (Fin N)).edgeSet → Fin 2,
  ( ∃ g : completeGraph (Fin m) →g completeGraph (Fin N), ∀ e : (completeGraph (Fin m)).edgeSet,
      c (g.mapEdgeSet e) = 0 ) ∨
  ( ∃ h : completeGraph (Fin n) →g completeGraph (Fin N), ∀ e : (completeGraph (Fin n)).edgeSet,
    c (h.mapEdgeSet e) = 1 )

private def completeGraphHomOfInj {V W : Type*} (f : V → W) (hf : Function.Injective f) :
    completeGraph V →g completeGraph W where
  toFun := f
  map_rel' h := hf.ne h

private lemma ramsey_property_symm_aux {m n N : ℕ} (h : ramsey_property m n N) :
    ramsey_property n m N := by
  intro c
  let c' : (completeGraph (Fin N)).edgeSet → Fin 2 := fun e => if c e = 0 then 1 else 0
  rcases h c' with ⟨g, hg⟩ | ⟨k, hk⟩
  · right
    refine ⟨g, fun e => ?_⟩
    have hge := hg e
    dsimp [c'] at hge
    by_cases hc : c (g.mapEdgeSet e) = 0
    · simp [hc] at hge
    · omega
  · left
    refine ⟨k, fun e => ?_⟩
    have hke := hk e
    dsimp [c'] at hke
    by_cases hc : c (k.mapEdgeSet e) = 0
    · exact hc
    · simp [hc] at hke

private lemma ramsey_property_symm {m n N : ℕ} :
    ramsey_property m n N ↔ ramsey_property n m N :=
  ⟨ramsey_property_symm_aux, ramsey_property_symm_aux⟩

private lemma ramsey_property_two (m : ℕ) : ramsey_property m 2 m := by
  intro c
  by_cases h0 : ∀ e, c e = 0
  · refine Or.inl ⟨SimpleGraph.Hom.id, fun e => ?_⟩
    have hid : SimpleGraph.Hom.id.mapEdgeSet e = e := by
      apply Subtype.ext
      simp [SimpleGraph.Hom.mapEdgeSet]
    rw [hid]
    exact h0 e
  · push Not at h0
    obtain ⟨⟨s, hs⟩, hne⟩ := h0
    have hc1 : c ⟨s, hs⟩ = 1 := by omega
    induction s using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using hs
      let f : Fin 2 → Fin m := fun i => if i = 0 then u else v
      have hf : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm]
      right
      refine ⟨completeGraphHomOfInj f hf, fun e => ?_⟩
      rcases e with ⟨s', hs'⟩
      induction s' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa using hs'
        have hmap : (completeGraphHomOfInj f hf).mapEdgeSet ⟨s(a, b), hs'⟩ = ⟨s(u, v), hs⟩ := by
          apply Subtype.ext
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · simp [completeGraphHomOfInj, f]
          · simp [completeGraphHomOfInj, f, Sym2.eq_swap]
          · exact absurd rfl hab
        rw [hmap, hc1]

private lemma not_ramsey_property_two_of_lt {m N : ℕ} (hNm : N < m) :
    ¬ ramsey_property m 2 N := by
  intro h
  rcases h (fun _ => 0) with ⟨g, _⟩ | ⟨k, hk⟩
  · have hle : Fintype.card (Fin m) ≤ Fintype.card (Fin N) :=
      Fintype.card_le_of_injective g g.injective_of_top_hom
    simp only [Fintype.card_fin] at hle
    omega
  · have := hk ⟨s(0, 1), by simp⟩
    exact absurd this (by decide)

private lemma extend_monochromatic_clique {N r : ℕ}
    (c : (completeGraph (Fin N)).edgeSet → Fin 2)
    (v₀ : Fin N) (S : Finset (Fin N)) (col : Fin 2)
    (hv₀ : v₀ ∉ S)
    (hv₀_col : ∀ w ∈ S, ∀ hw : v₀ ≠ w, c ⟨s(v₀, w), hw⟩ = col)
    (g : completeGraph (Fin r) →g completeGraph (Fin N))
    (hgS : ∀ i, g i ∈ S)
    (hg_col : ∀ e, c (g.mapEdgeSet e) = col) :
    ∃ g' : completeGraph (Fin (r + 1)) →g completeGraph (Fin N),
      ∀ e, c (g'.mapEdgeSet e) = col := by
  let f : Fin (r + 1) → Fin N := Fin.cases v₀ (fun i => g i)
  have hf : Function.Injective f := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' =>
        simp only [f, Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd (hab ▸ hgS b') hv₀
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        simp only [f, Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd (hab.symm ▸ hgS a') hv₀
      | succ b' =>
        simp only [f, Fin.cases_succ] at hab
        exact congrArg Fin.succ (g.injective_of_top_hom hab)
  refine ⟨completeGraphHomOfInj f hf, fun e => ?_⟩
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using hs
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ b' =>
        have hne : v₀ ≠ g b' := fun h => hv₀ (h ▸ hgS b')
        have hmap : (completeGraphHomOfInj f hf).mapEdgeSet ⟨s(0, b'.succ), hs⟩ =
            ⟨s(v₀, g b'), hne⟩ := by
          apply Subtype.ext
          simp [completeGraphHomOfInj, f]
        rw [hmap]
        exact hv₀_col (g b') (hgS b') hne
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        have hne : v₀ ≠ g a' := fun h => hv₀ (h ▸ hgS a')
        have hmap : (completeGraphHomOfInj f hf).mapEdgeSet ⟨s(a'.succ, 0), hs⟩ =
            ⟨s(v₀, g a'), hne⟩ := by
          apply Subtype.ext
          simp [completeGraphHomOfInj, f, Sym2.eq_swap]
        rw [hmap]
        exact hv₀_col (g a') (hgS a') hne
      | succ b' =>
        have hab' : a' ≠ b' := fun h => hab (congrArg Fin.succ h)
        have hmap : (completeGraphHomOfInj f hf).mapEdgeSet ⟨s(a'.succ, b'.succ), hs⟩ =
            g.mapEdgeSet ⟨s(a', b'), by simpa using hab'⟩ := by
          apply Subtype.ext
          simp [completeGraphHomOfInj, f]
        rw [hmap]
        exact hg_col ⟨s(a', b'), by simpa using hab'⟩

private lemma mapEdgeSet_comp {U V W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {G₃ : SimpleGraph W} (f : G₂ →g G₃) (g : G₁ →g G₂) (e : G₁.edgeSet) :
    (f.comp g).mapEdgeSet e = f.mapEdgeSet (g.mapEdgeSet e) := by
  apply Subtype.ext
  simp [SimpleGraph.Hom.mapEdgeSet, Sym2.map_map]

private lemma ramsey_property_add {m n N₁ N₂ : ℕ} (hm : m ≥ 3) (hn : n ≥ 3)
    (h₁ : ramsey_property (m - 1) n N₁) (h₂ : ramsey_property m (n - 1) N₂) :
    ramsey_property m n (N₁ + N₂) := by
  have hN₁_pos : 0 < N₁ := by
    by_contra h0
    have hN₁ : N₁ = 0 := by omega
    subst hN₁
    rcases h₁ (fun _ => 0) with ⟨g, _⟩ | ⟨k, _⟩
    · have hle := Fintype.card_le_of_injective g g.injective_of_top_hom
      simp only [Fintype.card_fin] at hle
      omega
    · have hle := Fintype.card_le_of_injective k k.injective_of_top_hom
      simp only [Fintype.card_fin] at hle
      omega
  intro c
  let v₀ : Fin (N₁ + N₂) := ⟨0, by omega⟩
  let rest : Finset (Fin (N₁ + N₂)) := Finset.univ.erase v₀
  let c0 : Fin (N₁ + N₂) → Fin 2 := fun w => if hw : v₀ ≠ w then c ⟨s(v₀, w), hw⟩ else 0
  let A : Finset (Fin (N₁ + N₂)) := rest.filter (fun w => c0 w = 0)
  let B : Finset (Fin (N₁ + N₂)) := rest.filter (fun w => c0 w = 1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro w _ h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : A ∪ B = rest := by
    ext w
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      have h2 : c0 w = 0 ∨ c0 w = 1 := by omega
      rcases h2 with h0 | h1
      · exact Or.inl ⟨hw, h0⟩
      · exact Or.inr ⟨hw, h1⟩
  have hcard_sum : A.card + B.card = N₁ + N₂ - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hbranch : N₁ ≤ A.card ∨ N₂ ≤ B.card := by omega
  rcases hbranch with hA | hB
  · let eA := A.equivFin
    let ι : Fin N₁ → Fin (N₁ + N₂) := fun i => (eA.symm (Fin.castLE hA i)).1
    have hι : Function.Injective ι :=
      Subtype.val_injective.comp (eA.symm.injective.comp (Fin.castLE_injective hA))
    let ιHom := completeGraphHomOfInj ι hι
    rcases h₁ (fun e => c (ιHom.mapEdgeSet e)) with ⟨g, hg⟩ | ⟨k, hk⟩
    · left
      have hv₀A : v₀ ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hv₀_col : ∀ w ∈ A, ∀ hw : v₀ ≠ w, c ⟨s(v₀, w), hw⟩ = 0 := by
        intro w hw hne
        simpa [c0, hne] using (Finset.mem_filter.mp hw).2
      obtain ⟨g', hg'⟩ := extend_monochromatic_clique c v₀ A 0 hv₀A hv₀_col (ιHom.comp g)
        (fun i => (eA.symm (Fin.castLE hA (g i))).2)
        (fun e => by rw [mapEdgeSet_comp]; exact hg e)
      let castM : completeGraph (Fin m) →g completeGraph (Fin (m - 1 + 1)) :=
        completeGraphHomOfInj (Fin.cast (by omega)) (Fin.cast_injective _)
      exact ⟨g'.comp castM, fun e => by rw [mapEdgeSet_comp]; exact hg' _⟩
    · exact Or.inr ⟨ιHom.comp k, fun e => by rw [mapEdgeSet_comp]; exact hk e⟩
  · let eB := B.equivFin
    let ι : Fin N₂ → Fin (N₁ + N₂) := fun i => (eB.symm (Fin.castLE hB i)).1
    have hι : Function.Injective ι :=
      Subtype.val_injective.comp (eB.symm.injective.comp (Fin.castLE_injective hB))
    let ιHom := completeGraphHomOfInj ι hι
    rcases h₂ (fun e => c (ιHom.mapEdgeSet e)) with ⟨g, hg⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨ιHom.comp g, fun e => by rw [mapEdgeSet_comp]; exact hg e⟩
    · right
      have hv₀B : v₀ ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hv₀_col : ∀ w ∈ B, ∀ hw : v₀ ≠ w, c ⟨s(v₀, w), hw⟩ = 1 := by
        intro w hw hne
        simpa [c0, hne] using (Finset.mem_filter.mp hw).2
      obtain ⟨k', hk'⟩ := extend_monochromatic_clique c v₀ B 1 hv₀B hv₀_col (ιHom.comp k)
        (fun i => (eB.symm (Fin.castLE hB (k i))).2)
        (fun e => by rw [mapEdgeSet_comp]; exact hk e)
      let castN : completeGraph (Fin n) →g completeGraph (Fin (n - 1 + 1)) :=
        completeGraphHomOfInj (Fin.cast (by omega)) (Fin.cast_injective _)
      exact ⟨k'.comp castN, fun e => by rw [mapEdgeSet_comp]; exact hk' _⟩

lemma ramsey_exists (m n : ℕ) (h_m : m ≥ 2) (h_n : n ≥ 2) : ∃ N, ramsey_property m n N := by
  suffices h : ∀ s m n, m + n = s → m ≥ 2 → n ≥ 2 → ∃ N, ramsey_property m n N from
    h (m + n) m n rfl h_m h_n
  intro s
  induction s with
  | zero => intro m n h _ _; omega
  | succ s ih =>
    intro m n hsum hm hn
    by_cases hm2 : m = 2
    · subst hm2
      exact ⟨n, ramsey_property_symm.mpr (ramsey_property_two n)⟩
    · by_cases hn2 : n = 2
      · subst hn2
        exact ⟨m, ramsey_property_two m⟩
      · obtain ⟨N₁, hN₁⟩ := ih (m - 1) n (by omega) (by omega) hn
        obtain ⟨N₂, hN₂⟩ := ih m (n - 1) (by omega) hm (by omega)
        exact ⟨N₁ + N₂, ramsey_property_add (by omega) (by omega) hN₁ hN₂⟩

/-- The Ramsey number `R(m, n)` is the least `N` with the Ramsey property for `(m, n)`. -/
noncomputable def ramsey (m n : ℕ) : ℕ :=
  sInf {N : ℕ | ramsey_property m n N}

namespace ramsey

lemma spec {m n : ℕ} (h_m : m ≥ 2) (h_n : n ≥ 2) : ramsey_property m n (ramsey m n) :=
  Nat.sInf_mem (ramsey_exists m n h_m h_n)

lemma symm (m n : ℕ) : ramsey m n = ramsey n m := by
  unfold ramsey
  congr 1
  ext N
  exact ramsey_property_symm

lemma two (m : ℕ) : ramsey m 2 = m := by
  apply le_antisymm
  · exact Nat.sInf_le (ramsey_property_two m)
  · by_contra hlt
    push Not at hlt
    have hmem : ramsey_property m 2 (ramsey m 2) :=
      Nat.sInf_mem (s := {N : ℕ | ramsey_property m 2 N}) ⟨m, ramsey_property_two m⟩
    exact not_ramsey_property_two_of_lt hlt hmem

lemma bound (m n : ℕ) (h_m : m ≥ 3) (h_n : n ≥ 3) :
    ramsey m n ≤ ramsey (m - 1) n + ramsey m (n - 1) :=
  Nat.sInf_le (ramsey_property_add h_m h_n
    (spec (by omega) (by omega)) (spec (by omega) (by omega)))

lemma choose_bound (m n : ℕ) (h_m : m ≥ 2) (h_n : n ≥ 2) :
    ramsey m n ≤ (m + n - 2).choose (m - 1) := by
  suffices h : ∀ s m n, m + n = s → m ≥ 2 → n ≥ 2 → ramsey m n ≤ (m + n - 2).choose (m - 1) from
    h (m + n) m n rfl h_m h_n
  intro s
  induction s with
  | zero => intro m n h _ _; omega
  | succ s ih =>
    intro m n hsum hm hn
    by_cases hm2 : m = 2
    · subst hm2
      rw [symm, two]
      simp
    · by_cases hn2 : n = 2
      · subst hn2
        rw [two]
        have hsub : m + 2 - 2 = m := by omega
        rw [hsub]
        have hch : m.choose (m - 1) = m := by
          cases m with
          | zero => omega
          | succ k => simp
        omega
      · have h1 := ih (m - 1) n (by omega) (by omega) hn
        have h2 := ih m (n - 1) (by omega) hm (by omega)
        have hb := bound m n (by omega) (by omega)
        have hpas : (m - 1 + n - 2).choose (m - 1 - 1) + (m + (n - 1) - 2).choose (m - 1) =
            (m + n - 2).choose (m - 1) := by
          have ha : m - 1 + n - 2 = m + n - 3 := by omega
          have hb' : m + (n - 1) - 2 = m + n - 3 := by omega
          have hc : m + n - 2 = (m + n - 3) + 1 := by omega
          have hd : m - 1 = (m - 1 - 1) + 1 := by omega
          rw [ha, hb', hc]
          conv_lhs => rhs; rw [hd]
          conv_rhs => rw [hd]
          exact (Nat.choose_succ_succ (m + n - 3) (m - 1 - 1)).symm
        omega

end ramsey

private lemma two_pow_add_two_le_factorial_sq {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k + 2) ≤ (Nat.factorial k) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc 2 ^ (n + 1 + 2)
        = 2 * 2 ^ (n + 2) := by ring
      _ ≤ (n + 1) ^ 2 * (Nat.factorial n) ^ 2 := by
          apply Nat.mul_le_mul _ ih
          nlinarith
      _ = (Nat.factorial (n + 1)) ^ 2 := by rw [Nat.factorial_succ]; ring

private lemma choose_le_two_pow_choose_two_sub_one {N k : ℕ} (hk : 3 ≤ k)
    (hN : N ^ 2 ≤ 2 ^ k) : N.choose k ≤ 2 ^ (k.choose 2 - 1) := by
  have hk2 : 1 ≤ k.choose 2 := by
    have h3 : (3 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hk
    have : (3 : ℕ).choose 2 = 3 := by decide
    omega
  have hexp : 2 * (k.choose 2 - 1) + (k + 2) = k * k := by
    have h2c : 2 * k.choose 2 = k * (k - 1) := by
      have h := Nat.choose_two_right k
      have hdvd : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
      omega
    have hkk : k * (k - 1) + k = k * k := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.mul_add, Nat.add_mul]
    omega
  have hdesc : Nat.factorial k * N.choose k ≤ N ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N k
  have hsq : (N.choose k) ^ 2 * (Nat.factorial k) ^ 2 ≤
      (2 ^ (k.choose 2 - 1)) ^ 2 * (Nat.factorial k) ^ 2 := by
    calc (N.choose k) ^ 2 * (Nat.factorial k) ^ 2
        = (Nat.factorial k * N.choose k) ^ 2 := by ring
      _ ≤ (N ^ k) ^ 2 := Nat.pow_le_pow_left hdesc 2
      _ = (N ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left hN k
      _ = 2 ^ (k * k) := by rw [← pow_mul]
      _ = 2 ^ (2 * (k.choose 2 - 1) + (k + 2)) := by rw [hexp]
      _ = (2 ^ (k.choose 2 - 1)) ^ 2 * 2 ^ (k + 2) := by
          rw [pow_add, mul_comm 2, pow_mul]
      _ ≤ (2 ^ (k.choose 2 - 1)) ^ 2 * (Nat.factorial k) ^ 2 :=
          Nat.mul_le_mul_left _ (two_pow_add_two_le_factorial_sq hk)
  have hfac_pos : 0 < (Nat.factorial k) ^ 2 := Nat.pow_pos (Nat.factorial_pos k)
  have hle_sq : (N.choose k) ^ 2 ≤ (2 ^ (k.choose 2 - 1)) ^ 2 :=
    Nat.le_of_mul_le_mul_right hsq hfac_pos
  by_contra hlt
  push Not at hlt
  have hlt_sq : (2 ^ (k.choose 2 - 1)) ^ 2 < (N.choose k) ^ 2 :=
    Nat.pow_lt_pow_left hlt (by decide)
  omega

private lemma not_ramsey_property_of_sq_le_two_pow {N k : ℕ} (hk : 3 ≤ k)
    (hN : N ^ 2 ≤ 2 ^ k) : ¬ ramsey_property k k N := by
  let X : Finset (Sym2 (Fin N)) := (completeGraph (Fin N)).edgeFinset
  let cliqueEdges : Finset (Fin N) → Finset X :=
    fun S => Finset.univ.filter (fun e : X => ∀ v ∈ e.1, v ∈ S)
  let 𝓕 : Finset (Finset X) := ((Finset.univ : Finset (Fin N)).powersetCard k).image cliqueEdges
  have hcard_edges : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      (cliqueEdges S).card = k.choose 2 := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hbij : (cliqueEdges S).card = (S.powersetCard 2).card := by
      apply Finset.card_bij (fun e _ => e.1.toFinset)
      · intro e he
        rw [Finset.mem_powersetCard]
        refine ⟨fun v hv => (Finset.mem_filter.mp he).2 v (Sym2.mem_toFinset.mp hv), ?_⟩
        have hnd : ¬ e.1.IsDiag :=
          (completeGraph (Fin N)).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp e.2)
        exact Sym2.card_toFinset_of_not_isDiag e.1 hnd
      · intro e₁ _ e₂ _ heq
        apply Subtype.ext
        ext v
        simpa [Sym2.mem_toFinset] using congrArg (v ∈ ·) heq
      · intro p hp
        obtain ⟨hpS, hp2⟩ := Finset.mem_powersetCard.mp hp
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp2
        have hmemX : s(u, v) ∈ X := SimpleGraph.mem_edgeFinset.mpr huv
        refine ⟨⟨s(u, v), hmemX⟩, ?_, ?_⟩
        · simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          intro w hw
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> exact hpS (by simp)
        · ext w
          simp [Sym2.mem_toFinset]
    rw [hbij, Finset.card_powersetCard, hScard]
  have hd : k.choose 2 ≥ 2 := by
    have h3 : (3 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hk
    have : (3 : ℕ).choose 2 = 3 := by decide
    omega
  have hF_unif : ∀ A ∈ 𝓕, A.card = k.choose 2 := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    exact hcard_edges S hS
  have hF_card : 𝓕.card ≤ 2 ^ (k.choose 2 - 1) := by
    calc 𝓕.card
        ≤ ((Finset.univ : Finset (Fin N)).powersetCard k).card := Finset.card_image_le
      _ = N.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ 2 ^ (k.choose 2 - 1) := choose_le_two_pow_choose_two_sub_one hk hN
  obtain ⟨cX, hcX⟩ := theorem_1 (h_d := hd) 𝓕 hF_unif hF_card
  intro hram
  let c : (completeGraph (Fin N)).edgeSet → Fin 2 :=
    fun e => cX ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩
  have hno_mono : ∀ (col : Fin 2) (g : completeGraph (Fin k) →g completeGraph (Fin N)),
      ¬ ∀ e : (completeGraph (Fin k)).edgeSet, c (g.mapEdgeSet e) = col := by
    intro col g hg
    let S : Finset (Fin N) := Finset.univ.image g
    have hSmem : S ∈ (Finset.univ : Finset (Fin N)).powersetCard k := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ g.injective_of_top_hom, Finset.card_univ,
        Fintype.card_fin]
    obtain ⟨x, y, hx0, hy1⟩ := hcX (cliqueEdges S) (Finset.mem_image_of_mem cliqueEdges hSmem)
    have hpick : ∃ eX : cliqueEdges S, cX eX.1 ≠ col := by
      by_cases hcol : col = 0
      · exact ⟨y, by rw [hy1, hcol]; decide⟩
      · exact ⟨x, by rw [hx0]; exact Ne.symm hcol⟩
    obtain ⟨⟨⟨s, hsX⟩, hsCl⟩, hne⟩ := hpick
    have hsAll : ∀ v ∈ s, v ∈ S := (Finset.mem_filter.mp hsCl).2
    induction s using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [X, SimpleGraph.mem_edgeFinset] using hsX
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hsAll u (by simp))
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (hsAll v (by simp))
      have hab : a ≠ b := fun h => huv (congrArg g h)
      have hge := hg ⟨s(a, b), by simpa using hab⟩
      have hmap : c (g.mapEdgeSet ⟨s(a, b), by simpa using hab⟩) = cX ⟨s(g a, g b), hsX⟩ := rfl
      rw [hmap] at hge
      exact hne hge
  rcases hram c with ⟨g, hg⟩ | ⟨h, hh⟩
  · exact hno_mono 0 g hg
  · exact hno_mono 1 h hh

/-- Strict lower bound for diagonal Ramsey numbers (`k ≥ 3`): `R(k, k) > 2 ^ (k / 2)`. -/
theorem ramsey_gt_two_pow_half (k : ℕ) (h_k : k ≥ 3) :
    (ramsey k k : ℝ) > (2 : ℝ) ^ ((k : ℝ) / 2) := by
  by_contra hle
  push Not at hle
  have hsq_real : ((ramsey k k : ℝ)) ^ 2 ≤ (2 : ℝ) ^ k := by
    calc ((ramsey k k : ℝ)) ^ 2
        ≤ ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 := by
          gcongr
      _ = (2 : ℝ) ^ (((k : ℝ) / 2) * (2 : ℕ)) := by
          rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (k : ℝ) := by
          congr 1
          push_cast
          ring
      _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  have hsq : (ramsey k k) ^ 2 ≤ 2 ^ k := by exact_mod_cast hsq_real
  exact not_ramsey_property_of_sq_le_two_pow h_k hsq (ramsey.spec (by omega) (by omega))

/-- Theorem 2 (Erdős 1947). Lower bound for `ramsey k k`: `R(k, k) ≥ 2 ^ (k / 2)`. -/
theorem ramsey_geq_two_pow_half (k : ℕ) (h_k : k ≥ 2) :
    (ramsey k k : ℝ) ≥ (2 : ℝ) ^ ((k : ℝ) / 2) := by
  by_cases hk2 : k = 2
  · subst hk2
    rw [ramsey.two]
    norm_num
  · exact le_of_lt (ramsey_gt_two_pow_half k (by omega))

/-
/-! Theorem 3-/

/-- Chromatic Number of a graph -- Should be introduced in part about Kneser Graphs-/



noncomputable def girth {V : Type _} (G : SimpleGraph V) :=
  Inf {N : ℕ | N ≥ 1 ∧ ∃ (u : V) (W : G.Walk u u), N = W.length ∧ W.IsCycle}

theorem theorem_3 (k : ℕ) (h_k : k ≥ 2) :
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.chromaticNumber > k ∧ girth G > k := by
  sorry


/-! Crossing Number and Theorem 4, TODO: Finish Def. of crossing numbers-/
noncomputable def crossing_number {V : Type _} (G: SimpleGraph V) :=
  Inf {N : ℕ | ∃ (c : V → ℝ × ℝ) (f : G.edgeSet → (Set.Icc (0:ℝ) 1) → ℝ × ℝ),
                  Function.Injective c ∧
                  ∀ (e : G.edgeSet) (v : V) (h : v ∈ (e : Sym2 V)),
                    ({v, Sym2.Mem.other h} :Set V).image c =
                      (Coe.coe ⁻¹' ({0,1} : set ℝ)).image (f e) ∧
                    true }
        -- We'd like that at every point in ℝ× ℝ, at most two paths intersect transversally

/-- Theorem 4, TODO: should infer [fintype G.edge_set]-/
theorem theorem_4 {V : Type _} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (m n : ℕ)
  (H : m ≥ 4 * n) (h_n : n = Fintype.card V) (h_m : m = Fintype.card G.edgeSet) :
  crossing_number G ≥ m ^ 3 / n ^ 2 / 64 := by
  sorry

 -/

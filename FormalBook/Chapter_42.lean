/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching, AItoBit
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Sion

@[expose] public section

/-!
# Communicating without errors

The strong power of a confusion graph describes the ambiguity between words.
We prove the bound of Lovász by computing a minimum over probability distributions
and tensoring the representation. For the pentagon we give coordinates for the umbrella.
For odd cycles we compute the spectrum and realize the Gram matrix directly using
the real and imaginary parts of the Fourier modes.

We derive the duality formula (2) from the minimax theorem and give a direct
proof of the product formula (1) by taking two successive marginals.
The golden section is recovered from the umbrella coordinates. The spectral
construction uses exactly the rank dimension by dropping zero eigenmodes.
-/

noncomputable section

open Finset SimpleGraph

namespace chapter42

variable {V D : Type*}

/-- Two distinct words are confusable when their symbols agree or are adjacent
in each position. -/
def confusionPower (G : SimpleGraph V) (n : ℕ) : SimpleGraph (Fin n → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun i ↦ (h.2 i).imp Eq.symm fun e ↦ e.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Distinguishable words have a position where the two symbols are distinguishable. -/
theorem exists_separating_position {G : SimpleGraph V} {n : ℕ} {x y : Fin n → V}
    (hne : x ≠ y) (h : ¬ (confusionPower G n).Adj x y) :
    ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i) := by
  by_contra! h'
  exact h ⟨hne, fun i ↦ or_iff_not_imp_left.mpr (h' i)⟩

/-- The rates before taking logarithms, for all positive block lengths. -/
def rates (G : SimpleGraph V) : Set ℝ :=
  {r | ∃ n : ℕ, n ≠ 0 ∧ r = ((confusionPower G n).indepNum : ℝ) ^ (n : ℝ)⁻¹}

/-- Shannon's zero-error capacity. -/
def capacity (G : SimpleGraph V) : ℝ := sSup (rates G)

section

variable [Fintype V] {G : SimpleGraph V}

/-- Words over an independent alphabet form an independent set in the strong power. -/
theorem pow_indepNum_le (G : SimpleGraph V) (n : ℕ) :
    G.indepNum ^ n ≤ (confusionPower G n).indepNum := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq, ← Fintype.card_piFinset_const]
  apply IsIndepSet.card_le_indepNum
  intro x hx y hy _ h
  apply h.1
  funext i
  exact (h.2 i).resolve_right fun e ↦ hs.isIndepSet (Fintype.mem_piFinset.mp hx i)
    (Fintype.mem_piFinset.mp hy i) e.ne e

/-- Every rate is bounded by the size of the alphabet. -/
theorem rates_bddAbove (G : SimpleGraph V) : BddAbove (rates G) := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨s, hs⟩ := (confusionPower G n).exists_isNIndepSet_indepNum
  have hc := s.card_le_univ
  rw [hs.card_eq, Fintype.card_pi_const] at hc
  calc
    _ ≤ ((Fintype.card V : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hc) (by positivity)
    _ = _ := Real.pow_rpow_inv_natCast (by positivity) hn

/-- A code of length `n` and size `k` gives a lower bound for capacity. -/
theorem le_capacity_of_le_indepNum {n k : ℕ} (hn : n ≠ 0)
    (hk : k ≤ (confusionPower G n).indepNum) :
    (k : ℝ) ^ (n : ℝ)⁻¹ ≤ capacity G := by
  exact (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hk) (by positivity)).trans
    (le_csSup (rates_bddAbove G) ⟨n, hn, rfl⟩)

theorem indepNum_le_capacity (G : SimpleGraph V) : (G.indepNum : ℝ) ≤ capacity G := by
  simpa using le_capacity_of_le_indepNum one_ne_zero (pow_indepNum_le G 1)

end

/-- The weighted sum of the representing vectors over a support `s`. -/
def barycenter (v : V → D → ℝ) (s : Finset V) (p : V → ℝ) : D → ℝ :=
  ∑ i ∈ s, p i • v i

/-- Uniform probability weights for a finite support, used only on that support. -/
def weights (s : Finset V) : V → ℝ := fun _ ↦ (s.card : ℝ)⁻¹

theorem sum_weights {s : Finset V} (hs : s.Nonempty) : ∑ i ∈ s, weights s i = 1 := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp [weights, h]

section Shannon

variable {W X : Type*} [Fintype V] [Fintype W] [Fintype X]
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X} {a b : ℝ}

/-- Shannon's value λ is the least possible maximum clique mass. The lower bound
is stated homogeneously so we can use it without dividing by the total mass. -/
structure IsCliqueValue (G : SimpleGraph V) (a : ℝ) : Prop where
  upper : ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    ∀ s : Finset V, G.IsClique s → ∑ i ∈ s, p i ≤ a
  lower : ∀ p : V → ℝ, (∀ i, 0 ≤ p i) →
    ∃ s : Finset V, G.IsClique s ∧ a * ∑ i, p i ≤ ∑ i ∈ s, p i

theorem IsCliqueValue.pos (h : IsCliqueValue G a) : 0 < a := by
  obtain ⟨p, hp, hw, hmax⟩ := h.upper
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (hw ▸ one_ne_zero : ∑ i, p i ≠ 0)
  exact (lt_of_le_of_ne (hp i) hi.symm).trans_le (by simpa using hmax {i} (by simp))

theorem IsCliqueValue.unique (h : IsCliqueValue G a) (h' : IsCliqueValue G b) : a = b := by
  have le {x y : ℝ} (hx : IsCliqueValue G x) (hy : IsCliqueValue G y) : x ≤ y := by
    obtain ⟨p, hp, hw, hmax⟩ := hy.upper
    obtain ⟨s, hs, hl⟩ := hx.lower p hp
    simpa [hw] using hl.trans (hmax s hs)
  exact le_antisymm (le h h') (le h' h)

private def distributions (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem distributions_compact (I : Type*) [Fintype I] :
    IsCompact (distributions I) := by
  have he : distributions I = Set.Icc (0 : I → ℝ) 1 ∩ {p | ∑ i, p i = (1 : ℝ)} := by
    ext p
    exact ⟨fun h ↦ ⟨⟨h.1, fun i ↦
      (single_le_sum (fun j _ ↦ h.1 j) (mem_univ i)).trans_eq h.2⟩, h.2⟩,
      fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum univ fun i _ ↦ continuous_apply i) continuous_const)

private theorem distributions_convex (I : Type*) [Fintype I] :
    Convex ℝ (distributions I) := by
  intro p hp q hq x y hx hy hxy
  refine ⟨fun i ↦ add_nonneg (mul_nonneg hx (hp.1 i)) (mul_nonneg hy (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hp.2, hq.2, mul_one, hxy]

private theorem point_mem_distributions {I : Type*} [Fintype I] [DecidableEq I] (x : I) :
    (fun i ↦ if i = x then (1 : ℝ) else 0) ∈ distributions I :=
  ⟨fun i ↦ by by_cases hi : i = x <;> simp [hi], by simp⟩

/-- The minimum over all vertex distributions is attained. -/
theorem exists_cliqueValue (G : SimpleGraph V) [Nonempty V] : ∃ a, IsCliqueValue G a := by
  classical
  let C := (univ : Finset (Finset V)).filter fun s : Finset V ↦ G.IsClique s
  have hC : C.Nonempty := ⟨∅, by simp [C]⟩
  let mass := fun (s : Finset V) (p : V → ℝ) ↦ ∑ i ∈ s, p i
  let M := fun p : V → ℝ ↦ C.sup' hC (fun s ↦ mass s p)
  have hc : Continuous M := Continuous.finset_sup'_apply (f := mass) hC
    (fun s _ ↦ continuous_finsetSum s fun i _ ↦ continuous_apply i)
  obtain ⟨p, hp, hmin⟩ := (distributions_compact V).exists_isMinOn
    ⟨_, point_mem_distributions (Classical.arbitrary V)⟩ hc.continuousOn
  refine ⟨M p, ⟨p, hp.1, hp.2, fun s h ↦ le_sup' (fun t ↦ mass t p) (by simp [C, h])⟩, ?_⟩
  intro q hq
  rcases (sum_nonneg (s := univ) (fun i _ ↦ hq i)).eq_or_lt with hz | hz
  · exact ⟨∅, by simp, by simp [← hz]⟩
  let w := fun i ↦ q i / ∑ j, q j
  have hw : w ∈ distributions V := ⟨fun i ↦ div_nonneg (hq i) hz.le,
    by simp only [w, ← sum_div, div_self hz.ne']⟩
  obtain ⟨s, hsc, hws⟩ := exists_mem_eq_sup' hC fun t ↦ mass t w
  refine ⟨s, (mem_filter.mp hsc).2, (le_div_iff₀ hz).mp ?_⟩
  simpa only [mass, w, ← sum_div] using (show M p ≤ M w from hmin hw).trans_eq hws

/-- Duality (2). The best lower bound on the mass covering every vertex, over all
probability distributions on the cliques, is exactly Shannon's value. -/
theorem IsCliqueValue.duality [DecidableEq V] [DecidableRel G.Adj]
    (h : IsCliqueValue G a) :
    IsGreatest {r : ℝ | ∃ q : {s : Finset V // G.IsClique s} → ℝ,
      (∀ s, 0 ≤ q s) ∧ (∑ s, q s) = 1 ∧ ∀ i : V, r ≤ ∑ s, if i ∈ s.val then q s else 0} a := by
  classical
  let C := {s : Finset V // G.IsClique s}
  let f := fun (p : V → ℝ) (q : C → ℝ) ↦ ∑ s, q s * ∑ i ∈ s.val, p i
  obtain ⟨u, hu, hw, hupp⟩ := h.upper
  constructor
  · have hsad : ∃ p ∈ distributions V, ∃ q ∈ distributions C,
        IsSaddlePointOn (distributions V) (distributions C) f p q := by
      refine Sion.exists_isSaddlePointOn (f := f) ⟨u, hu, hw⟩ (distributions_convex V)
        (distributions_compact V) ?_ ?_ (distributions_convex C)
        ⟨_, point_mem_distributions (⟨∅, by simp⟩ : C)⟩ (distributions_compact C) ?_ ?_
      · intro q _
        apply ContinuousOn.lowerSemicontinuousOn
        exact (continuous_finsetSum univ fun s _ ↦ continuous_const.mul
          (continuous_finsetSum s.val fun i _ ↦ continuous_apply i)).continuousOn
      · intro q _
        apply ConvexOn.quasiconvexOn
        refine ⟨distributions_convex V, ?_⟩
        intro p _ p' _ x y _ _ _
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
          ← mul_sum, mul_add, mul_left_comm (q _), le_refl]
      · intro p _
        apply ContinuousOn.upperSemicontinuousOn
        exact (continuous_finsetSum univ fun s _ ↦
          (continuous_apply s).mul continuous_const).continuousOn
      · intro p _
        apply ConcaveOn.quasiconcaveOn
        refine ⟨distributions_convex C, ?_⟩
        intro q _ q' _ x y _ _ _
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
          mul_assoc, ← mul_sum, le_refl]
    obtain ⟨p, hp, q, hq, hs⟩ := hsad
    obtain ⟨t, ht, ht'⟩ := h.lower p hp.1
    rw [hp.2, mul_one] at ht'
    refine ⟨q, hq.1, hq.2, fun i ↦ ?_⟩
    have hbound := hs _ (point_mem_distributions i) _ (point_mem_distributions (⟨t, ht⟩ : C))
    apply ht'.trans
    simp [f, ite_mul, mul_ite] at hbound
    rw [Fintype.sum_ite_eq'] at hbound
    exact hbound
  · rintro r ⟨q, hq, hq', hcov⟩
    calc
      r = ∑ i, u i * r := by rw [← sum_mul, hw, one_mul]
      _ ≤ ∑ i, u i * ∑ s, (if i ∈ s.val then q s else 0) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcov i) (hu i)
      _ = f u q := by
        simp_rw [mul_sum]
        rw [sum_comm]
        simp only [f, mul_ite, mul_zero, sum_ite_mem, univ_inter, mul_sum, mul_comm _ (q _)]
        rfl
      _ ≤ ∑ s, q s * a := sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (hupp s.val s.property) (hq s)
      _ = a := by rw [← sum_mul, hq', one_mul]

theorem IsCliqueValue.indepNum_le (h : IsCliqueValue G a) : (G.indepNum : ℝ) ≤ a⁻¹ := by
  classical
  obtain ⟨t, ht⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨s, hs, hl⟩ := h.lower (fun i ↦ if i ∈ t then 1 else 0)
    (fun _ ↦ by split <;> norm_num)
  have hc : #(s ∩ t) ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    by_contra hne
    obtain ⟨hi, hi'⟩ := mem_inter.mp hi
    obtain ⟨hj, hj'⟩ := mem_inter.mp hj
    exact ht.isIndepSet hi' hj' hne (hs hi hj hne)
  rw [← one_div, le_div_iff₀ h.pos, mul_comm]
  simpa only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, ht.card_eq]
    using hl.trans (by simpa [sum_ite_mem] using (show (#(s ∩ t) : ℝ) ≤ 1 by exact_mod_cast hc))

/-- Equation (1). The upper bound uses a product distribution. For the reverse
inequality, first find a heavy clique for the marginal on `V`, then another for
the mass on `W` restricted to that clique. This avoids invoking LP duality. -/
theorem IsCliqueValue.product (ha : IsCliqueValue G a) (hb : IsCliqueValue H b)
    (e : V × W ≃ X)
    (he : ∀ x y, (e x = e y ∨ K.Adj (e x) (e y)) ↔
      (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)) :
    IsCliqueValue K (a * b) := by
  classical
  constructor
  · obtain ⟨p, hp, hwp, hup⟩ := ha.upper
    obtain ⟨q, hq, hwq, huq⟩ := hb.upper
    let z := fun x ↦ p (e.symm x).1 * q (e.symm x).2
    have hz (x : X) : 0 ≤ z x := mul_nonneg (hp _) (hq _)
    have hprod (s : Finset V) (t : Finset W) :
        ∑ x ∈ (s ×ˢ t).map e.toEmbedding, z x = (∑ i ∈ s, p i) * ∑ j ∈ t, q j := by
      simp only [sum_map, sum_product, z, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
        sum_mul_sum]
    refine ⟨z, hz, ?_, ?_⟩
    · rw [← e.sum_comp z, Fintype.sum_prod_type]
      simp only [z, Equiv.symm_apply_apply, ← mul_sum, hwq, mul_one, hwp]
    intro c hc
    let s := c.image (fun i ↦ (e.symm i).1)
    let t := c.image (fun i ↦ (e.symm i).2)
    have hpair (i : X) (hi : i ∈ c) (j : X) (hj : j ∈ c) :=
      (he (e.symm i) (e.symm j)).mp (by
        simp only [Equiv.apply_symm_apply]
        exact or_iff_not_imp_left.mpr (hc hi hj))
    have hs : G.IsClique s := by
      intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact (hpair i hi j hj).1.resolve_left hne
    have ht : H.IsClique t := by
      intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact (hpair i hi j hj).2.resolve_left hne
    have hsub : c ⊆ (s ×ˢ t).map e.toEmbedding := by
      intro i hi
      refine mem_map.mpr ⟨e.symm i, mem_product.mpr ⟨?_, ?_⟩, e.apply_symm_apply i⟩
      · exact mem_image_of_mem _ hi
      · exact mem_image_of_mem _ hi
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hz i)).trans
    rw [hprod]
    exact mul_le_mul (hup s hs) (huq t ht) (sum_nonneg fun _ _ ↦ hq _) ha.pos.le
  · intro p hp
    obtain ⟨s, hs, hsa⟩ := ha.lower (fun i ↦ ∑ j, p (e (i, j)))
      (fun _ ↦ sum_nonneg fun _ _ ↦ hp _)
    obtain ⟨t, ht, htb⟩ := hb.lower (fun j ↦ ∑ i ∈ s, p (e (i, j)))
      (fun _ ↦ sum_nonneg fun _ _ ↦ hp _)
    refine ⟨(s ×ˢ t).map e.toEmbedding, ?_, ?_⟩
    · intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      obtain ⟨hi, hi'⟩ := mem_product.mp hi
      obtain ⟨hj, hj'⟩ := mem_product.mp hj
      exact ((he i j).mpr ⟨or_iff_not_imp_left.mpr (hs hi hj),
        or_iff_not_imp_left.mpr (ht hi' hj')⟩).resolve_left hne
    · rw [sum_comm, sum_comm (s := t)] at htb
      rw [← e.sum_comp p, Fintype.sum_prod_type, sum_map, sum_product, mul_comm a, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsa hb.pos.le).trans htb

omit [Fintype V] in
lemma confusable_iff {n : ℕ} (x y : Fin n → V) :
    (x = y ∨ (confusionPower G n).Adj x y) ↔
      ∀ i, x i = y i ∨ G.Adj (x i) (y i) := by
  constructor
  · rintro (rfl | h)
    · exact fun _ ↦ Or.inl rfl
    · exact h.2
  · exact fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ ⟨hne, h⟩

/-- Shannon's value on a strong power. -/
theorem IsCliqueValue.power (h : IsCliqueValue G a) (n : ℕ) :
    IsCliqueValue (confusionPower G n) (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    constructor
    · refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun s _ ↦ ?_⟩
      simpa using (show (#s : ℝ) ≤ Fintype.card (Fin 0 → V) by
        exact_mod_cast s.card_le_univ)
    · intro p _
      exact ⟨univ, fun x _ y _ hne ↦ (hne (Subsingleton.elim x y)).elim, by simp⟩
  | succ n ih =>
    rw [pow_succ']
    apply h.product ih (Fin.consEquiv (fun _ : Fin (n + 1) ↦ V))
    rintro ⟨x, xs⟩ ⟨y, ys⟩
    rw [confusable_iff, confusable_iff]
    change (∀ i, Fin.cons (α := fun _ ↦ V) x xs i = Fin.cons (α := fun _ ↦ V) y ys i ∨
      G.Adj (Fin.cons (α := fun _ ↦ V) x xs i) (Fin.cons (α := fun _ ↦ V) y ys i)) ↔ _
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

omit [Fintype V] in
private theorem capacity_bound (ha : 0 < a)
    (h : ∀ n : ℕ, ((confusionPower G n).indepNum : ℝ) ≤ (a ^ n)⁻¹) :
    capacity G ≤ a⁻¹ := by
  apply csSup_le
  · exact ⟨_, 1, one_ne_zero, rfl⟩
  rintro _ ⟨n, hn, rfl⟩
  have hp := h n
  rw [← inv_pow] at hp
  exact (Real.rpow_le_rpow (by positivity) hp (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
    (Real.pow_rpow_inv_natCast (inv_nonneg.mpr ha.le) hn)

/-- Shannon's upper bound on the zero-error capacity. -/
theorem IsCliqueValue.capacity_le (h : IsCliqueValue G a) : capacity G ≤ a⁻¹ :=
  capacity_bound h.pos (fun n ↦ (h.power n).indepNum_le)

/-- A cycle of length at least four has no triangles. -/
theorem card_clique_cycleGraph {m : ℕ} (hm : 4 ≤ m) {s : Finset (Fin m)}
    (hs : (cycleGraph m).IsClique s) : #s ≤ 2 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hn (j : Fin (l + 4)) (hj : j ∈ s) (hji : j ≠ i) : j = i - 1 ∨ j = i + 1 := by
    have h : j ∈ (cycleGraph (l + 4)).neighborFinset i :=
      mem_neighborFinset _ _ _ |>.mpr (hs hi hj hji.symm)
    simpa [cycleGraph_neighborFinset] using h
  have h2 : (1 : Fin (l + 4)) + 1 ≠ 0 := ne_of_beq_false rfl
  have h3 : (1 : Fin (l + 4)) + (1 + 1) ≠ 0 := ne_of_beq_false rfl
  have hsep : i - 1 ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact h2
  by_cases hp : i + 1 ∈ s
  · have hm' : i - 1 ∉ s := by
      intro hx
      have h : i - 1 ∈ (cycleGraph (l + 4)).neighborFinset (i + 1) :=
        (mem_neighborFinset _ _ _).mpr (hs hp hx hsep.symm)
      rw [cycleGraph_neighborFinset, mem_insert, mem_singleton, add_sub_cancel_right] at h
      rcases h with h | h
      · simp at h
      · rw [sub_eq_iff_eq_add, add_assoc i, add_assoc i, add_assoc, left_eq_add] at h
        exact h3 h
    have hsub : s ⊆ {i, i + 1} := by
      intro j hj
      rw [mem_insert, mem_singleton]
      exact or_iff_not_imp_left.mpr fun h ↦ (hn j hj h).resolve_left (by rintro rfl; exact hm' hj)
    exact (card_le_card hsub).trans card_le_two
  · have hsub : s ⊆ {i, i - 1} := by
      intro j hj
      rw [mem_insert, mem_singleton]
      exact or_iff_not_imp_left.mpr fun h ↦ (hn j hj h).resolve_right (by rintro rfl; exact hp hj)
    exact (card_le_card hsub).trans card_le_two

/-- Uniform vertex weights give the upper bound. Averaging over edges gives the lower bound. -/
theorem cliqueValue_cycleGraph {m : ℕ} (hm : 4 ≤ m) :
    IsCliqueValue (cycleGraph m) (2 / m) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
  constructor
  · refine ⟨weights univ, fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _),
      sum_weights univ_nonempty, ?_⟩
    intro s hs
    simp only [weights, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_clique_cycleGraph hm hs)
      (by positivity)
  · intro p _
    have hsum : ∑ i, (p i + p (i + 1)) = 2 * ∑ i, p i := by
      rw [sum_add_distrib, two_mul]
      exact congrArg ((∑ i, p i) + ·) (Equiv.sum_comp (Equiv.addRight 1) p)
    obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun i ↦ p i + p (i + 1)) univ_nonempty
    have h := sum_le_sum (s := univ) hi
    rw [hsum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h
    have hne : i ≠ i + 1 := by simp
    refine ⟨{i, i + 1}, ?_, ?_⟩
    · have ha : (cycleGraph (l + 4)).Adj i (i + 1) := by simp [cycleGraph_adj]
      simpa [hne] using ha
    · rw [sum_pair hne, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (_ + _ : ℝ)]
      exact h

end Shannon

variable [Fintype V] [Fintype D] {G : SimpleGraph V} {v : V → D → ℝ} {σ : ℝ}

/-- The values of μ(x), the squared length of the barycenter of a probability distribution.
Weights outside `s` are ignored, i.e. the distribution is extended by zero. -/
def energies (v : V → D → ℝ) : Set ℝ :=
  {r | ∃ (s : Finset V) (p : V → ℝ), (∀ i ∈ s, 0 ≤ p i) ∧ (∑ i ∈ s, p i) = 1 ∧
    r = barycenter v s p ⬝ᵥ barycenter v s p}

/-- An orthonormal representation with constant σ as in the chapter.
Only distinct, nonadjacent pairs are required to be orthogonal. -/
structure IsRepresentation (G : SimpleGraph V) (v : V → D → ℝ) (σ : ℝ) : Prop where
  unit : ∀ i, v i ⬝ᵥ v i = 1
  orthogonal : ∀ i j, i ≠ j → ¬ G.Adj i j → v i ⬝ᵥ v j = 0
  constant : ∀ i, v i ⬝ᵥ barycenter v univ (weights univ) = σ
  ne_zero : σ ≠ 0

omit [Fintype V] in
theorem barycenter_dot (s : Finset V) (p : V → ℝ) (w : D → ℝ) :
    barycenter v s p ⬝ᵥ w = ∑ i ∈ s, p i * (v i ⬝ᵥ w) := by
  simp only [barycenter, sum_dotProduct, smul_dotProduct, smul_eq_mul]

namespace IsRepresentation

/-- (A) The uniform distribution on an independent set has energy `1 / |s|`. -/
theorem inv_card_mem_energies (h : IsRepresentation G v σ) {s : Finset V}
    (hs : s.Nonempty) (hi : G.IsIndepSet s) : (s.card : ℝ)⁻¹ ∈ energies v := by
  refine ⟨s, weights s, fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), sum_weights hs, ?_⟩
  have he (i : V) (hmem : i ∈ s) : v i ⬝ᵥ barycenter v s (weights s) = (s.card : ℝ)⁻¹ := by
    rw [barycenter, dotProduct_sum, sum_eq_single_of_mem i hmem]
    · rw [dotProduct_smul, h.unit, smul_eq_mul, mul_one]
      rfl
    · intro j hj hji
      rw [dotProduct_smul, h.orthogonal i j hji.symm (hi hmem hj hji.symm), smul_zero]
  rw [barycenter_dot, sum_congr rfl (fun i hi' ↦ congrArg (weights s i * ·) (he i hi')),
    ← sum_mul, sum_weights hs, one_mul]

/-- Every barycenter has the same dot product with the uniform barycenter. -/
theorem dot_barycenter (h : IsRepresentation G v σ) {s : Finset V} {p : V → ℝ}
    (hp : ∑ i ∈ s, p i = 1) :
    barycenter v s p ⬝ᵥ barycenter v univ (weights univ) = σ := by
  simp only [barycenter_dot, h.constant, ← sum_mul, hp, one_mul]

variable [Nonempty V]

/-- (B) The minimum energy is σ. We use `0 ≤ |a - u|²` in place of Cauchy–Schwarz. -/
theorem isLeast_energies (h : IsRepresentation G v σ) : IsLeast (energies v) σ := by
  have hw := sum_weights (univ_nonempty (α := V))
  have hu := h.dot_barycenter hw
  refine ⟨⟨univ, weights univ, fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), hw, hu.symm⟩, ?_⟩
  rintro _ ⟨s, p, _, hp, rfl⟩
  have hnonneg (x : D → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hdist := hnonneg (barycenter v s p - barycenter v univ (weights univ))
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu,
    dotProduct_comm (barycenter v univ _), h.dot_barycenter hp] at hdist
  simpa only [sub_self, sub_zero, sub_nonneg] using hdist

theorem pos (h : IsRepresentation G v σ) : 0 < σ := by
  refine lt_of_le_of_ne ?_ h.ne_zero.symm
  rw [← h.dot_barycenter (sum_weights (univ_nonempty (α := V)))]
  exact sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Inequality (7) for a single symbol. -/
theorem indepNum_le (h : IsRepresentation G v σ) : (G.indepNum : ℝ) ≤ σ⁻¹ := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using (inv_nonneg.mpr h.pos.le)
  · have hσ := h.isLeast_energies.2 (h.inv_card_mem_energies hne hs.isIndepSet)
    simpa using inv_anti₀ h.pos hσ

end IsRepresentation

section Product

variable {W E : Type*} {H : SimpleGraph W} {w : W → E → ℝ} {τ : ℝ}

/-- The strong product of two confusion graphs. -/
def confusionProduct (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧
    (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.imp Eq.symm fun e ↦ e.symm,
    h.2.2.imp Eq.symm fun e ↦ e.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Equation (1) on the usual Cartesian vertex set. -/
theorem IsCliqueValue.mul [Fintype W] (h : IsCliqueValue G σ) (h' : IsCliqueValue H τ) :
    IsCliqueValue (confusionProduct G H) (σ * τ) := by
  apply h.product h' (Equiv.refl _)
  intro x y
  constructor
  · rintro (rfl | hxy)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact hxy.2
  · exact fun hxy ↦ or_iff_not_imp_left.mpr fun hne ↦ ⟨hne, hxy⟩

/-- The outer product of vectors representing two letters. -/
def tensorPair (v : V → D → ℝ) (w : W → E → ℝ) (x : V × W) (j : D × E) : ℝ :=
  v x.1 j.1 * w x.2 j.2

omit [Fintype V] in
theorem dot_tensorPair [Fintype E] (x y : V × W) :
    tensorPair v w x ⬝ᵥ tensorPair v w y =
      (v x.1 ⬝ᵥ v y.1) * (w x.2 ⬝ᵥ w y.2) := by
  rw [dotProduct, Fintype.sum_prod_type, dotProduct, dotProduct, sum_mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by unfold tensorPair; ring

/-- (C) The constant of the product representation is the product of the constants. -/
theorem IsRepresentation.mul [Fintype W] [Fintype E]
    (h : IsRepresentation G v σ) (h' : IsRepresentation H w τ) :
    IsRepresentation (confusionProduct G H) (tensorPair v w) (σ * τ) where
  unit x := by rw [dot_tensorPair, h.unit, h'.unit, one_mul]
  orthogonal x y hne hxy := by
    rw [dot_tensorPair]
    by_cases h₁ : x.1 = y.1 ∨ G.Adj x.1 y.1
    · have h₂ := not_or.mp (show ¬(x.2 = y.2 ∨ H.Adj x.2 y.2) from
        fun hy ↦ hxy ⟨hne, h₁, hy⟩)
      rw [h'.orthogonal _ _ h₂.1 h₂.2, mul_zero]
    · rw [h.orthogonal _ _ (not_or.mp h₁).1 (not_or.mp h₁).2, zero_mul]
  constant x := by
    rw [← h.constant x.1, ← h'.constant x.2]
    simp only [barycenter, weights, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul, mul_inv, dot_tensorPair]
    rw [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  ne_zero := mul_ne_zero h.ne_zero h'.ne_zero

end Product

/-- Coordinates of the tensor product of the vectors associated to a word. -/
def tensorWord (v : V → D → ℝ) (n : ℕ) (x : Fin n → V) (j : Fin n → D) : ℝ :=
  ∏ i, v (x i) (j i)

omit [Fintype V] in
theorem dot_tensorWord {n : ℕ} (x y : Fin n → V) :
    tensorWord v n x ⬝ᵥ tensorWord v n y = ∏ i, v (x i) ⬝ᵥ v (y i) := by
  simp only [dotProduct, tensorWord, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (j : D) ↦ v (x i) j * v (y i) j)).symm

/-- (C) The tensor representation on words has constant σⁿ. -/
theorem IsRepresentation.tensor (h : IsRepresentation G v σ) (n : ℕ) :
    IsRepresentation (confusionPower G n) (tensorWord v n) (σ ^ n) where
  unit x := by simp [dot_tensorWord, h.unit]
  orthogonal x y hne hxy := by
    obtain ⟨i, hi, hi'⟩ := exists_separating_position hne hxy
    rw [dot_tensorWord]
    exact prod_eq_zero (mem_univ i) (h.orthogonal _ _ hi hi')
  constant x := by
    have hc (i : Fin n) :
        ∑ y, (Fintype.card V : ℝ)⁻¹ * (v (x i) ⬝ᵥ v y) = σ := by
      simpa only [barycenter, weights, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, card_univ] using h.constant (x i)
    have hprod := Fintype.prod_sum
      (fun (i : Fin n) (y : V) ↦ (Fintype.card V : ℝ)⁻¹ * (v (x i) ⬝ᵥ v y))
    simpa only [barycenter, weights, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      card_univ, Fintype.card_pi_const, Nat.cast_pow, dot_tensorWord, hc,
      prod_mul_distrib, prod_const, Fintype.card_fin, inv_pow] using hprod.symm
  ne_zero := pow_ne_zero _ h.ne_zero

/-- Lovász's theorem, inequality (8). -/
theorem IsRepresentation.capacity_le [Nonempty V] (h : IsRepresentation G v σ) :
    capacity G ≤ σ⁻¹ :=
  capacity_bound h.pos (fun n ↦ (h.tensor n).indepNum_le)

section Pentagon

/-- After numbering from zero, the code in the book is `i ↦ (i, 2i)` modulo five. -/
def pentagonCode (i : Fin 5) : Fin 2 → Fin 5 := ![i, 2 * i]

theorem five_le_indepNum_square : 5 ≤ (confusionPower (cycleGraph 5) 2).indepNum := by
  have hsep : ∀ i j : Fin 5, i ≠ j →
      ∃ k : Fin 2, pentagonCode i k ≠ pentagonCode j k ∧
        ¬ (cycleGraph 5).Adj (pentagonCode i k) (pentagonCode j k) := by
    decide
  have hinj : Function.Injective pentagonCode := fun _ _ h ↦ congrFun h 0
  let s := univ.image pentagonCode
  have hs : (confusionPower (cycleGraph 5) 2).IsIndepSet s := by
    intro x hx y hy hne h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    obtain ⟨k, hk, hk'⟩ := hsep i j (ne_of_apply_ne _ hne)
    exact hk' ((h.2 k).resolve_left hk)
  simpa [s, card_image_of_injective _ hinj] using hs.card_le_indepNum

/-- The reciprocal of the golden ratio. -/
def goldenRecip : ℝ := (√5 - 1) / 2

theorem goldenRecip_sq : goldenRecip ^ 2 + goldenRecip = 1 := by
  unfold goldenRecip
  linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num) / 4

/-- A rotated Lovász umbrella. Ribs 0 and 2 have been chosen as coordinate axes. -/
def umbrella : Fin 5 → Fin 3 → ℝ :=
  let a := goldenRecip
  let b := √a
  ![![1, 0, 0], ![a, a, -(a * b)], ![0, 1, 0], ![0, a, b], ![a, 0, b]]

theorem umbrella_dot (i j : Fin 5) :
    umbrella i ⬝ᵥ umbrella j =
      if i = j then 1 else if (cycleGraph 5).Adj i j then goldenRecip else 0 := by
  have ha : 0 ≤ goldenRecip := by
    unfold goldenRecip
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  have hb := Real.sq_sqrt ha
  have hu : goldenRecip * goldenRecip + goldenRecip * goldenRecip +
      (goldenRecip * √goldenRecip) * (goldenRecip * √goldenRecip) = 1 := by
    linear_combination (1 + goldenRecip) * goldenRecip_sq + goldenRecip ^ 2 * hb
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [umbrella, dotProduct, Fin.sum_univ_three, hu]
  all_goals first
    | linear_combination goldenRecip_sq + hb
    | linear_combination hb
    | linear_combination -goldenRecip * hb

/-- Every rib has inner product `1 / √5` with the mean, the squared height of the umbrella. -/
theorem umbrella_representation : IsRepresentation (cycleGraph 5) umbrella (√5)⁻¹ where
  unit i := by simp [umbrella_dot]
  orthogonal i j hij h := by simp [umbrella_dot, hij, h]
  constant i := by
    have hsum : ∑ j, umbrella i ⬝ᵥ umbrella j = 1 + 2 * goldenRecip := by
      fin_cases i <;>
        simp (config := { decide := true }) [Fin.sum_univ_succ, umbrella_dot] <;> ring
    simp only [barycenter, weights, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, ← mul_sum, hsum, card_univ, Fintype.card_fin]
    apply mul_right_cancel₀ (show √(5 : ℝ) ≠ 0 by positivity)
    rw [inv_mul_cancel₀ (by positivity)]
    norm_num [goldenRecip]
    linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num) / 5
  ne_zero := by positivity

/-- Two uses of the pentagon channel distinguish exactly five words. -/
theorem indepNum_square_cycleGraph_five : (confusionPower (cycleGraph 5) 2).indepNum = 5 := by
  refine le_antisymm ?_ five_le_indepNum_square
  have h := (umbrella_representation.tensor 2).indepNum_le
  rw [← inv_pow, inv_inv, Real.sq_sqrt (by norm_num)] at h
  exact_mod_cast h

/-- Shannon's problem for the pentagon. -/
theorem capacity_cycleGraph_five : capacity (cycleGraph 5) = √5 := by
  apply le_antisymm
  · simpa using umbrella_representation.capacity_le
  · simpa [Real.sqrt_eq_rpow, one_div] using
      le_capacity_of_le_indepNum (by decide : 2 ≠ 0) five_le_indepNum_square

end Pentagon

section PentagonGeometry

/-- The diagonal length and side length are measured in the plane of the five tips. -/
def chord (i j : Fin 5) : ℝ :=
  √((umbrella i - umbrella j) ⬝ᵥ (umbrella i - umbrella j))

theorem chord_sq (i j : Fin 5) (hne : i ≠ j) :
    chord i j ^ 2 = if (cycleGraph 5).Adj i j then 2 * (1 - goldenRecip) else 2 := by
  have hn (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [chord, Real.sq_sqrt (hn _), sub_dotProduct,
    dotProduct_sub, dotProduct_sub, dotProduct_comm (umbrella j) (umbrella i),
    umbrella_representation.unit, umbrella_representation.unit,
    umbrella_dot i j, ite_eq_right hne]
  split <;> ring

/-- The diagonal is the golden ratio times the side length. -/
theorem golden_diagonal (i j k : Fin 5) (hij : (cycleGraph 5).Adj i j)
    (hik : i ≠ k) (h : ¬ (cycleGraph 5).Adj i k) :
    chord i k = (1 + √5) / 2 * chord i j := by
  have he : 0 ≤ chord i k := Real.sqrt_nonneg _
  have hs : 0 ≤ chord i j := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ he (by positivity)).mp
  rw [mul_pow, chord_sq i j hij.ne, chord_sq i k hik, ite_eq_left hij, ite_eq_right h]
  unfold goldenRecip
  linear_combination ((√5 - 1) / 4) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

/-- The diagonals AC and BE intersect at the point which cuts both in the golden
section. Here `A,B,C,D,E` are vertices numbered `0,1,2,3,4`, in that order. -/
theorem golden_intersection :
    goldenRecip • umbrella 0 + (1 - goldenRecip) • umbrella 2 =
      goldenRecip • umbrella 1 + (1 - goldenRecip) • umbrella 4 := by
  funext i
  fin_cases i <;> simp [umbrella]
  all_goals first
    | ring1
    | linear_combination -goldenRecip_sq
    | linear_combination √goldenRecip * goldenRecip_sq

/-- Squared radius of the circumcircle, measured from the uniform barycenter. -/
theorem umbrella_radius_sq (i : Fin 5) :
    let u := barycenter umbrella univ (weights univ)
    (umbrella i - u) ⬝ᵥ (umbrella i - u) = 2 / ((1 + √5) / 2 + 2) := by
  intro u
  have hu : u ⬝ᵥ u = (√5)⁻¹ :=
    umbrella_representation.dot_barycenter (sum_weights univ_nonempty)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu,
    dotProduct_comm u (umbrella i), umbrella_representation.unit]
  have hi : umbrella i ⬝ᵥ u = (√5)⁻¹ := umbrella_representation.constant i
  rw [hi]
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

end PentagonGeometry

section Spectral

open Matrix Unitary

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem adj_hermitian : (G.adjMatrix ℝ).IsHermitian :=
  isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix

/-- A nonzero adjacency matrix has negative least eigenvalue: otherwise it would
be positive semidefinite with trace zero. -/
theorem exists_negative_min (hne : G ≠ ⊥) :
    ∃ p : ℝ, 0 < p ∧ IsLeast (Set.range (adj_hermitian G).eigenvalues) (-p) := by
  obtain ⟨i, j, hij⟩ := ne_bot_iff_exists_adj.mp hne
  obtain ⟨k, _, hk⟩ := univ.exists_min_image (adj_hermitian G).eigenvalues
    ⟨i, mem_univ i⟩
  refine ⟨-(adj_hermitian G).eigenvalues k, neg_pos.mpr ?_, ?_⟩
  · by_contra! h
    have hp := (adj_hermitian G).posSemidef_iff_eigenvalues_nonneg.mpr
      fun l ↦ h.trans (hk l (mem_univ l))
    have hz := hp.trace_eq_zero_iff.mp (G.trace_adjMatrix ℝ)
    have he := congrArg (fun M : Matrix V V ℝ ↦ M i j) hz
    simp [hij] at he
  · rw [neg_neg]
    refine ⟨⟨k, rfl⟩, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact hk l (mem_univ _)

omit [DecidableRel G.Adj] in
/-- Principal axes, in exactly the rank dimension. We omit the vanishing eigenmodes. -/
theorem principal_axes {A : Matrix V V ℝ} (h : A.PosSemidef) :
    ∃ v : V → Fin A.rank → ℝ, ∀ i j, v i ⬝ᵥ v j = A i j := by
  let d := h.isHermitian.eigenvalues
  let U : Matrix V V ℝ := h.isHermitian.eigenvectorUnitary
  let e : {k // d k ≠ 0} ≃ Fin A.rank :=
    Fintype.equivFinOfCardEq h.isHermitian.rank_eq_card_non_zero_eigs.symm
  have ha : U * diagonal d * Uᴴ = A := by
    simpa [U, d, conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      h.isHermitian.spectral_theorem.symm
  refine ⟨fun i r ↦ U i (e.symm r).val * √(d (e.symm r).val), fun i j ↦ ?_⟩
  let f := fun k ↦ U i k * d k * U j k
  have hs : ∑ k : {k // ¬d k ≠ 0}, f k.val = 0 := by
    apply sum_eq_zero
    intro k _
    simp [f, not_ne_iff.mp k.property]
  have hsum : ∑ k : {k // d k ≠ 0}, f k.val = A i j := by
    have hs' := Fintype.sum_subtype_add_sum_subtype (fun k ↦ d k ≠ 0) f
    rw [hs, add_zero] at hs'
    refine hs'.trans ?_
    simpa only [f, Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial] using
      (Matrix.mul_apply (M := U * diagonal d) (N := Uᴴ) (i := i) (k := j)).symm.trans
        (congrArg (fun M ↦ M i j) ha)
  rw [← hsum, dotProduct, ← e.sum_comp]
  apply sum_congr rfl
  intro k _
  simp only [Equiv.symm_apply_apply, f]
  linear_combination U i k.val * U j k.val *
    Real.sq_sqrt (show 0 ≤ d k.val from h.eigenvalues_nonneg _)

omit [DecidableRel G.Adj] in
/-- Shift the eigenvalues so `I + A/p` is positive semidefinite. -/
theorem spectral_gram {A : Matrix V V ℝ} (hA : A.IsHermitian) {p : ℝ}
    (hp : 0 < p) (hl : ∀ i, -p ≤ hA.eigenvalues i) :
    ∃ v : V → Fin (1 + p⁻¹ • A).rank → ℝ, ∀ i j, v i ⬝ᵥ v j = (1 + p⁻¹ • A) i j := by
  apply principal_axes
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hd : (1 + p⁻¹ • diagonal hA.eigenvalues : Matrix V V ℝ).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_add]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ 1 + p⁻¹ * hA.eigenvalues i
    rw [← neg_le_iff_add_nonneg', ← div_eq_inv_mul, le_div_iff₀ hp, neg_one_mul]
    exact hl i
  have ha : U * diagonal hA.eigenvalues * Uᴴ = A := by
    simpa [U, conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem.symm
  have hu : U * Uᴴ = 1 := coe_mul_star_self hA.eigenvectorUnitary
  have he := hd.mul_mul_conjTranspose_same U
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hu,
    Matrix.mul_smul, Matrix.smul_mul, ha] at he
  exact he

/-- For any graph with an edge, choosing minus the least eigenvalue as `p` yields
an orthonormal representation. Zero eigenmodes are discarded. -/
theorem exists_spectral_vectors (hne : G ≠ ⊥) :
    ∃ p : ℝ, 0 < p ∧ IsLeast (Set.range (adj_hermitian G).eigenvalues) (-p) ∧
      ∃ v : V → Fin (1 + p⁻¹ • G.adjMatrix ℝ).rank → ℝ, ∀ i j, v i ⬝ᵥ v j =
        (if i = j then 1 else 0) + (if G.Adj i j then p⁻¹ else 0) := by
  obtain ⟨p, hp, hl⟩ := exists_negative_min G hne
  obtain ⟨v, hv⟩ := spectral_gram (adj_hermitian G) hp (fun i ↦ hl.2 ⟨i, rfl⟩)
  refine ⟨p, hp, hl, v, fun i j ↦ ?_⟩
  simp only [hv, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, adjMatrix_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- A regular graph gives constant angle with the uniform barycenter because the
row sums of `I + A/p` are all `1 + d/p`. -/
theorem regular_capacity_le {d : ℕ} (hreg : G.IsRegularOfDegree d) {p : ℝ} (hp : 0 < p)
    (hl : ∀ i, -p ≤ (adj_hermitian G).eigenvalues i) [Nonempty V] :
    capacity G ≤ Fintype.card V / (1 + d / p) := by
  obtain ⟨v, hv⟩ := spectral_gram (adj_hermitian G) hp hl
  have hrep : IsRepresentation G v ((1 + d / p) / Fintype.card V) := by
    constructor
    · intro i
      simp [hv]
    · intro i j hij h
      simp [hv, hij, h]
    · intro i
      have hsum : ∑ j, (G.adjMatrix ℝ) i j = d := by
        simp only [adjMatrix_apply, sum_boole, ← G.neighborFinset_eq_filter,
          card_neighborFinset_eq_degree, hreg i]
      simp only [barycenter, weights, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, ← mul_sum, card_univ, hv, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, sum_add_distrib, Fintype.sum_ite_eq, hsum, div_eq_inv_mul]
    · positivity
  simpa only [inv_div] using hrep.capacity_le

end Spectral

section Cycles

open Real

variable {m : ℕ}

/-- The frequencies of the Fourier modes of an `m`-cycle. -/
def frequency (k : Fin m) : ℝ := 2 * π * k.val / m

/-- A real Fourier mode centered at `j`. -/
def mode (k i j : Fin m) : ℝ :=
  cos (frequency k * i.val - frequency k * j.val)

/-- Summing the modes gives `m` times the identity matrix. -/
theorem sum_mode (i j : Fin m) :
    ∑ k, mode k i j = if i = j then (m : ℝ) else 0 := by
  by_cases hij : i = j
  · simp [mode, hij]
  rw [ite_eq_right hij]
  let t : ℝ := (i.val - (j.val : ℝ)) * π / m
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_le _ |>.trans_lt i.isLt
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < m := by exact_mod_cast j.isLt
  have hi₀ : (0 : ℝ) ≤ i.val := by positivity
  have hj₀ : (0 : ℝ) ≤ j.val := by positivity
  have hsin : sin t ≠ 0 := by
    rcases lt_or_gt_of_ne (show (i.val : ℝ) ≠ j.val by
      exact_mod_cast mt Fin.ext hij) with h | h
    · apply ne_of_lt
      apply sin_neg_of_neg_of_neg_pi_lt
      · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) pi_pos) hm
      · unfold t
        rw [lt_div_iff₀ hm]
        nlinarith [mul_pos (show (0 : ℝ) < i.val - (j.val : ℝ) + m by linarith) pi_pos]
    · apply ne_of_gt
      apply sin_pos_of_pos_of_lt_pi
      · exact div_pos (mul_pos (sub_pos.mpr h) pi_pos) hm
      · unfold t
        rw [div_lt_iff₀ hm]
        nlinarith [mul_pos (show (0 : ℝ) < m - (i.val - (j.val : ℝ)) by linarith) pi_pos]
  have hsum := sin_mul_sum_cos m (2 * t) 0
  have hmt : (m : ℝ) * (2 * t) / 2 = ((i.val : ℤ) - j.val : ℤ) * π := by
    unfold t
    push_cast
    field_simp
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), hmt, sin_int_mul_pi, zero_mul] at hsum
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  refine Eq.trans ?_ ((mul_eq_zero.mp hsum).resolve_left hsin)
  apply sum_congr rfl
  intro k _
  unfold mode frequency t
  congr 1
  ring

variable [NeZero m]

theorem cos_shift (k i : Fin m) (x : ℝ) :
    cos (frequency k * (i + 1).val + x) = cos (frequency k * i.val + frequency k + x) := by
  by_cases hi : i.val + 1 < m
  · rw [Fin.val_add_one_of_lt' hi, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hm : i.val + 1 = m := by omega
  have hw : (i + 1).val = 0 := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ n =>
      rw [Fin.val_add_one, ite_eq_left]
      exact Fin.ext (by simp; omega)
  rw [hw, Nat.cast_zero, ← cos_sub_nat_mul_two_pi (_ + _ + _) k.val]
  congr 1
  have h : (i.val : ℝ) + 1 = m := by exact_mod_cast hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have ha : frequency k * (i.val + 1 : ℝ) = k.val * (2 * π) := by
    rw [h, frequency, div_mul_cancel₀ _ hm']
    ring
  linear_combination -ha

/-- The eigenvalue equation at a vertex of the cycle. -/
theorem mode_neighbors (k i j : Fin m) :
    mode k (i + 1) j + mode k (i - 1) j = 2 * cos (frequency k) * mode k i j := by
  let x := frequency k * i.val - frequency k * j.val
  have h : mode k (i + 1) j = cos (x + frequency k) := by
    rw [mode, sub_eq_add_neg, cos_shift]
    unfold x
    congr 1
    ring
  have h' : mode k (i - 1) j = cos (x - frequency k) := by
    have hc := cos_shift k (i - 1) (-frequency k * j.val - frequency k)
    rw [sub_add_cancel] at hc
    unfold mode x
    convert hc.symm using 2 <;> ring
  rw [h, h', cos_add x _, cos_sub x _, show mode k i j = cos x from rfl]
  ring

/-- For `m ≥ 3` this is the action of the adjacency matrix of `Cₘ`. -/
def neighborSum (f : Fin m → ℝ) (i : Fin m) : ℝ := f (i + 1) + f (i - 1)

theorem dot_neighborSum (f g : Fin m → ℝ) :
    neighborSum f ⬝ᵥ g = f ⬝ᵥ neighborSum g := by
  simp only [neighborSum, dotProduct, add_mul, mul_add, sum_add_distrib]
  rw [add_comm]
  congr 1
  · simpa using (Equiv.subRight (1 : Fin m)).sum_comp (fun i ↦ f i * g (i + 1))
  · simpa using Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (fun i ↦ f i * g (i - 1))

/-- The list of eigenvalues is complete: for each `j`, the sum of the modes centered at `j`
recovers a multiple of the corresponding coordinate vector. -/
theorem neighborSum_eigenvalue_iff (r : ℝ) :
    (∃ f : Fin m → ℝ, f ≠ 0 ∧ neighborSum f = r • f) ↔
      ∃ k : Fin m, r = 2 * cos (frequency k) := by
  have he (k j : Fin m) :
      neighborSum (fun i ↦ mode k i j) = (2 * cos (frequency k)) • fun i ↦ mode k i j :=
    funext fun i ↦ mode_neighbors k i j
  constructor
  · rintro ⟨f, hf, hr⟩
    by_contra! h
    apply hf
    funext j
    have hz (k : Fin m) : f ⬝ᵥ (fun i ↦ mode k i j) = 0 := by
      have hh := dot_neighborSum f (fun i ↦ mode k i j)
      rw [hr, he, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hh
      exact (mul_eq_mul_right_iff.mp hh).resolve_left (h k)
    have hsum : ∑ k, f ⬝ᵥ (fun i ↦ mode k i j) = 0 := sum_eq_zero fun k _ ↦ hz k
    simp only [dotProduct] at hsum
    rw [sum_comm] at hsum
    simp only [← mul_sum, sum_mode, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (by exact_mod_cast NeZero.ne m)
  · rintro ⟨k, rfl⟩
    refine ⟨fun i ↦ mode k i 0, ?_, he k 0⟩
    intro hz
    simpa [mode] using congrFun hz 0

omit [NeZero m] in
theorem cos_frequency_lower (hm : Odd m) (k : Fin m) :
    -cos (π / m) ≤ cos (frequency k) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.zero_le _ |>.trans_lt k.isLt
  have ht := div_pos pi_pos hm'
  rw [← cos_pi_sub]
  obtain ⟨l, hl⟩ := hm
  by_cases hk : 2 * k.val < m
  · apply cos_le_cos_of_nonneg_of_le_pi (by unfold frequency; positivity) (by linarith)
    have h : (2 : ℝ) * k.val + 1 ≤ m := by exact_mod_cast hk
    unfold frequency
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h pi_pos.le]
  · have h : (m : ℝ) + 1 ≤ 2 * k.val := by
      exact_mod_cast (show m + 1 ≤ 2 * k.val by omega)
    have h' : (k.val : ℝ) < m := by exact_mod_cast k.isLt
    rw [← cos_two_pi_sub (frequency k)]
    apply cos_le_cos_of_nonneg_of_le_pi _ (by linarith)
    · unfold frequency
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h pi_pos.le]
    · unfold frequency
      field_simp
      nlinarith [mul_lt_mul_of_pos_right h' pi_pos]

theorem least_cycle_eigenvalue (hm : Odd m) :
    IsLeast {r : ℝ | ∃ f : Fin m → ℝ, f ≠ 0 ∧ neighborSum f = r • f}
      (-2 * cos (π / m)) := by
  constructor
  · apply (neighborSum_eigenvalue_iff _).mpr
    obtain ⟨l, hl⟩ := hm
    let k : Fin m := ⟨l, by omega⟩
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have h : (m : ℝ) = 2 * k.val + 1 := by exact_mod_cast hl
    have hk : frequency k = π - π / m := by
      unfold frequency
      field_simp
      linarith
    exact ⟨k, by rw [hk, cos_pi_sub]; ring⟩
  · intro r hr
    obtain ⟨k, rfl⟩ := (neighborSum_eigenvalue_iff _).mp hr
    linarith [cos_frequency_lower hm k]

open Matrix in
theorem cycleGraph_mulVec (hm : 3 ≤ m) (f : Fin m → ℝ) :
    (cycleGraph m).adjMatrix ℝ *ᵥ f = neighborSum f := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
  funext i
  have hd : i - 1 ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact ne_of_beq_false rfl
  rw [adjMatrix_mulVec_apply, cycleGraph_neighborFinset, sum_pair hd, add_comm]
  rfl

/-- Scaled eigenvalues of `I + A / (2c)`. -/
def modeWeight (c : ℝ) (k : Fin m) : ℝ := (1 + cos (frequency k) / c) / m

/-- Split the complex exponentials into cosine and sine coordinates. -/
def cycleVectors (c : ℝ) (i : Fin m) (x : Fin m × Bool) : ℝ :=
  √(modeWeight c x.1) *
    if x.2 then cos (frequency x.1 * i.val) else sin (frequency x.1 * i.val)

omit [NeZero m] in
theorem cycleVectors_dot_sum {c : ℝ} (hc : 0 < c)
    (hl : ∀ k : Fin m, -c ≤ cos (frequency k)) (i j : Fin m) :
    cycleVectors c i ⬝ᵥ cycleVectors c j = ∑ k, modeWeight c k * mode k i j := by
  rw [dotProduct, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  have hw : 0 ≤ modeWeight c k := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    rw [← neg_le_iff_add_nonneg', le_div_iff₀ hc, neg_one_mul]
    exact hl k
  rw [Fintype.sum_bool, mode, cos_sub]
  simp only [cycleVectors, ite_true, Bool.false_eq_true, ite_false]
  linear_combination (cos (frequency k * i.val) * cos (frequency k * j.val) +
    sin (frequency k * i.val) * sin (frequency k * j.val)) * Real.sq_sqrt hw

/-- The Gram matrix is exactly the identity plus a multiple of the adjacency matrix
for cycles of length at least three. -/
theorem cycleVectors_dot {c : ℝ} (hc : 0 < c)
    (hl : ∀ k : Fin m, -c ≤ cos (frequency k)) (i j : Fin m) :
    cycleVectors c i ⬝ᵥ cycleVectors c j =
      (if i = j then 1 else 0) +
        ((if i + 1 = j then 1 else 0) + (if i - 1 = j then 1 else 0)) / (2 * c) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h (k : Fin m) : modeWeight c k * mode k i j =
      (mode k i j + (mode k (i + 1) j + mode k (i - 1) j) / (2 * c)) / m := by
    rw [modeWeight, mode_neighbors]
    ring
  simp_rw [cycleVectors_dot_sum hc hl, h]
  rw [← sum_div, sum_add_distrib, ← sum_div, sum_add_distrib, sum_mode, sum_mode, sum_mode]
  split_ifs <;> field_simp <;> ring

/-- For any lower bound `-2c` on the eigenvalues, the scaled Fourier modes give a
representation with constant `(1 + 1/c)/m`. -/
theorem cycle_representation (hm : 3 ≤ m) {c : ℝ} (hc : 0 < c)
    (hl : ∀ k : Fin m, -c ≤ cos (frequency k)) :
    IsRepresentation (cycleGraph m) (cycleVectors c) ((1 + c⁻¹) / m) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
  constructor
  · intro i
    have hu : (1 : Fin (l + 3)) ≠ 0 := by exact ne_of_beq_false rfl
    simp [cycleVectors_dot hc hl, hu]
  · intro i j hne h
    have hn : j ∉ (cycleGraph (l + 3)).neighborFinset i := by simpa using h
    rw [cycleGraph_neighborFinset, mem_insert, mem_singleton, not_or] at hn
    simp [cycleVectors_dot hc hl, Ne.symm hn.1, Ne.symm hn.2, hne]
  · intro i
    simp only [barycenter, weights, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, ← mul_sum, card_univ, Fintype.card_fin, cycleVectors_dot hc hl,
      sum_add_distrib, ← sum_div, Fintype.sum_ite_eq]
    ring
  · positivity

omit [NeZero m] in
/-- Shannon's upper bound for cycles. We handle the triangle separately because
it has a clique of size three. -/
theorem capacity_cycleGraph_le (hm : 3 ≤ m) : capacity (cycleGraph m) ≤ (m : ℝ) / 2 := by
  rcases hm.eq_or_lt with rfl | hl
  · have h := (cycle_representation (le_refl 3) zero_lt_one
      (fun _ ↦ neg_one_le_cos _)).capacity_le
    norm_num [inv_div] at h ⊢
    exact h
  · simpa only [inv_div] using (cliqueValue_cycleGraph hl).capacity_le

omit [NeZero m] in
/-- The sharper bound (9) for odd cycles. It also applies to the triangle. -/
theorem capacity_odd_cycleGraph_le (hm : 3 ≤ m) (ho : Odd m) :
    capacity (cycleGraph m) ≤ m / (1 + (cos (π / m))⁻¹) := by
  let : NeZero m := ⟨by omega⟩
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < cos (π / m) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · have hp := div_pos pi_pos (show (0 : ℝ) < m by linarith)
      linarith [pi_pos]
    · exact div_lt_div_of_pos_left pi_pos (by norm_num) hm'
  rw [← inv_div]
  exact (cycle_representation hm hc (cos_frequency_lower ho)).capacity_le

omit [NeZero m] in
/-- Taking alternate vertices is optimal for one use of a cycle channel. -/
theorem indepNum_cycleGraph (hm : 3 ≤ m) : (cycleGraph m).indepNum = m / 2 := by
  apply le_antisymm
  · have h := (indepNum_le_capacity _).trans (capacity_cycleGraph_le hm)
    rw [le_div_iff₀ (by norm_num)] at h
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by exact_mod_cast h)
  let f : Fin (m / 2) → Fin m := fun i ↦ ⟨2 * i.val, by omega⟩
  have hsep (i j : Fin (m / 2)) : (f i - f j).val ≠ 1 := by
    have h := Fin.intCast_val_sub_eq_sub_add_ite (f i) (f j)
    have hi : (f i).val = 2 * i.val := rfl
    have hj : (f j).val = 2 * j.val := rfl
    split at h <;> omega
  have hinj : Function.Injective f := by
    intro i j h
    have : 2 * i.val = 2 * j.val := congrArg Fin.val h
    omega
  have hs : (cycleGraph m).IsIndepSet (univ.image f : Finset (Fin m)) := by
    intro x hx y hy _
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [cycleGraph_adj', not_or]
    exact ⟨hsep i j, hsep j i⟩
  simpa [card_image_of_injective _ hinj] using hs.card_le_indepNum

omit [NeZero m] in
/-- For even cycles, longer blocks cannot improve the rate. -/
theorem capacity_even_cycleGraph (hm : 3 ≤ m) (he : Even m) :
    capacity (cycleGraph m) = m / (2 : ℝ) := by
  refine le_antisymm (capacity_cycleGraph_le hm) ?_
  have h := indepNum_le_capacity (cycleGraph m)
  rw [indepNum_cycleGraph hm, Nat.cast_div (even_iff_two_dvd.mp he) (by norm_num)] at h
  simpa using h

theorem capacity_cycleGraph_three : capacity (cycleGraph 3) = 1 := by
  apply le_antisymm
  · have h := capacity_odd_cycleGraph_le (le_refl 3) (by decide)
    norm_num [cos_pi_div_three] at h
    exact h
  · have h := indepNum_le_capacity (cycleGraph 3)
    norm_num [indepNum_cycleGraph (le_refl 3)] at h
    exact h

end Cycles

open Real

/-- The information rate per symbol is the logarithm of the block's geometric rate. -/
theorem information_rate {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : n ≠ 0) :
    logb 2 ((confusionPower G n).indepNum : ℝ) / n =
      logb 2 (((confusionPower G n).indepNum : ℝ) ^ (n : ℝ)⁻¹) := by
  rcases Nat.eq_zero_or_pos (confusionPower G n).indepNum with h | h
  · simp [h, Real.zero_rpow (by positivity : (n : ℝ)⁻¹ ≠ 0), logb]
  rw [logb_rpow_eq_mul_logb_of_pos (by exact_mod_cast h), div_eq_mul_inv, mul_comm]

/-- On the pentagon a pair of symbols achieves a strictly higher bit rate than
a single symbol, because there are five codewords where four would break even. -/
theorem pentagon_bit_rates :
    logb 2 ((cycleGraph 5).indepNum : ℝ) = 1 ∧
    logb 2 ((confusionPower (cycleGraph 5) 2).indepNum : ℝ) / 2 = logb 2 5 / 2 ∧
    1 < logb 2 5 / 2 := by
  rw [indepNum_cycleGraph (by decide : 3 ≤ 5), indepNum_square_cycleGraph_five]
  have h : logb 2 2 = 1 := logb_self_eq_one (by norm_num)
  have hc := logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2 ^ 2) (by norm_num : (2 : ℝ) ^ 2 < 5)
  rw [logb_pow, h] at hc
  norm_num at hc
  norm_num [h]
  linarith

/-!
## An explicit code for the heptagon

The lower bound in the margin of p. 299 uses the construction of Mathew and
Östergård, *New Lower Bounds for the Shannon Capacity of Odd Cycles*,
[Appendix](https://arxiv.org/abs/1504.01472). Reflecting the fourth coordinate
changes the generator to (0, 1, 1, 2, 1). We sort the resulting representatives
and omit the trailing zero. The last coordinate restricts any possible collision
to three relative shifts, so we can verify separation one orbit at a time.
-/

namespace Heptagon

private abbrev Rep := Fin 7 × Fin 7 × Fin 7 × Fin 7

private def reps : List Rep :=
  [ (0, 0, 2, 5), (0, 0, 6, 1), (0, 2, 1, 5), (0, 3, 3, 5), (0, 3, 6, 2),
    (0, 5, 2, 6), (0, 5, 6, 1), (1, 0, 5, 3), (1, 1, 1, 1), (1, 1, 4, 5),
    (1, 2, 4, 3), (1, 3, 0, 0), (1, 5, 3, 4), (1, 5, 5, 4), (1, 6, 1, 1),
    (2, 0, 2, 6), (2, 1, 0, 3), (2, 3, 2, 0), (2, 3, 3, 5), (2, 3, 6, 3),
    (2, 5, 2, 6), (2, 5, 6, 2), (3, 1, 1, 1), (3, 1, 4, 6), (3, 3, 0, 1),
    (3, 4, 5, 5), (3, 6, 1, 2), (3, 6, 5, 5), (4, 0, 0, 4), (4, 0, 3, 2),
    (4, 2, 3, 1), (4, 2, 6, 4), (4, 4, 2, 1), (4, 4, 4, 1), (4, 5, 0, 5),
    (4, 6, 4, 0), (5, 1, 2, 4), (5, 1, 5, 0), (5, 3, 1, 4), (5, 3, 5, 6),
    (5, 5, 1, 3), (5, 6, 6, 0), (6, 0, 1, 0), (6, 0, 5, 3), (6, 2, 0, 0),
    (6, 2, 4, 2), (6, 4, 0, 6), (6, 4, 3, 3), (6, 5, 5, 3), (6, 6, 3, 3)]

private def word (p : Rep × Fin 7) : Fin 5 → Fin 7 :=
  let (a, b, c, d) := p.1
  let t := p.2
  ![a, b + t, c + t, d + (t + t), t]

/-- A difference of zero or one step around the heptagon. -/
private def near (a : Fin 7) : Bool := decide (a.val % 6 ≤ 1)

private def collision (r s : Rep) (t : Fin 7) : Bool :=
  near (r.1 - s.1) && near (r.2.1 - s.2.1 + t) && near (r.2.2.1 - s.2.2.1 + t) &&
    near (r.2.2.2 - s.2.2.2 + (t + t))

private def checkPair (r s : Rep) : Bool :=
  (!collision r s 0 || decide (r = s)) && !collision r s 1 && !collision r s 6

set_option maxHeartbeats 4000000 in
private theorem certificate : reps.all (fun r ↦ reps.all (checkPair r)) = true := by
  decide +kernel

private theorem distinct : reps.Nodup := by decide +kernel

private lemma near_iff (a b : Fin 7) :
    near (a - b) = true ↔ a = b ∨ (cycleGraph 7).Adj a b := by
  revert a b
  decide

private lemma shifts : ∀ a : Fin 7, near a = true → a = 0 ∨ a = 1 ∨ a = 6 := by
  decide

private lemma separated {rs : List Rep} (test : rs.all (fun r ↦ rs.all (checkPair r)) = true)
    {p q : Rep × Fin 7} (hp : p.1 ∈ rs) (hq : q.1 ∈ rs)
    (h : ∀ i, word p i = word q i ∨ (cycleGraph 7).Adj (word p i) (word q i)) :
    p = q := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp test _ hp) _ hq
  have hn (i : Fin 5) := (near_iff _ _).mpr (h i)
  have ht : near (p.2 - q.2) = true := hn 4
  have he : collision p.1 q.1 (p.2 - q.2) = true := by
    simp only [collision, Bool.and_eq_true]
    refine ⟨⟨⟨hn 0, ?_⟩, ?_⟩, ?_⟩
    · rw [sub_add_sub_comm]
      exact hn 1
    · rw [sub_add_sub_comm]
      exact hn 2
    · rw [sub_add_sub_comm p.2 q.2, sub_add_sub_comm]
      exact hn 3
  rcases shifts _ ht with ht | ht | ht <;> rw [ht] at he <;> simp [checkPair, he] at hc
  exact Prod.ext hc.1.1 (sub_eq_zero.mp ht)

private theorem packing (rs : List Rep) (nodup : rs.Nodup)
    (test : rs.all (fun r ↦ rs.all (checkPair r)) = true) :
    rs.length * 7 ≤ (confusionPower (cycleGraph 7) 5).indepNum := by
  let D := rs.toFinset ×ˢ (univ : Finset (Fin 7))
  have mem {p : Rep × Fin 7} (hp : p ∈ D) : p.1 ∈ rs :=
    List.mem_toFinset.mp (mem_product.mp hp).1
  have hinj : Set.InjOn word D := by
    intro p hp q hq he
    exact separated test (mem hp) (mem hq) (fun i ↦ Or.inl (congrFun he i))
  have hs : (confusionPower (cycleGraph 7) 5).IsIndepSet (D.image word) := by
    intro x hx y hy hne h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    exact hne (congrArg word (separated test (mem hp) (mem hq) h.2))
  have hc := hs.card_le_indepNum
  rw [card_image_of_injOn hinj, card_product, List.toFinset_card_of_nodup nodup,
    card_univ, Fintype.card_fin] at hc
  exact hc

/-- Fifty disjoint orbits of size seven in the fifth strong power. -/
theorem heptagon_code : 350 ≤ (confusionPower (cycleGraph 7) 5).indepNum :=
  packing reps distinct certificate

/-- The lower bound quoted on page 299. -/
theorem heptagon_lower_bound : (350 : ℝ) ^ (5 : ℝ)⁻¹ ≤ capacity (cycleGraph 7) := by
  simpa using le_capacity_of_le_indepNum (by decide : 5 ≠ 0) heptagon_code

/-- The strict decimal estimate in the book, expressed with exact rationals. -/
theorem heptagon_decimal : (32271 : ℝ) / 10000 < capacity (cycleGraph 7) := by
  apply lt_of_lt_of_le _ heptagon_lower_bound
  have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ (32271 / 10000 : ℝ) ^ 5)
    (by norm_num : (32271 / 10000 : ℝ) ^ 5 < 350) (by norm_num : (0 : ℝ) < (5 : ℝ)⁻¹)
  have he : ((32271 / 10000 : ℝ) ^ 5) ^ (5 : ℝ)⁻¹ = (32271 / 10000 : ℝ) := by
    simpa using Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 32271 / 10000)
      (by decide : 5 ≠ 0)
  rwa [he] at h

/-- Certify the rounding in the upper bound without floating-point computations. -/
theorem heptagon_decimal_upper : capacity (cycleGraph 7) < (33177 : ℝ) / 10000 := by
  let c := cos (π / 7)
  have hc : 0 < c := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [pi_pos]
  have hpoly : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 := by
    have e : cos (2 * (2 * (π / 7))) = -cos (3 * (π / 7)) := by
      rw [← cos_pi_sub]
      congr 1
      ring
    rw [cos_two_mul, cos_two_mul, cos_three_mul] at e
    apply (mul_eq_zero.mp (show (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 by
      unfold c
      linear_combination e)).resolve_left (by positivity)
  have hlt : c < 90098 / 100000 := by
    by_contra! h
    have hd := sub_nonneg.mpr h
    linarith only [hpoly, hd, sq_nonneg (c - 90098 / 100000), pow_nonneg hd 3]
  have hu := capacity_odd_cycleGraph_le (by decide : 3 ≤ 7) (by decide)
  norm_num only [Nat.cast_ofNat] at hu
  refine lt_of_le_of_lt hu ?_
  change (7 : ℝ) / (1 + c⁻¹) < 33177 / 10000
  rw [div_lt_iff₀ (by positivity)]
  field_simp
  linarith

end Heptagon
end chapter42

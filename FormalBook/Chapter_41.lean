/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import FormalBook.Ch41.Induction
public import FormalBook.Ch41.MotzkinStraus
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turán's graph theorem

The first two proofs use induction on the vertex and clique bounds. The third
proof shifts weights onto a clique. The fourth proof averages a clique over all vertex orders and
applies Cauchy–Schwarz. The last two results use Mathlib's formalization of the
fifth proof by vertex duplication.
-/

@[expose] public section

namespace chapter41

open SimpleGraph Finset

variable {V : Type*} [Fintype V]

/-- A numbering of the vertices, with the first vertex ranked zero. -/
abbrev Orderings (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

private abbrev FirstIn (s : Finset V) (x : V) (π : Orderings V) : Prop :=
  ∀ y ∈ s, π x ≤ π y

open Classical in
private lemma first_count [DecidableEq V] (s : Finset V) {x : V} (hx : x ∈ s) :
    (∑ π : Orderings V, if FirstIn s x π then (1 : ℚ) else 0) =
      Fintype.card (Orderings V) / (#s : ℚ) := by
  classical
  have swap_mem {y : V} (hy : y ∈ s) {z : V} (hz : z ∈ s) : Equiv.swap x y z ∈ s := by
    by_cases h : z = x
    · simpa [h] using hy
    by_cases h' : z = y
    · simpa [h'] using hx
    rwa [Equiv.swap_apply_of_ne_of_ne h h']
  have same (y : V) (hy : y ∈ s) :
      (∑ π : Orderings V, if FirstIn s y π then (1 : ℚ) else 0) =
        ∑ π : Orderings V, if FirstIn s x π then (1 : ℚ) else 0 := by
    let e : Orderings V ≃ Orderings V := (Equiv.swap x y).equivCongr (Equiv.refl _)
    rw [← e.sum_comp (fun π ↦ if FirstIn s x π then (1 : ℚ) else 0)]
    refine sum_congr rfl fun π _ ↦ ?_
    have h : FirstIn s x (e π) ↔ FirstIn s y π := by
      change (∀ z ∈ s, π (Equiv.swap x y x) ≤ π (Equiv.swap x y z)) ↔ _
      rw [Equiv.swap_apply_left]
      constructor
      · intro H z hz
        simpa using H _ (swap_mem hy hz)
      · exact fun H z hz ↦ H _ (swap_mem hy hz)
    simp only [h]
  have one (π : Orderings V) : (∑ y ∈ s, if FirstIn s y π then (1 : ℚ) else 0) = 1 := by
    obtain ⟨y, hy, hm⟩ := s.exists_min_image π ⟨x, hx⟩
    rw [sum_eq_single_of_mem y hy]
    · exact ite_eq_left hm
    · intro z hz hne
      exact ite_eq_right fun h ↦ hne (π.injective (le_antisymm (h _ hy) (hm _ hz)))
  rw [eq_div_iff (by exact_mod_cast (card_pos.mpr ⟨x, hx⟩).ne'), mul_comm]
  rw [← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ y ∈ s, ∑ π : Orderings V, if FirstIn s y π then (1 : ℚ) else 0 :=
      sum_congr rfl fun y hy ↦ (same y hy).symm
    _ = _ := by rw [sum_comm]; simp [one]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Alon and Spencer's claim. A vertex is taken when it comes before every
non-neighbor. The vertices taken in any one ordering form a clique. -/
theorem sum_inv_le_cliqueNum :
    ∑ v, (1 : ℚ) / (Fintype.card V - (G.degree v : ℚ)) ≤ G.cliqueNum := by
  classical
  let S := fun v ↦ (G.neighborFinset v)ᶜ
  have hS (v w : V) : w ∈ S v ↔ ¬G.Adj v w := by simp [S]
  have hπ (π : Orderings V) :
      (∑ v, if FirstIn (S v) v π then (1 : ℚ) else 0) ≤ G.cliqueNum := by
    rw [sum_boole]
    suffices h : G.IsClique (↑({v | FirstIn (S v) v π} : Finset V) : Set V) by
      exact_mod_cast h.card_le_cliqueNum
    intro v hv w hw hne
    have hv' := (mem_filter.mp hv).2
    have hw' := (mem_filter.mp hw).2
    by_contra hn
    exact hne (π.injective (le_antisymm (hv' _ ((hS v w).mpr hn))
      (hw' _ ((hS w v).mpr fun h ↦ hn h.symm))))
  have havg := sum_le_sum (s := univ) (fun π _ ↦ hπ π)
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul] at havg
  let : Nonempty (Orderings V) := ⟨Fintype.equivFin V⟩
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < Fintype.card (Orderings V) by positivity)
  rw [mul_sum]
  refine le_trans (sum_le_sum fun v _ ↦ le_of_eq ?_) havg
  rw [first_count (S v) ((hS v v).mpr (G.loopless.irrefl v)), ← mul_div_assoc, mul_one]
  simp [S, Finset.card_compl, Nat.cast_sub (degree_lt_card_verts (G := G) v).le]

/-- Inequality (2), after summing the degrees. -/
theorem cliqueNum_bound :
    (Fintype.card V : ℚ) ^ 2 ≤
      G.cliqueNum * ((Fintype.card V : ℚ) ^ 2 - 2 * #G.edgeFinset) := by
  let d := fun v ↦ (Fintype.card V : ℚ) - G.degree v
  have hd (v : V) (_ : v ∈ (univ : Finset V)) : 0 < d v :=
    sub_pos.mpr (by exact_mod_cast degree_lt_card_verts (G := G) v)
  have he : (∑ v, d v) = (Fintype.card V : ℚ) ^ 2 - 2 * #G.edgeFinset := by
    simp [d, sum_sub_distrib, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, sq]
  rw [← he]
  have hcs := sq_sum_div_le_sum_sq_div univ (fun _ ↦ (1 : ℚ)) hd
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow] at hcs
  cases isEmpty_or_nonempty V with
  | inl h => simp
  | inr h =>
    exact (div_le_iff₀ (sum_pos hd univ_nonempty)).mp
      (hcs.trans (sum_inv_le_cliqueNum G))

/-- Theorem (1), with `p = r + 1` and the denominators cleared. -/
theorem turan {r : ℕ} (hr : 0 < r) (hG : G.CliqueFree (r + 1)) :
    2 * r * #G.edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 := by
  have hc : G.cliqueNum ≤ r := by
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    exact Nat.le_of_not_gt fun h ↦ hs.not_cliqueFree (hG.mono h)
  have ha := cliqueNum_bound G
  have hn : (0 : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 - 2 * #G.edgeFinset := by
    have h : 2 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
      rw [← G.sum_degrees_eq_twice_card_edges, sq]
      simpa using sum_le_sum (s := univ) (fun v _ ↦ (degree_lt_card_verts (G := G) v).le)
    exact sub_nonneg.mpr (by exact_mod_cast h)
  have hb := ha.trans (mul_le_mul_of_nonneg_right
    (show (G.cliqueNum : ℚ) ≤ r by exact_mod_cast hc) hn)
  have ht : 2 * (r : ℚ) * #G.edgeFinset ≤ ((r - 1 : ℕ) : ℚ) * Fintype.card V ^ 2 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
    linarith
  exact_mod_cast ht

/-- The forbidden triple in the fifth proof, via Mathlib's duplication argument. -/
theorem no_triple {r : ℕ} (h : G.IsTuranMaximal r) {u v w : V}
    (huv : ¬G.Adj u v) (huw : ¬G.Adj u w) : ¬G.Adj v w :=
  h.not_adj_trans (fun hvu ↦ huv hvu.symm) huw

/-- Equality in the sharp, integral edge bound characterizes the balanced graph. -/
theorem extremal_iff {r : ℕ} (hG : G.CliqueFree (r + 1)) :
    #G.edgeFinset = turanNumber (Fintype.card V) r ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  constructor
  · intro h
    exact IsTuranMaximal.nonempty_iso_turanGraph (G := G) (r := r)
      ⟨hG, fun _ _ h' ↦ h'.card_edgeFinset_le.trans_eq h.symm⟩
  · rintro ⟨e⟩
    exact e.card_edgeFinset_eq

end chapter41

/-
Copyright (c) 2026 FormalBook contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

@[expose] public section

/-!
# The Borsuk–Ulam Theorem via Ky Fan's and Tucker's Combinatorial Lemmas

This file proves the Borsuk–Ulam theorem in arbitrary dimension `d : ℕ`:
for any continuous map `f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)`
on the unit sphere `Metric.sphere 0 1`, there exists `x ∈ Metric.sphere 0 1` with `f x = f (-x)`.

The proof proceeds in three self-contained layers:
1. A finite parity lemma for positive-alternating facets of a labeled simplex.
2. Ky Fan's lemma on the reflected Kuhn triangulation of the `ℓ¹`-sphere of radius `m + 1`
   in `ℤ^{d+1}`, proved by induction on `d` via an explicit fixed-point-free involution on
   interior facets of the upper hemisphere, yielding Tucker's lemma as a pigeonhole corollary.
3. Compactness and uniform continuity on the `ℓ¹`-unit sphere, deducing Borsuk–Ulam.
-/

namespace chapter43.borsukUlam

open scoped BigOperators Classical
open Finset

/-! ## Part 1: Alternating-sign parity on a single simplex -/

/-- A Boolean sign sequence of length `n` is positive-alternating if its entries follow
`true, false, true, ...`. -/
private def isPosAltBool {n : ℕ} (s : Fin n → Bool) : Prop :=
  ∀ i : Fin n, s i = decide (Even i.1)

/-- A Boolean sign sequence of length `n` is negative-alternating if its entries follow
`false, true, false, ...`. -/
private def isNegAltBool {n : ℕ} (s : Fin n → Bool) : Prop :=
  ∀ i : Fin n, s i = decide (Odd i.1)

private lemma not_even_succ_iff (n : ℕ) : Even (n + 1) ↔ ¬ Even n :=
  Nat.even_add_one

private lemma odd_iff_not_even (n : ℕ) : Odd n ↔ ¬ Even n :=
  ⟨fun ⟨k, hk⟩ ⟨m, hm⟩ => by omega,
   fun h => by rw [Nat.even_iff] at h; exact ⟨n / 2, by omega⟩⟩

private lemma isPosAltBool_or_isNegAltBool_of_adj_ne {d : ℕ} (s : Fin (d + 1) → Bool)
    (h : ∀ i : Fin d, s i.castSucc ≠ s i.succ) :
    isPosAltBool s ∨ isNegAltBool s := by
  have step : ∀ k : ℕ, (hk : k < d + 1) →
      s ⟨k, hk⟩ = if Even k then s 0 else !s 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hne := h ⟨k, by omega⟩
      have hprev := ih (by omega)
      change s ⟨k, by omega⟩ ≠ s ⟨k + 1, hk⟩ at hne
      rw [hprev] at hne
      by_cases he : Even k
      · have he1 : ¬ Even (k + 1) := by rw [not_even_succ_iff]; exact not_not.mpr he
        simp only [he, he1, ↓reduceIte] at hne ⊢
        cases hs0 : s 0 <;> cases hsk : s ⟨k + 1, hk⟩ <;> simp_all
      · have he1 : Even (k + 1) := (not_even_succ_iff k).mpr he
        simp only [he, he1, ↓reduceIte] at hne ⊢
        cases hs0 : s 0 <;> cases hsk : s ⟨k + 1, hk⟩ <;> simp_all
  cases hs0 : s 0
  · right
    intro i
    have hi := step i.1 i.2
    rw [hs0] at hi
    by_cases he : Even i.1
    · have ho : ¬ Odd i.1 := by rwa [odd_iff_not_even, not_not]
      simpa [he, ho] using hi
    · have ho : Odd i.1 := (odd_iff_not_even i.1).mpr he
      simpa [he, ho] using hi
  · left
    intro i
    have hi := step i.1 i.2
    rw [hs0] at hi
    by_cases he : Even i.1 <;> simpa [he] using hi

private lemma odd_card_posAlt_succAbove (d : ℕ) (s : Fin (d + 1) → Bool) :
    Odd (Finset.univ.filter (fun k : Fin (d + 1) =>
      isPosAltBool (fun i : Fin d => s (k.succAbove i)))).card ↔
    isPosAltBool s ∨ isNegAltBool s := by
  let F : Finset (Fin (d + 1)) :=
    Finset.univ.filter (fun k => isPosAltBool (fun i : Fin d => s (k.succAbove i)))
  change Odd F.card ↔ isPosAltBool s ∨ isNegAltBool s
  by_cases hadj : ∃ i : Fin d, s i.castSucc = s i.succ
  · obtain ⟨i₀, hi₀⟩ := hadj
    have hnot : ¬ (isPosAltBool s ∨ isNegAltBool s) := by
      rintro (hp | hn)
      · have h1 := hp i₀.castSucc
        have h2 := hp i₀.succ
        rw [hi₀] at h1
        have hdec : decide (Even i₀.1) = decide (Even (i₀.1 + 1)) := h1.symm.trans h2
        have hev : Even i₀.1 ↔ Even (i₀.1 + 1) := by simpa using hdec
        rw [not_even_succ_iff] at hev
        tauto
      · have h1 := hn i₀.castSucc
        have h2 := hn i₀.succ
        rw [hi₀] at h1
        have hdec : decide (Odd i₀.1) = decide (Odd (i₀.1 + 1)) := h1.symm.trans h2
        have hodd : Odd i₀.1 ↔ Odd (i₀.1 + 1) := by simpa using hdec
        rw [odd_iff_not_even, odd_iff_not_even, not_even_succ_iff] at hodd
        tauto
    have hsub : F ⊆ {i₀.castSucc, i₀.succ} := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      have hk' : isPosAltBool (fun i : Fin d => s (k.succAbove i)) :=
        (Finset.mem_filter.mp hk).2
      have hne1 : k.1 ≠ i₀.1 := fun h => hne.1 (Fin.ext h)
      have hne2 : k.1 ≠ i₀.1 + 1 := fun h => hne.2 (Fin.ext h)
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · let j₁ : Fin d := ⟨i₀.1 - 1, by omega⟩
        let j₂ : Fin d := i₀
        have hj1 : k.succAbove j₁ = i₀.castSucc := by
          rw [Fin.succAbove_of_le_castSucc]
          · ext; simp [j₁]; omega
          · exact Fin.le_iff_val_le_val.mpr (by simp [j₁]; omega)
        have hj2 : k.succAbove j₂ = i₀.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp [j₂]; omega))
        have e1 : s (k.succAbove j₁) = decide (Even j₁.1) := hk' j₁
        have e2 : s (k.succAbove j₂) = decide (Even j₂.1) := hk' j₂
        rw [hj1, hi₀] at e1; rw [hj2] at e2
        have hdec : decide (Even (i₀.1 - 1)) = decide (Even i₀.1) := e1.symm.trans e2
        have hev : Even (i₀.1 - 1) ↔ Even i₀.1 := by simpa [j₁] using hdec
        have hsub1 : (i₀.1 - 1) + 1 = i₀.1 := by omega
        rw [← hsub1, not_even_succ_iff] at hev
        tauto
      · let j₁ : Fin d := i₀
        let j₂ : Fin d := ⟨i₀.1 + 1, by omega⟩
        have hj1 : k.succAbove j₁ = i₀.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [j₁]; omega))
        have hj2 : k.succAbove j₂ = i₀.succ := by
          rw [Fin.succAbove_of_castSucc_lt]
          · ext; simp [j₂]
          · exact Fin.lt_def.mpr (by simp [j₂]; omega)
        have e1 : s (k.succAbove j₁) = decide (Even j₁.1) := hk' j₁
        have e2 : s (k.succAbove j₂) = decide (Even j₂.1) := hk' j₂
        rw [hj1, hi₀] at e1; rw [hj2] at e2
        have hdec : decide (Even i₀.1) = decide (Even (i₀.1 + 1)) := e1.symm.trans e2
        have hev : Even i₀.1 ↔ Even (i₀.1 + 1) := by simpa [j₁, j₂] using hdec
        rw [not_even_succ_iff] at hev
        tauto
    have hiff : i₀.castSucc ∈ F ↔ i₀.succ ∈ F := by
      have hfun : ∀ r : Fin d, s (i₀.castSucc.succAbove r) = s (i₀.succ.succAbove r) := by
        intro r
        rcases lt_trichotomy r.1 i₀.1 with hlt | heq | hgt
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hlt)),
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))]
        · have hr : r = i₀ := Fin.ext heq
          subst hr
          rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
            Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
          exact hi₀.symm
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp; omega)),
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp; omega))]
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, isPosAltBool]
      constructor <;> intro h r <;> [rw [← hfun r]; rw [hfun r]] <;> exact h r
    have hne : i₀.castSucc ≠ i₀.succ := by
      intro h; have := congr_arg Fin.val h; simp at this
    have heven : Even F.card := by
      by_cases hmem : i₀.castSucc ∈ F
      · have hFeq : F = {i₀.castSucc, i₀.succ} := by
          ext k; constructor
          · exact fun hk => hsub hk
          · intro hk
            rw [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact hmem
            · exact hiff.mp hmem
        rw [hFeq, Finset.card_pair hne]
        exact ⟨1, rfl⟩
      · have hFeq : F = ∅ := by
          ext k; simp only [Finset.notMem_empty, iff_false]
          intro hk
          have := hsub hk
          rw [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact hmem hk
          · exact hmem (hiff.mpr hk)
        rw [hFeq, Finset.card_empty]
        exact ⟨0, rfl⟩
    simp [hnot, odd_iff_not_even, heven]
  · push Not at hadj
    have hor := isPosAltBool_or_isNegAltBool_of_adj_ne s hadj
    suffices hodd : Odd F.card by simp [hor, hodd]
    rcases hor with hp | hn
    · have hFeq : F = {Fin.last d} := by
        ext k
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hne
          have hlt : k.1 < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2)
            (fun h => hne (Fin.ext h))
          let i : Fin d := ⟨k.1, hlt⟩
          have hki : k.succAbove i = i.succ := by
            have hk_eq : k = i.castSucc := Fin.ext rfl
            rw [hk_eq, Fin.succAbove_castSucc_self]
          have e1 : s (k.succAbove i) = decide (Even i.1) := hk i
          rw [hki, hp i.succ] at e1
          have hev : Even (k.1 + 1) ↔ Even k.1 := by simpa [i] using e1
          rw [not_even_succ_iff] at hev
          tauto
        · rintro rfl i
          change s ((Fin.last d).succAbove i) = decide (Even i.1)
          rw [Fin.succAbove_last, hp i.castSucc]
          rfl
      rw [hFeq, Finset.card_singleton]
      exact ⟨0, rfl⟩
    · have hFeq : F = {0} := by
        ext k
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hne
          have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          have hdpos : 0 < d := by omega
          let i : Fin d := ⟨0, hdpos⟩
          have hki : k.succAbove i = 0 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [i] using hkpos))]
            ext; rfl
          have e1 : s (k.succAbove i) = decide (Even i.1) := hk i
          rw [hki, hn 0] at e1
          simp [i] at e1
        · rintro rfl i
          change s ((0 : Fin (d + 1)).succAbove i) = decide (Even i.1)
          rw [Fin.succAbove_zero, hn i.succ]
          simp only [Fin.val_succ, odd_iff_not_even, not_even_succ_iff, not_not]
      rw [hFeq, Finset.card_singleton]
      exact ⟨0, rfl⟩

/-- A finite set `S ⊆ ℤ` of size `n` is positive-alternating if all its elements are nonzero,
have distinct absolute values, and their signs alternate starting with `+` when sorted by
increasing absolute value. -/
private def isPosAltSet (n : ℕ) (S : Finset ℤ) : Prop :=
  S.card = n ∧ (∀ x ∈ S, x ≠ 0) ∧
  (∀ x ∈ S, ∀ y ∈ S, x.natAbs = y.natAbs → x = y) ∧
  (∀ x ∈ S, (0 < x) ↔ Even (S.filter (fun y => y.natAbs < x.natAbs)).card)

/-- A finite set `S ⊆ ℤ` of size `n` is negative-alternating if its negation `-S` is
positive-alternating. -/
private def isNegAltSet (n : ℕ) (S : Finset ℤ) : Prop :=
  isPosAltSet n (S.image (-·))

private lemma isPosAltSet_image_neg {n : ℕ} {S : Finset ℤ} :
    isPosAltSet n (S.image (-·)) ↔ isNegAltSet n S := Iff.rfl

private lemma isNegAltSet_iff {n : ℕ} {S : Finset ℤ} :
    isNegAltSet n S ↔
      S.card = n ∧ (∀ x ∈ S, x ≠ 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, x.natAbs = y.natAbs → x = y) ∧
      (∀ x ∈ S, (0 < x) ↔ Odd (S.filter (fun y => y.natAbs < x.natAbs)).card) := by
  unfold isNegAltSet isPosAltSet
  have hinj : Function.Injective (Neg.neg : ℤ → ℤ) := neg_injective
  rw [Finset.card_image_of_injective S hinj]
  constructor
  · rintro ⟨hcard, hnz, habs, halt⟩
    refine ⟨hcard, ?_, ?_, ?_⟩
    · intro x hx
      have := hnz (-x) (Finset.mem_image_of_mem _ hx); omega
    · intro x hx y hy hxy
      have := habs (-x) (Finset.mem_image_of_mem _ hx) (-y) (Finset.mem_image_of_mem _ hy)
        (by simpa using hxy)
      omega
    · intro x hx
      have h1 := halt (-x) (Finset.mem_image_of_mem _ hx)
      have hflt : ((S.image (-·)).filter (fun y => y.natAbs < (-x).natAbs)).card =
          (S.filter (fun y => y.natAbs < x.natAbs)).card := by
        rw [Finset.filter_image]
        simpa [Int.natAbs_neg] using Finset.card_image_of_injective _ hinj
      rw [hflt] at h1
      have hx0 : x ≠ 0 := by
        have := hnz (-x) (Finset.mem_image_of_mem _ hx); omega
      rw [odd_iff_not_even, ← h1]
      constructor <;> intro h <;> omega
  · rintro ⟨hcard, hnz, habs, halt⟩
    refine ⟨hcard, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have := hnz x hx; omega
    · intro y₁ hy₁ y₂ hy₂ h12
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
      have := habs x₁ hx₁ x₂ hx₂ (by simpa using h12)
      rw [this]
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hflt : ((S.image (-·)).filter (fun z => z.natAbs < (-x).natAbs)).card =
          (S.filter (fun z => z.natAbs < x.natAbs)).card := by
        rw [Finset.filter_image]
        simpa [Int.natAbs_neg] using Finset.card_image_of_injective _ hinj
      rw [hflt]
      have h1 := halt x hx
      have hx0 := hnz x hx
      rw [odd_iff_not_even] at h1
      have hneg_iff : (0 < -x) ↔ ¬ (0 < x) := by constructor <;> intro h <;> omega
      rw [hneg_iff, h1, not_not]

private lemma not_isPosAltSet_and_isNegAltSet {d : ℕ} {S : Finset ℤ}
    (hp : isPosAltSet (d + 1) S) (hn : isNegAltSet (d + 1) S) : False := by
  rw [isNegAltSet_iff] at hn
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hp.1]; omega)
  obtain ⟨x, hx⟩ := hne
  have h1 := (hp.2.2.2 x hx).symm.trans (hn.2.2.2 x hx)
  rw [odd_iff_not_even] at h1
  tauto

private lemma isPosAltSet_of_strictMono_natAbs {n : ℕ} (a : Fin n → ℤ)
    (hnz : ∀ i, a i ≠ 0) (hmono : StrictMono (fun i => (a i).natAbs)) :
    isPosAltSet n (Finset.univ.image a) ↔ isPosAltBool (fun i => decide (0 < a i)) := by
  have hinj_abs : Function.Injective (fun i => (a i).natAbs) := hmono.injective
  have hinj : Function.Injective a := fun i j h => hinj_abs (congr_arg Int.natAbs h)
  have hcard : (Finset.univ.image a).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hrank : ∀ i : Fin n,
      ((Finset.univ.image a).filter (fun y => y.natAbs < (a i).natAbs)).card = i.1 := by
    intro i
    have hfilt : (Finset.univ.image a).filter (fun y => y.natAbs < (a i).natAbs) =
        (Finset.univ.filter (fun j : Fin n => j < i)).image a := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hlt⟩
        exact ⟨j, hmono.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hlt, rfl⟩
        exact ⟨⟨j, rfl⟩, hmono hlt⟩
    rw [hfilt, Finset.card_image_of_injective _ hinj]
    have hset : (Finset.univ.filter (fun j : Fin n => j < i)) = Finset.Iio i := by
      ext j; simp
    rw [hset, Fin.card_Iio]
  unfold isPosAltSet isPosAltBool
  constructor
  · intro h i
    have hi := h.2.2.2 (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hrank i] at hi
    exact decide_eq_decide.mpr hi
  · intro h
    refine ⟨hcard, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hnz i
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hinj_abs hxy]
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hrank i]
      exact decide_eq_decide.mp (h i)

private lemma isNegAltSet_of_strictMono_natAbs {n : ℕ} (a : Fin n → ℤ)
    (hnz : ∀ i, a i ≠ 0) (hmono : StrictMono (fun i => (a i).natAbs)) :
    isNegAltSet n (Finset.univ.image a) ↔ isNegAltBool (fun i => decide (0 < a i)) := by
  have h1 := isPosAltSet_of_strictMono_natAbs (fun i => -a i)
    (fun i => neg_ne_zero.mpr (hnz i)) (by simpa [Int.natAbs_neg] using hmono)
  have himg : (Finset.univ.image (fun i => -a i)) = (Finset.univ.image a).image (-·) := by
    ext y; simp
  rw [himg] at h1
  rw [← isPosAltSet_image_neg, h1]
  unfold isPosAltBool isNegAltBool
  constructor <;> intro h i
  · have hi := h i
    have hni := hnz i
    by_cases hpos : 0 < a i
    · have hneg : ¬ 0 < -a i := by omega
      simp only [hneg, decide_false] at hi
      have he : ¬ Even i.1 := by simpa using hi.symm
      have ho : Odd i.1 := (odd_iff_not_even i.1).mpr he
      simp [hpos, ho]
    · have hneg : 0 < -a i := by omega
      simp only [hneg, decide_true] at hi
      have he : Even i.1 := by simpa using hi.symm
      have ho : ¬ Odd i.1 := by rw [odd_iff_not_even, not_not]; exact he
      simp [hpos, ho]
  · have hi := h i
    have hni := hnz i
    by_cases hpos : 0 < a i
    · have ho : Odd i.1 := by simpa [hpos] using hi
      have he : ¬ Even i.1 := (odd_iff_not_even i.1).mp ho
      simp only [decide_eq_false_iff_not, he, decide_false]
      omega
    · have ho : ¬ Odd i.1 := by simpa [hpos] using hi
      have he : Even i.1 := by rwa [odd_iff_not_even, not_not] at ho
      simp only [decide_eq_true_eq, he, decide_true]
      omega

private lemma image_erase_eq_image_succAbove {d : ℕ} {α : Type*} [DecidableEq α]
    (g : Fin (d + 1) → α) (j : Fin (d + 1)) :
    (Finset.univ.erase j).image g = Finset.univ.image (fun i : Fin d => g (j.succAbove i)) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hr
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨j.succAbove i, Fin.succAbove_ne j i, rfl⟩

private lemma odd_card_posAlt_facets (d : ℕ) (f : Fin (d + 1) → ℤ)
    (hnz : ∀ r, f r ≠ 0) (hnc : ∀ r q, f r + f q ≠ 0) :
    Odd (Finset.univ.filter (fun j : Fin (d + 1) =>
      isPosAltSet d ((Finset.univ.erase j).image f))).card ↔
    isPosAltSet (d + 1) (Finset.univ.image f) ∨
    isNegAltSet (d + 1) (Finset.univ.image f) := by
  let F : Finset (Fin (d + 1)) :=
    Finset.univ.filter (fun j => isPosAltSet d ((Finset.univ.erase j).image f))
  change Odd F.card ↔ _
  by_cases hinj : Function.Injective f
  · have hinj_abs : Function.Injective (fun r => (f r).natAbs) := by
      intro r q hrq
      rcases Int.natAbs_eq_natAbs_iff.mp hrq with h | h
      · exact hinj h
      · exfalso; exact hnc r q (by omega)
    let A : Finset ℕ := Finset.univ.image (fun r => (f r).natAbs)
    have hAcard : A.card = d + 1 := by
      rw [Finset.card_image_of_injective _ hinj_abs, Finset.card_univ, Fintype.card_fin]
    let emb : Fin (d + 1) ↪o ℕ := A.orderEmbOfFin hAcard
    have hex : ∀ k : Fin (d + 1), ∃ r : Fin (d + 1), (f r).natAbs = emb k := by
      intro k
      have hk : emb k ∈ A := A.orderEmbOfFin_mem hAcard k
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hk
      exact ⟨r, hr⟩
    let eFun : Fin (d + 1) → Fin (d + 1) := fun k => (hex k).choose
    have heFun_spec : ∀ k, (f (eFun k)).natAbs = emb k := fun k => (hex k).choose_spec
    have heFun_inj : Function.Injective eFun := by
      intro k₁ k₂ h
      apply emb.injective
      rw [← heFun_spec k₁, ← heFun_spec k₂, h]
    let e : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective eFun
      ((Finite.injective_iff_bijective).mp heFun_inj)
    have hmono : StrictMono (fun k => (f (e k)).natAbs) := by
      intro k₁ k₂ hlt
      show (f (eFun k₁)).natAbs < (f (eFun k₂)).natAbs
      rw [heFun_spec k₁, heFun_spec k₂]
      exact emb.strictMono hlt
    have himg_eq : Finset.univ.image f = Finset.univ.image (fun k => f (e k)) := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ => ⟨e.symm r, by simp [hr]⟩, fun ⟨k, hk⟩ => ⟨e k, hk⟩⟩
    have hF_card : F.card = (Finset.univ.filter (fun k : Fin (d + 1) =>
        isPosAltBool (fun i : Fin d => decide (0 < f (e (k.succAbove i)))))).card := by
      refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
      · intro j hj
        have hj' : isPosAltSet d ((Finset.univ.erase j).image f) := (Finset.mem_filter.mp hj).2
        have hset : (Finset.univ.erase j).image f =
            Finset.univ.image (fun i : Fin d => f (e ((e.symm j).succAbove i))) := by
          rw [← image_erase_eq_image_succAbove (fun k => f (e k)) (e.symm j)]
          ext y
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨r, hr, rfl⟩
            exact ⟨e.symm r, fun h => hr (e.symm.injective h), by simp⟩
          · rintro ⟨k, hk, rfl⟩
            exact ⟨e k, fun h => hk (by rw [← h]; exact (e.symm_apply_apply k).symm), rfl⟩
        rw [hset] at hj'
        have hmono_k : StrictMono (fun i : Fin d => (f (e ((e.symm j).succAbove i))).natAbs) :=
          hmono.comp (Fin.strictMono_succAbove (e.symm j))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (isPosAltSet_of_strictMono_natAbs _ (fun i => hnz _) hmono_k).mp hj'
      · intro j₁ _ j₂ _ h; exact e.symm.injective h
      · intro k hk
        refine ⟨e k, ?_, e.symm_apply_apply k⟩
        have hk' := (Finset.mem_filter.mp hk).2
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        have hset : (Finset.univ.erase (e k)).image f =
            Finset.univ.image (fun i : Fin d => f (e (k.succAbove i))) := by
          rw [← image_erase_eq_image_succAbove (fun r => f (e r)) k]
          ext y
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨r, hr, rfl⟩
            exact ⟨e.symm r, fun h => hr (by rw [← h]; simp), by simp⟩
          · rintro ⟨r, hr, rfl⟩
            exact ⟨e r, fun h => hr (e.injective h), rfl⟩
        rw [hset]
        have hmono_k : StrictMono (fun i : Fin d => (f (e (k.succAbove i))).natAbs) :=
          hmono.comp (Fin.strictMono_succAbove k)
        exact (isPosAltSet_of_strictMono_natAbs _ (fun i => hnz _) hmono_k).mpr hk'
    rw [hF_card, himg_eq,
      isPosAltSet_of_strictMono_natAbs _ (fun k => hnz _) hmono,
      isNegAltSet_of_strictMono_natAbs _ (fun k => hnz _) hmono]
    exact odd_card_posAlt_succAbove d (fun k => decide (0 < f (e k)))
  · have hcard_lt : (Finset.univ.image f).card < d + 1 := by
      have h1 : (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin (d + 1))).card :=
        Finset.card_image_le
      have hne : (Finset.univ.image f).card ≠ d + 1 := by
        intro heq
        apply hinj
        have h2 : Set.InjOn f (Finset.univ : Finset (Fin (d + 1))) :=
          Finset.injOn_of_card_image_eq (by simpa using heq)
        exact fun r q h => h2 (Finset.mem_coe.mpr (Finset.mem_univ r))
          (Finset.mem_coe.mpr (Finset.mem_univ q)) h
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hnot : ¬ (isPosAltSet (d + 1) (Finset.univ.image f) ∨
        isNegAltSet (d + 1) (Finset.univ.image f)) := by
      rintro (hp | hn)
      · have := hp.1; omega
      · rw [isNegAltSet_iff] at hn; have := hn.1; omega
    suffices heven : Even F.card by simp [hnot, odd_iff_not_even, heven]
    by_cases hlt_d : (Finset.univ.image f).card < d
    · have hFeq : F = ∅ := by
        ext j
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hpos
        have hle : ((Finset.univ.erase j).image f).card ≤ (Finset.univ.image f).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset j _))
        have := hpos.1
        omega
      rw [hFeq, Finset.card_empty]
      exact ⟨0, rfl⟩
    · have hcard_eq : (Finset.univ.image f).card = d := by omega
      have hex_pair : ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧ f j₁ = f j₂ := by
        by_contra hall
        push Not at hall
        exact hinj (fun r q h => by_contra fun hne => hall r q hne h)
      obtain ⟨j₁, j₂, hjne, hfeq⟩ := hex_pair
      have herase_eq : ∀ j ∈ ({j₁, j₂} : Finset (Fin (d + 1))),
          (Finset.univ.erase j).image f = Finset.univ.image f := by
        intro j hj
        ext y
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
        · rintro ⟨r, rfl⟩
          by_cases hr : r = j
          · subst hr
            rw [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact ⟨j₂, hjne.symm, hfeq.symm⟩
            · exact ⟨j₁, hjne, hfeq⟩
          · exact ⟨r, hr, rfl⟩
      have hnot_mem : ∀ j : Fin (d + 1), j ≠ j₁ → j ≠ j₂ → j ∉ F := by
        intro j h1 h2 hjF
        have hjpos := (Finset.mem_filter.mp hjF).2
        have hcard_j : ((Finset.univ.erase j).image f).card = d := hjpos.1
        have hsub_img : (Finset.univ.erase j).image f ⊆ Finset.univ.image f :=
          Finset.image_subset_image (Finset.erase_subset j _)
        have himg_j : (Finset.univ.erase j).image f = Finset.univ.image f :=
          Finset.eq_of_subset_of_card_le hsub_img (by omega)
        have hfj_mem : f j ∈ (Finset.univ.erase j).image f := by
          rw [himg_j]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hfj_mem
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        let U : Finset (Fin (d + 1)) := (Finset.univ.erase j₁).erase j
        have hU_img : U.image f = Finset.univ.image f := by
          ext y
          simp only [U, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
          · rintro ⟨r, rfl⟩
            by_cases hr1 : r = j₁
            · subst hr1
              exact ⟨j₂, ⟨h2.symm, hjne.symm⟩, hfeq.symm⟩
            · by_cases hr2 : r = j
              · subst hr2
                by_cases hk1 : k = j₁
                · subst hk1
                  exact ⟨j₂, ⟨h2.symm, hjne.symm⟩, by rw [← hfeq, hfk]⟩
                · exact ⟨k, ⟨hkj, hk1⟩, hfk⟩
              · exact ⟨r, ⟨hr2, hr1⟩, rfl⟩
        have hU_card : U.card = d - 1 := by
          have hj_in : j ∈ Finset.univ.erase j₁ :=
            Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j⟩
          rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ j₁),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hle : (U.image f).card ≤ U.card := Finset.card_image_le
        rw [hU_img, hcard_eq, hU_card] at hle
        have hd_pos : 0 < d := by
          have : 0 < (Finset.univ.image f).card :=
            Finset.card_pos.mpr ⟨f j₁, Finset.mem_image_of_mem _ (Finset.mem_univ j₁)⟩
          omega
        omega
      by_cases hT : isPosAltSet d (Finset.univ.image f)
      · have hFeq : F = {j₁, j₂} := by
          ext j
          rw [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hjF
            by_contra hne
            push Not at hne
            exact hnot_mem j hne.1 hne.2 hjF
          · rintro (hj1 | hj2)
            · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hj1]
              rw [herase_eq j₁ (by simp)]
              exact hT
            · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hj2]
              rw [herase_eq j₂ (by simp)]
              exact hT
        rw [hFeq, Finset.card_pair hjne]
        exact ⟨1, rfl⟩
      · have hFeq : F = ∅ := by
          ext j
          simp only [Finset.notMem_empty, iff_false]
          intro hjF
          by_cases h1 : j = j₁
          · have hmem := (Finset.mem_filter.mp hjF).2
            rw [h1, herase_eq j₁ (by simp)] at hmem
            exact hT hmem
          · by_cases h2 : j = j₂
            · have hmem := (Finset.mem_filter.mp hjF).2
              rw [h2, herase_eq j₂ (by simp)] at hmem
              exact hT hmem
            · exact hnot_mem j h1 h2 hjF
        rw [hFeq, Finset.card_empty]
        exact ⟨0, rfl⟩

/-! ## Part 2: Reflected Kuhn triangulation of the `ℓ¹`-sphere -/

/-- A `d`-simplex of the reflected Kuhn triangulation of the `ℓ¹`-sphere of radius `m + 1`
in `ℤ^{d + 1}`. -/
@[ext]
private structure CrossSimplex (d m : ℕ) where
  /-- Orthant sign vector (`true` means `+1`, `false` means `-1`). -/
  sign : Fin (d + 1) → Bool
  /-- Nondecreasing cumulative base coordinates in `{0, ..., m}`. -/
  base : Fin d → Fin (m + 1)
  /-- Order in which coordinates increment across the simplex. -/
  perm : Equiv.Perm (Fin d)
  /-- Base coordinates are nondecreasing. -/
  base_mono : ∀ (i : ℕ) (hi : i + 1 < d),
    (base ⟨i, by omega⟩).1 ≤ (base ⟨i + 1, hi⟩).1
  /-- Equal adjacent base coordinates increment the larger index first. -/
  tie_order : ∀ (i : ℕ) (hi : i + 1 < d),
    base ⟨i, by omega⟩ = base ⟨i + 1, hi⟩ →
    (perm.symm ⟨i + 1, hi⟩).1 < (perm.symm ⟨i, by omega⟩).1

private def crossSimplexEquiv (d m : ℕ) :
    CrossSimplex d m ≃
      { t : (Fin (d + 1) → Bool) × (Fin d → Fin (m + 1)) × Equiv.Perm (Fin d) //
        (∀ (i : ℕ) (hi : i + 1 < d), (t.2.1 ⟨i, by omega⟩).1 ≤ (t.2.1 ⟨i + 1, hi⟩).1) ∧
        (∀ (i : ℕ) (hi : i + 1 < d),
          t.2.1 ⟨i, by omega⟩ = t.2.1 ⟨i + 1, hi⟩ →
          (t.2.2.symm ⟨i + 1, hi⟩).1 < (t.2.2.symm ⟨i, by omega⟩).1) } where
  toFun σ := ⟨(σ.sign, σ.base, σ.perm), ⟨σ.base_mono, σ.tie_order⟩⟩
  invFun t := ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2⟩
  left_inv σ := by cases σ; rfl
  right_inv t := by rcases t with ⟨⟨_, _, _⟩, _, _⟩; rfl

private noncomputable instance instFintypeCrossSimplex (d m : ℕ) : Fintype (CrossSimplex d m) :=
  Fintype.ofEquiv _ (crossSimplexEquiv d m).symm

/-- Antipodal negation on `CrossSimplex d m`. -/
private def CrossSimplex.neg {d m : ℕ} (σ : CrossSimplex d m) : CrossSimplex d m where
  sign i := !σ.sign i
  base := σ.base
  perm := σ.perm
  base_mono := σ.base_mono
  tie_order := σ.tie_order

private lemma CrossSimplex.neg_neg {d m : ℕ} (σ : CrossSimplex d m) : σ.neg.neg = σ := by
  ext i <;> simp [CrossSimplex.neg]

/-- Padded cumulative coordinate vector `Y_r : Fin (d + 2) → ℕ` for vertex `r` of `σ`. -/
private def CrossSimplex.cumul {d m : ℕ} (σ : CrossSimplex d m)
    (r : Fin (d + 1)) (k : Fin (d + 2)) : ℕ :=
  if hk0 : k.1 = 0 then 0
  else if hkd : k.1 ≤ d then
    (σ.base ⟨k.1 - 1, by omega⟩).1 +
      if (σ.perm.symm ⟨k.1 - 1, by omega⟩).1 < r.1 then 1 else 0
  else m + 1

private lemma CrossSimplex.cumul_zero {d m : ℕ} (σ : CrossSimplex d m) (r : Fin (d + 1)) :
    σ.cumul r ⟨0, by omega⟩ = 0 := by
  simp [CrossSimplex.cumul]

private lemma CrossSimplex.cumul_last {d m : ℕ} (σ : CrossSimplex d m) (r : Fin (d + 1)) :
    σ.cumul r ⟨d + 1, by omega⟩ = m + 1 := by
  simp [CrossSimplex.cumul]

private lemma CrossSimplex.cumul_mid {d m : ℕ} (σ : CrossSimplex d m) (r : Fin (d + 1))
    (k : ℕ) (hk0 : 0 < k) (hkd : k ≤ d) :
    σ.cumul r ⟨k, by omega⟩ =
      (σ.base ⟨k - 1, by omega⟩).1 +
        if (σ.perm.symm ⟨k - 1, by omega⟩).1 < r.1 then 1 else 0 := by
  unfold CrossSimplex.cumul
  have hne : k ≠ 0 := by omega
  simp [hne, hkd]

private lemma CrossSimplex.cumul_mono {d m : ℕ} (σ : CrossSimplex d m) (r : Fin (d + 1))
    (i : ℕ) (hi : i < d + 1) :
    σ.cumul r ⟨i, by omega⟩ ≤ σ.cumul r ⟨i + 1, by omega⟩ := by
  by_cases hi0 : i = 0
  · subst hi0; rw [σ.cumul_zero]; exact Nat.zero_le _
  · by_cases hid : i < d
    · rw [σ.cumul_mid r i (by omega) (by omega), σ.cumul_mid r (i + 1) (by omega) (by omega)]
      have hidx : (⟨i - 1 + 1, by omega⟩ : Fin d) = ⟨i, hid⟩ := by ext; simp; omega
      have hle := σ.base_mono (i - 1) (by omega)
      rw [hidx] at hle
      have hsub : i + 1 - 1 = i := by omega
      simp only [hsub]
      by_cases heq : (σ.base ⟨i - 1, by omega⟩).1 = (σ.base ⟨i, hid⟩).1
      · have htie := σ.tie_order (i - 1) (by omega) (Fin.ext (by simpa [hidx] using heq))
        rw [hidx] at htie
        split_ifs <;> omega
      · split_ifs <;> omega
    · have hieq : i = d := by omega
      subst i
      rw [σ.cumul_mid r d (by omega) le_rfl, σ.cumul_last r]
      have hlt := (σ.base ⟨d - 1, by omega⟩).isLt
      split_ifs <;> omega

/-- Unsigned `ℓ¹`-sphere vertex coordinates of vertex `r` of `σ`. -/
private def CrossSimplex.absVertex {d m : ℕ} (σ : CrossSimplex d m)
    (r : Fin (d + 1)) (i : Fin (d + 1)) : ℕ :=
  σ.cumul r ⟨i.1 + 1, by omega⟩ - σ.cumul r ⟨i.1, by omega⟩

/-- Signed `ℓ¹`-sphere vertex in `ℤ^{d + 1}` of vertex `r` of `σ`. -/
private def CrossSimplex.vertex {d m : ℕ} (σ : CrossSimplex d m)
    (r : Fin (d + 1)) (i : Fin (d + 1)) : ℤ :=
  if σ.sign i then (σ.absVertex r i : ℤ) else -(σ.absVertex r i : ℤ)

private lemma sum_nat_sub_telescope {n : ℕ} (f : Fin (n + 1) → ℕ)
    (hmono : ∀ (i : ℕ) (hi : i < n), f ⟨i, by omega⟩ ≤ f ⟨i + 1, by omega⟩) :
    ∑ i : Fin n, (f ⟨i.1 + 1, by omega⟩ - f ⟨i.1, by omega⟩) =
      f ⟨n, by omega⟩ - f ⟨0, by omega⟩ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i => f i.castSucc) (fun i hi => hmono i (by omega))
    have hlast := hmono k (by omega)
    have h0k : f ⟨0, by omega⟩ ≤ f ⟨k, by omega⟩ := by
      have : ∀ t : ℕ, (ht : t ≤ k) → f ⟨0, by omega⟩ ≤ f ⟨t, by omega⟩ := by
        intro t
        induction t with
        | zero => intro _; exact le_rfl
        | succ t iht => intro ht; exact le_trans (iht (by omega)) (hmono t (by omega))
      exact this k le_rfl
    have hprev' : ∑ x : Fin k, (f ⟨x.1 + 1, by omega⟩ - f ⟨x.1, by omega⟩) =
        f ⟨k, by omega⟩ - f ⟨0, by omega⟩ := hprev
    change (∑ x : Fin k, (f ⟨x.1 + 1, by omega⟩ - f ⟨x.1, by omega⟩)) +
        (f ⟨k + 1, by omega⟩ - f ⟨k, by omega⟩) = f ⟨k + 1, by omega⟩ - f ⟨0, by omega⟩
    rw [hprev']
    omega

private lemma CrossSimplex.sum_absVertex {d m : ℕ} (σ : CrossSimplex d m) (r : Fin (d + 1)) :
    ∑ i : Fin (d + 1), σ.absVertex r i = m + 1 := by
  have h := sum_nat_sub_telescope (σ.cumul r) (σ.cumul_mono r)
  rw [σ.cumul_last, σ.cumul_zero, Nat.sub_zero] at h
  exact h

private lemma CrossSimplex.sum_natAbs_vertex {d m : ℕ} (σ : CrossSimplex d m) (r : Fin (d + 1)) :
    ∑ i : Fin (d + 1), (σ.vertex r i).natAbs = m + 1 := by
  have hterm : ∀ i : Fin (d + 1), (σ.vertex r i).natAbs = σ.absVertex r i := by
    intro i; unfold CrossSimplex.vertex; split_ifs <;> simp
  simp_rw [hterm]
  exact σ.sum_absVertex r

private lemma CrossSimplex.vertex_neg {d m : ℕ} (σ : CrossSimplex d m) (r : Fin (d + 1)) :
    σ.neg.vertex r = -σ.vertex r := by
  ext i
  change (if !σ.sign i then (σ.absVertex r i : ℤ) else -(σ.absVertex r i : ℤ)) =
    -(if σ.sign i then (σ.absVertex r i : ℤ) else -(σ.absVertex r i : ℤ))
  cases σ.sign i <;> simp

private lemma CrossSimplex.cumul_diff_le_one {d m : ℕ} (σ : CrossSimplex d m)
    (r q : Fin (d + 1)) (k : Fin (d + 2)) :
    |(σ.cumul r k : ℤ) - (σ.cumul q k : ℤ)| ≤ 1 := by
  by_cases hk0 : k.1 = 0
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hkeq, σ.cumul_zero, σ.cumul_zero]; simp
  · by_cases hkd : k.1 ≤ d
    · have hkeq : k = ⟨k.1, k.2⟩ := rfl
      rw [hkeq, σ.cumul_mid r k.1 (by omega) hkd, σ.cumul_mid q k.1 (by omega) hkd]
      rw [abs_le]
      split_ifs <;> push_cast <;> constructor <;> omega
    · have hkeq : k = ⟨d + 1, by omega⟩ := Fin.ext (show k.1 = d + 1 by have := k.isLt; omega)
      rw [hkeq, σ.cumul_last, σ.cumul_last]; simp

private lemma CrossSimplex.abs_vertex_sub_le_two {d m : ℕ} (σ : CrossSimplex d m)
    (r q i : Fin (d + 1)) :
    |(σ.vertex r i : ℝ) - (σ.vertex q i : ℝ)| ≤ 2 := by
  have h1 := abs_le.mp (σ.cumul_diff_le_one r q ⟨i.1 + 1, by omega⟩)
  have h2 := abs_le.mp (σ.cumul_diff_le_one r q ⟨i.1, by omega⟩)
  have hm1 := σ.cumul_mono r i.1 i.2
  have hm2 := σ.cumul_mono q i.1 i.2
  have hz_abs : |(σ.absVertex r i : ℤ) - (σ.absVertex q i : ℤ)| ≤ 2 := by
    unfold CrossSimplex.absVertex
    have heq1 : ((σ.cumul r ⟨i.1 + 1, by omega⟩ - σ.cumul r ⟨i.1, by omega⟩ : ℕ) : ℤ) =
        (σ.cumul r ⟨i.1 + 1, by omega⟩ : ℤ) - (σ.cumul r ⟨i.1, by omega⟩ : ℤ) :=
      Nat.cast_sub hm1
    have heq2 : ((σ.cumul q ⟨i.1 + 1, by omega⟩ - σ.cumul q ⟨i.1, by omega⟩ : ℕ) : ℤ) =
        (σ.cumul q ⟨i.1 + 1, by omega⟩ : ℤ) - (σ.cumul q ⟨i.1, by omega⟩ : ℤ) :=
      Nat.cast_sub hm2
    rw [heq1, heq2, abs_le]
    constructor <;> omega
  have hz : |σ.vertex r i - σ.vertex q i| ≤ 2 := by
    unfold CrossSimplex.vertex
    cases σ.sign i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hneg : -((σ.absVertex r i : ℤ)) - -((σ.absVertex q i : ℤ)) =
          -((σ.absVertex r i : ℤ) - (σ.absVertex q i : ℤ)) := by ring
      rw [hneg, abs_neg]
      exact hz_abs
    · simp only [↓reduceIte]; exact hz_abs
  have hr : ((|σ.vertex r i - σ.vertex q i| : ℤ) : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hz
  simpa [Int.cast_abs, Int.cast_sub] using hr

/-! ## Part 3: Upper-hemisphere facet involution and boundary bijection -/

/-- A `(d + 1)`-simplex in the upper hemisphere (`sign (Fin.last (d + 1)) = true`). -/
private abbrev UpperSimplex (d m : ℕ) :=
  { σ : CrossSimplex (d + 1) m // σ.sign (Fin.last (d + 1)) = true }

/-- A facet of an upper-hemisphere `(d + 1)`-simplex, specified by `(σ, j)` omitting vertex `j`. -/
private abbrev UpperFacet (d m : ℕ) := UpperSimplex d m × Fin (d + 2)

/-- Cyclic shift on `Fin (d + 1)`: `0 ↦ 1 ↦ ... ↦ d ↦ 0`. -/
private def rotLeft (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun k := if h : k.1 + 1 < d + 1 then ⟨k.1 + 1, h⟩ else 0
  invFun k := if h : k.1 = 0 then Fin.last d else ⟨k.1 - 1, by omega⟩
  left_inv k := by
    dsimp only
    by_cases h : k.1 + 1 < d + 1
    · rw [dite_eq_left h]
      have hne : (⟨k.1 + 1, h⟩ : Fin (d + 1)).1 ≠ 0 := by simp
      rw [dite_eq_right hne]; ext; simp
    · rw [dite_eq_right h]
      rw [dite_eq_left (Fin.val_zero _)]; ext; simp; omega
  right_inv k := by
    dsimp only
    by_cases h : k.1 = 0
    · rw [dite_eq_left h]
      have hne : ¬ (Fin.last d).1 + 1 < d + 1 := by simp
      rw [dite_eq_right hne]; ext; simp [h]
    · rw [dite_eq_right h]
      have hlt : (⟨k.1 - 1, by omega⟩ : Fin (d + 1)).1 + 1 < d + 1 := by simp; omega
      rw [dite_eq_left hlt]; ext; simp; omega

/-- Boundary predicate for facets of the upper hemisphere (those lying on the equator `x_{d+1}=0`).
-/
private def isBoundary {d m : ℕ} (p : UpperFacet d m) : Bool :=
  decide (p.2.1 = 0 ∧ p.1.1.perm 0 = Fin.last d ∧ p.1.1.base (Fin.last d) = Fin.last m)

/-- Extend a permutation of `Fin d` to `Fin (d + 1)` sending `0 ↦ last d` and `k + 1 ↦ π k`. -/
private def liftPerm {d : ℕ} (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun k := if h : k.1 = 0 then Fin.last d else (π ⟨k.1 - 1, by omega⟩).castSucc
  invFun p := if h : p.1 = d then 0 else (π.symm ⟨p.1, by omega⟩).succ
  left_inv k := by
    dsimp only
    by_cases h : k.1 = 0
    · rw [dite_eq_left h]
      rw [dite_eq_left (Fin.val_last d)]; ext; simp [h]
    · rw [dite_eq_right h]
      have hne : ((π ⟨k.1 - 1, by omega⟩).castSucc).1 ≠ d := by
        simp; exact Nat.ne_of_lt (π ⟨k.1 - 1, by omega⟩).isLt
      rw [dite_eq_right hne]; ext; simp; omega
  right_inv p := by
    dsimp only
    by_cases h : p.1 = d
    · rw [dite_eq_left h]
      rw [dite_eq_left (Fin.val_zero _)]; ext; simp [h]
    · rw [dite_eq_right h]
      have hne : ((π.symm ⟨p.1, by omega⟩).succ).1 ≠ 0 := by simp
      rw [dite_eq_right hne]; ext; simp

/-- Restrict a permutation of `Fin (d + 1)` with `π 0 = last d` to `Fin d`. -/
private def dropPerm {d : ℕ} (π : Equiv.Perm (Fin (d + 1)))
    (h0 : π 0 = Fin.last d) : Equiv.Perm (Fin d) where
  toFun k := ⟨(π k.succ).1, by
    have hne : π k.succ ≠ Fin.last d := by
      rw [← h0]; intro h; have := π.injective h
      have := congr_arg Fin.val this; simp at this
    have hlt := (π k.succ).isLt
    have : (π k.succ).1 ≠ d := fun h => hne (Fin.ext h)
    omega⟩
  invFun p := ⟨(π.symm p.castSucc).1 - 1, by
    have hne : π.symm p.castSucc ≠ 0 := by
      intro h
      have h1 := congr_arg π h
      rw [Equiv.apply_symm_apply, h0] at h1
      have := congr_arg Fin.val h1; simp at this; omega
    have hpos : 0 < (π.symm p.castSucc).1 :=
      Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
    have hlt := (π.symm p.castSucc).isLt
    omega⟩
  left_inv k := by
    ext; dsimp
    have hcast : (⟨(π k.succ).1, (π k.succ).isLt⟩ : Fin (d + 1)) = π k.succ := Fin.ext rfl
    change (π.symm ⟨(π k.succ).1, _⟩).1 - 1 = k.1
    rw [hcast, Equiv.symm_apply_apply]; simp
  right_inv p := by
    ext; dsimp
    have hne : π.symm p.castSucc ≠ 0 := by
      intro h
      have h1 := congr_arg π h
      rw [Equiv.apply_symm_apply, h0] at h1
      have := congr_arg Fin.val h1; simp at this; omega
    have hpos : 0 < (π.symm p.castSucc).1 :=
      Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
    have hlt' : (π.symm p.castSucc).1 - 1 < d := by
      have := (π.symm p.castSucc).isLt; omega
    have hsucc : (⟨(π.symm p.castSucc).1 - 1, hlt'⟩ : Fin d).succ = π.symm p.castSucc := by
      ext; simp; omega
    change (π (⟨(π.symm p.castSucc).1 - 1, hlt'⟩ : Fin d).succ).1 = p.1
    rw [hsucc, Equiv.apply_symm_apply]; rfl

/-- Embed a `d`-simplex of the equator into a `(d + 1)`-simplex of the upper hemisphere. -/
private def boundarySimplex {d m : ℕ} (τ : CrossSimplex d m) : CrossSimplex (d + 1) m where
  sign := Fin.snoc τ.sign true
  base := Fin.snoc τ.base (Fin.last m)
  perm := liftPerm τ.perm
  base_mono := by
    intro i hi
    by_cases hid : i + 1 < d
    · have h1 : (⟨i, by omega⟩ : Fin (d + 1)) = (⟨i, by omega⟩ : Fin d).castSucc := rfl
      have h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = (⟨i + 1, hid⟩ : Fin d).castSucc := rfl
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact τ.base_mono i hid
    · have heq : i + 1 = d := by omega
      have h1 : (⟨i, by omega⟩ : Fin (d + 1)) = (⟨i, by omega⟩ : Fin d).castSucc := rfl
      have h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [heq])
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
      exact Nat.le_of_lt_succ (τ.base ⟨i, by omega⟩).isLt
  tie_order := by
    intro i hi heq
    by_cases hid : i + 1 < d
    · have h1 : (⟨i, by omega⟩ : Fin (d + 1)) = (⟨i, by omega⟩ : Fin d).castSucc := rfl
      have h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = (⟨i + 1, hid⟩ : Fin d).castSucc := rfl
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc] at heq
      have htie := τ.tie_order i hid heq
      simp only [liftPerm, Equiv.coe_fn_symm_mk]
      have hne1 : i + 1 ≠ d := by omega
      have hne2 : i ≠ d := by omega
      simp [hne1, hne2]
      exact htie
    · have heq' : i + 1 = d := by omega
      have hne2 : i ≠ d := by omega
      simp only [liftPerm, Equiv.coe_fn_symm_mk, heq', ↓reduceDIte, hne2, Fin.val_succ,
        Fin.val_zero]
      omega

/-- Embed a `d`-simplex of the equator into a boundary facet of the upper hemisphere. -/
private def boundaryInv {d m : ℕ} (τ : CrossSimplex d m) :
    { p : UpperFacet d m // isBoundary p = true } :=
  ⟨(⟨boundarySimplex τ, by
      show Fin.snoc (α := fun _ => Bool) τ.sign true (Fin.last (d + 1)) = true
      exact Fin.snoc_last _ _⟩, 0), by
    simp [isBoundary, boundarySimplex, liftPerm]⟩

/-- Exact bijection between boundary facets of `UpperSimplex d m` and `CrossSimplex d m`. -/
private def boundaryEquiv (d m : ℕ) :
    { p : UpperFacet d m // isBoundary p = true } ≃ CrossSimplex d m where
  toFun q :=
    have hbd : q.1.2.1 = 0 ∧ q.1.1.1.perm 0 = Fin.last d ∧
        q.1.1.1.base (Fin.last d) = Fin.last m := by
      simpa [isBoundary] using q.2
    { sign := fun i => q.1.1.1.sign i.castSucc
      base := fun i => q.1.1.1.base i.castSucc
      perm := dropPerm q.1.1.1.perm hbd.2.1
      base_mono := fun i hi => q.1.1.1.base_mono i (by omega)
      tie_order := fun i hi heq => by
        have htie := q.1.1.1.tie_order i (by omega) heq
        have hne1 : q.1.1.1.perm.symm ⟨i + 1, by omega⟩ ≠ 0 := by
          intro h; have h1 := congr_arg q.1.1.1.perm h
          rw [Equiv.apply_symm_apply, hbd.2.1] at h1
          have := congr_arg Fin.val h1; simp at this; omega
        have hne2 : q.1.1.1.perm.symm ⟨i, by omega⟩ ≠ 0 := by
          intro h; have h1 := congr_arg q.1.1.1.perm h
          rw [Equiv.apply_symm_apply, hbd.2.1] at h1
          have := congr_arg Fin.val h1; simp at this; omega
        have hpos1 : 0 < (q.1.1.1.perm.symm ⟨i + 1, by omega⟩).1 :=
          Nat.pos_of_ne_zero (fun h => hne1 (Fin.ext h))
        have hpos2 : 0 < (q.1.1.1.perm.symm ⟨i, by omega⟩).1 :=
          Nat.pos_of_ne_zero (fun h => hne2 (Fin.ext h))
        change (q.1.1.1.perm.symm ⟨i + 1, by omega⟩).1 - 1 <
          (q.1.1.1.perm.symm ⟨i, by omega⟩).1 - 1
        omega }
  invFun := boundaryInv
  left_inv q := by
    rcases q with ⟨⟨⟨σ, hsign⟩, j⟩, hbd⟩
    have hbd' : j.1 = 0 ∧ σ.perm 0 = Fin.last d ∧
        σ.base (Fin.last d) = Fin.last m := by
      simpa [isBoundary] using hbd
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      ext i
      · refine Fin.lastCases ?_ ?_ i
        · simp [boundaryInv, boundarySimplex, hsign]
        · intro k; simp [boundaryInv, boundarySimplex]
      · refine Fin.lastCases ?_ ?_ i
        · simp [boundaryInv, boundarySimplex, hbd'.2.2]
        · intro k; simp [boundaryInv, boundarySimplex]
      · dsimp [boundaryInv, boundarySimplex, liftPerm, dropPerm]
        by_cases hi : i.1 = 0
        · have hi0 : i = 0 := Fin.ext hi
          subst hi0; simp [hbd'.2.1]
        · simp only [hi, ↓reduceDIte]
          have hsucc : (⟨i.1 - 1 + 1, by omega⟩ : Fin (d + 1)) = i := by ext; simp; omega
          rw [hsucc]
    · ext; simp [boundaryInv, hbd'.1]
  right_inv τ := by
    ext i
    · simp [boundaryInv, boundarySimplex]
    · simp [boundaryInv, boundarySimplex]
    · simp [boundaryInv, boundarySimplex, dropPerm, liftPerm]

private lemma boundaryInv_vertex {d m : ℕ} (τ : CrossSimplex d m) (r : Fin (d + 1)) :
    (boundaryInv τ).1.1.1.vertex ((boundaryInv τ).1.2.succAbove r) =
      Fin.snoc (α := fun _ => ℤ) (τ.vertex r) 0 := by
  have hj0 : (boundaryInv τ).1.2 = 0 := rfl
  rw [hj0, Fin.succAbove_zero]
  have hcumul : ∀ k : Fin (d + 2),
      (boundarySimplex τ).cumul r.succ k.castSucc = τ.cumul r k := by
    intro k
    by_cases hk0 : k.1 = 0
    · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hkeq]
      exact ((boundarySimplex τ).cumul_zero r.succ).trans (τ.cumul_zero r).symm
    · by_cases hkd : k.1 ≤ d
      · change (boundarySimplex τ).cumul r.succ ⟨k.1, by omega⟩ = τ.cumul r ⟨k.1, k.2⟩
        rw [(boundarySimplex τ).cumul_mid r.succ k.1 (by omega) (by omega),
          τ.cumul_mid r k.1 (by omega) hkd]
        have hbase : ((boundarySimplex τ).base ⟨k.1 - 1, by omega⟩).1 =
            (τ.base ⟨k.1 - 1, by omega⟩).1 := by
          have : (⟨k.1 - 1, by omega⟩ : Fin (d + 1)) = (⟨k.1 - 1, by omega⟩ : Fin d).castSucc :=
            rfl
          simp only [boundarySimplex, this, Fin.snoc_castSucc]
        have hperm : (((boundarySimplex τ).perm).symm ⟨k.1 - 1, by omega⟩).1 =
            (τ.perm.symm ⟨k.1 - 1, by omega⟩).1 + 1 := by
          have hne : k.1 - 1 ≠ d := by omega
          simp [boundarySimplex, liftPerm, hne]
        rw [hbase, hperm]
        simp only [Fin.val_succ, add_lt_add_iff_right]
      · have hkeq : k = ⟨d + 1, by omega⟩ := Fin.ext (show k.1 = d + 1 by have := k.isLt; omega)
        rw [hkeq, τ.cumul_last r]
        change (boundarySimplex τ).cumul r.succ ⟨d + 1, by omega⟩ = m + 1
        rw [(boundarySimplex τ).cumul_mid r.succ (d + 1) (by omega) le_rfl]
        have hbase : ((boundarySimplex τ).base ⟨d, by omega⟩).1 = m := by
          have : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := rfl
          simp [boundarySimplex, this]
        have hperm : (((boundarySimplex τ).perm).symm ⟨d, by omega⟩).1 = 0 := by
          simp [boundarySimplex, liftPerm]
        simp only [Nat.add_sub_cancel, hbase, hperm, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    show (boundarySimplex τ).vertex r.succ (Fin.last (d + 1)) = 0
    unfold CrossSimplex.vertex CrossSimplex.absVertex
    have hlast : (boundarySimplex τ).cumul r.succ ⟨d + 2, by omega⟩ = m + 1 :=
      (boundarySimplex τ).cumul_last r.succ
    have hprev : (boundarySimplex τ).cumul r.succ ⟨d + 1, by omega⟩ = m + 1 := by
      have := hcumul ⟨d + 1, by omega⟩
      rw [τ.cumul_last] at this
      exact this
    simp [hlast, hprev]
  · intro i
    rw [Fin.snoc_castSucc]
    show (boundarySimplex τ).vertex r.succ i.castSucc = τ.vertex r i
    unfold CrossSimplex.vertex CrossSimplex.absVertex
    have hs : (boundarySimplex τ).sign i.castSucc = τ.sign i := by
      show Fin.snoc (α := fun _ => Bool) τ.sign true i.castSucc = τ.sign i
      exact Fin.snoc_castSucc _ _ _
    have hc1 : (boundarySimplex τ).cumul r.succ ⟨i.1 + 1, by omega⟩ =
        τ.cumul r ⟨i.1 + 1, by omega⟩ := hcumul ⟨i.1 + 1, by omega⟩
    have hc2 : (boundarySimplex τ).cumul r.succ ⟨i.1, by omega⟩ =
        τ.cumul r ⟨i.1, by omega⟩ := hcumul ⟨i.1, by omega⟩
    simp only [Fin.val_castSucc]
    rw [hs, hc1, hc2]

/-! ### Interior facet pivot helpers -/

/-- Flip a single sign coordinate `i` of a `CrossSimplex`. -/
private def CrossSimplex.flipSign {d m : ℕ} (σ : CrossSimplex d m)
    (i : Fin (d + 1)) : CrossSimplex d m where
  sign k := if k = i then !σ.sign k else σ.sign k
  base := σ.base
  perm := σ.perm
  base_mono := σ.base_mono
  tie_order := σ.tie_order

private lemma CrossSimplex.flipSign_flipSign {d m : ℕ} (σ : CrossSimplex d m)
    (i : Fin (d + 1)) : (σ.flipSign i).flipSign i = σ := by
  ext k
  · simp [CrossSimplex.flipSign]; split_ifs <;> simp
  · rfl
  · rfl

/-- Swap adjacent permutation positions `j - 1` and `j` when valid (`0 < j < d + 1`). -/
private def CrossSimplex.swapAdj {d m : ℕ} (σ : CrossSimplex (d + 1) m)
    (j : Fin (d + 2)) (hj0 : 0 < j.1) (hjd : j.1 < d + 1)
    (hvalid : ¬ ((σ.perm ⟨j.1 - 1, by omega⟩).1 = (σ.perm ⟨j.1, hjd⟩).1 + 1 ∧
      σ.base (σ.perm ⟨j.1, hjd⟩) = σ.base (σ.perm ⟨j.1 - 1, by omega⟩))) :
    CrossSimplex (d + 1) m where
  sign := σ.sign
  base := σ.base
  perm := (Equiv.swap (⟨j.1 - 1, by omega⟩ : Fin (d + 1)) ⟨j.1, hjd⟩).trans σ.perm
  base_mono := σ.base_mono
  tie_order := by
    intro i hi heq
    have htie := σ.tie_order i hi heq
    let jPrev : Fin (d + 1) := ⟨j.1 - 1, by omega⟩
    let jCurr : Fin (d + 1) := ⟨j.1, hjd⟩
    simp only [Equiv.symm_trans_apply, Equiv.symm_swap]
    set p1 := σ.perm.symm ⟨i + 1, hi⟩
    set p0 := σ.perm.symm ⟨i, by omega⟩
    change (Equiv.swap jPrev jCurr p1).1 < (Equiv.swap jPrev jCurr p0).1
    by_cases h1 : p1 = jPrev
    · by_cases h2 : p0 = jCurr
      · exfalso
        apply hvalid
        have ha : σ.perm jPrev = ⟨i + 1, hi⟩ := by rw [← h1]; exact Equiv.apply_symm_apply _ _
        have hc : σ.perm jCurr = ⟨i, by omega⟩ := by rw [← h2]; exact Equiv.apply_symm_apply _ _
        exact ⟨by change (σ.perm jPrev).1 = (σ.perm jCurr).1 + 1; rw [ha, hc],
          by change σ.base (σ.perm jCurr) = σ.base (σ.perm jPrev); rw [ha, hc]; exact heq⟩
      · have h2' : p0 ≠ jPrev := fun h => by rw [h1, h] at htie; omega
        rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2' h2]
        have hp1_val : p1.1 = j.1 - 1 := congr_arg Fin.val h1
        have hp0_ne : p0.1 ≠ j.1 := fun h => h2 (Fin.ext h)
        change j.1 < p0.1
        omega
    · by_cases h1' : p1 = jCurr
      · have h2 : p0 ≠ jPrev := fun h => by
          have v1 : p1.1 = j.1 := congr_arg Fin.val h1'
          have v0 : p0.1 = j.1 - 1 := congr_arg Fin.val h
          omega
        have h2' : p0 ≠ jCurr := fun h => by rw [h1', h] at htie; omega
        rw [h1', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2 h2']
        have hp1_val : p1.1 = j.1 := congr_arg Fin.val h1'
        change j.1 - 1 < p0.1
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h1']
        by_cases h2 : p0 = jPrev
        · rw [h2, Equiv.swap_apply_left]
          have hp0_val : p0.1 = j.1 - 1 := congr_arg Fin.val h2
          change p1.1 < j.1
          omega
        · by_cases h2' : p0 = jCurr
          · rw [h2', Equiv.swap_apply_right]
            have hp0_val : p0.1 = j.1 := congr_arg Fin.val h2'
            have hp1_ne : p1.1 ≠ j.1 - 1 := fun h => h1 (Fin.ext h)
            change p1.1 < j.1 - 1
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne h2 h2']
            exact htie

private lemma shiftLeft_base_lt {d m : ℕ} (σ : CrossSimplex (d + 1) m)
    (hnb : ¬ (σ.perm 0 = Fin.last d ∧ σ.base (Fin.last d) = Fin.last m)) :
    (σ.base (σ.perm 0)).1 < m := by
  set q : Fin (d + 1) := σ.perm 0
  by_contra hge
  have hqm : σ.base q = Fin.last m := Fin.ext (by have := (σ.base q).isLt; simp; omega)
  by_cases hql : q = Fin.last d
  · exact hnb ⟨hql, hql ▸ hqm⟩
  · have hqlt : q.1 + 1 < d + 1 := by
      have := q.isLt; have : q.1 ≠ d := fun h => hql (Fin.ext h); omega
    have hle := σ.base_mono q.1 hqlt
    have hnext_lt := (σ.base ⟨q.1 + 1, hqlt⟩).isLt
    have hq_eq : (⟨q.1, by omega⟩ : Fin (d + 1)) = q := Fin.ext rfl
    rw [hq_eq, hqm] at hle
    have heq_base : σ.base ⟨q.1, by omega⟩ = σ.base ⟨q.1 + 1, hqlt⟩ := by
      ext; rw [hq_eq, hqm]; simp at hle ⊢; omega
    have htie := σ.tie_order q.1 hqlt heq_base
    rw [hq_eq] at htie
    have hq0 : σ.perm.symm q = 0 := Equiv.symm_apply_apply _ _
    rw [hq0] at htie
    simp at htie

/-- Cyclic shift left for `j = 0` on a non-boundary facet. -/
private def CrossSimplex.shiftLeft {d m : ℕ} (σ : CrossSimplex (d + 1) m)
    (hnb : ¬ (σ.perm 0 = Fin.last d ∧ σ.base (Fin.last d) = Fin.last m)) :
    CrossSimplex (d + 1) m where
  sign := σ.sign
  base p := if p = σ.perm 0 then
      ⟨(σ.base (σ.perm 0)).1 + 1, Nat.succ_lt_succ (shiftLeft_base_lt σ hnb)⟩
    else σ.base p
  perm := (rotLeft d).trans σ.perm
  base_mono := by
    intro i hi
    set q := σ.perm 0
    have hle := σ.base_mono i hi
    by_cases h1 : (⟨i, by omega⟩ : Fin (d + 1)) = q
    · by_cases h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = q
      · exfalso; have := congr_arg Fin.val (h1.trans h2.symm); simp at this
      · rw [ite_eq_left h1, ite_eq_right h2]
        by_cases heq : σ.base ⟨i, by omega⟩ = σ.base ⟨i + 1, hi⟩
        · exfalso
          have htie := σ.tie_order i hi heq
          rw [h1] at htie
          have hq0 : σ.perm.symm q = 0 := Equiv.symm_apply_apply _ _
          rw [hq0] at htie; simp at htie
        · have hne : (σ.base ⟨i, by omega⟩).1 ≠ (σ.base ⟨i + 1, hi⟩).1 :=
            fun h => heq (Fin.ext h)
          change (σ.base q).1 + 1 ≤ (σ.base ⟨i + 1, hi⟩).1
          rw [← h1]; omega
    · by_cases h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = q
      · rw [ite_eq_right h1, ite_eq_left h2]
        change (σ.base ⟨i, by omega⟩).1 ≤ (σ.base q).1 + 1
        rw [← h2]; omega
      · rw [ite_eq_right h1, ite_eq_right h2]; exact hle
  tie_order := by
    intro i hi heq
    set q := σ.perm 0
    have hq0 : σ.perm.symm q = 0 := Equiv.symm_apply_apply _ _
    simp only [Equiv.symm_trans_apply, rotLeft, Equiv.coe_fn_symm_mk]
    by_cases h1 : (⟨i, by omega⟩ : Fin (d + 1)) = q
    · by_cases h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = q
      · exfalso; have := congr_arg Fin.val (h1.trans h2.symm); simp at this
      · have hne : (σ.perm.symm ⟨i + 1, hi⟩).1 ≠ 0 := by
          intro h
          have h' := congr_arg σ.perm (Fin.ext h : σ.perm.symm ⟨i + 1, hi⟩ = 0)
          rw [Equiv.apply_symm_apply] at h'
          exact h2 h'
        rw [h1, hq0, dite_eq_right hne, dite_eq_left (Fin.val_zero _)]
        have := (σ.perm.symm ⟨i + 1, hi⟩).isLt
        simp; omega
    · by_cases h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = q
      · exfalso
        rw [ite_eq_right h1, ite_eq_left h2] at heq
        have hle := σ.base_mono i hi
        have hv := congr_arg Fin.val heq
        change (σ.base ⟨i, by omega⟩).1 = (σ.base q).1 + 1 at hv
        rw [← h2] at hv; omega
      · rw [ite_eq_right h1, ite_eq_right h2] at heq
        have htie := σ.tie_order i hi heq
        have hne1 : (σ.perm.symm ⟨i + 1, hi⟩).1 ≠ 0 := by
          intro h
          have h' := congr_arg σ.perm (Fin.ext h : σ.perm.symm ⟨i + 1, hi⟩ = 0)
          rw [Equiv.apply_symm_apply] at h'
          exact h2 h'
        have hne2 : (σ.perm.symm ⟨i, by omega⟩).1 ≠ 0 := by
          intro h
          have h' := congr_arg σ.perm (Fin.ext h : σ.perm.symm ⟨i, by omega⟩ = 0)
          rw [Equiv.apply_symm_apply] at h'
          exact h1 h'
        rw [dite_eq_right hne1, dite_eq_right hne2]
        dsimp only; omega

private lemma shiftRight_base_pos {d m : ℕ} (σ : CrossSimplex (d + 1) m)
    (hnf : ¬ (σ.perm (Fin.last d) = 0 ∧ σ.base 0 = 0)) :
    0 < (σ.base (σ.perm (Fin.last d))).1 := by
  set q : Fin (d + 1) := σ.perm (Fin.last d)
  by_contra hle0
  have hq0 : σ.base q = 0 := Fin.ext (by change (σ.base q).1 = 0; omega)
  by_cases hqz : q = 0
  · exact hnf ⟨hqz, hqz ▸ hq0⟩
  · have hqgt : 0 < q.1 := Nat.pos_of_ne_zero (fun h => hqz (Fin.ext h))
    have hle := σ.base_mono (q.1 - 1) (by omega)
    have hidx2 : (⟨q.1 - 1 + 1, by omega⟩ : Fin (d + 1)) = q := by ext; simp; omega
    rw [hidx2, hq0] at hle
    have heq_base : σ.base ⟨q.1 - 1, by omega⟩ = σ.base ⟨q.1 - 1 + 1, by omega⟩ := by
      ext; rw [hidx2, hq0]; simp at hle ⊢; omega
    have htie := σ.tie_order (q.1 - 1) (by omega) heq_base
    rw [hidx2] at htie
    have hql : σ.perm.symm q = Fin.last d := Equiv.symm_apply_apply _ _
    rw [hql] at htie
    have := (σ.perm.symm ⟨q.1 - 1, by omega⟩).isLt
    simp at htie; omega

/-- Cyclic shift right for `j = d + 1` when not on the `x₀ = 0` facet. -/
private def CrossSimplex.shiftRight {d m : ℕ} (σ : CrossSimplex (d + 1) m)
    (hnf : ¬ (σ.perm (Fin.last d) = 0 ∧ σ.base 0 = 0)) :
    CrossSimplex (d + 1) m where
  sign := σ.sign
  base p := if p = σ.perm (Fin.last d) then
      ⟨(σ.base (σ.perm (Fin.last d))).1 - 1,
        by have := (σ.base (σ.perm (Fin.last d))).isLt; omega⟩
    else σ.base p
  perm := (rotLeft d).symm.trans σ.perm
  base_mono := by
    intro i hi
    set q := σ.perm (Fin.last d)
    have hle := σ.base_mono i hi
    by_cases h1 : (⟨i, by omega⟩ : Fin (d + 1)) = q
    · by_cases h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = q
      · exfalso; have := congr_arg Fin.val (h1.trans h2.symm); simp at this
      · rw [ite_eq_left h1, ite_eq_right h2]
        change (σ.base q).1 - 1 ≤ (σ.base ⟨i + 1, hi⟩).1
        rw [← h1]; omega
    · by_cases h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = q
      · rw [ite_eq_right h1, ite_eq_left h2]
        by_cases heq : σ.base ⟨i, by omega⟩ = σ.base ⟨i + 1, hi⟩
        · exfalso
          have htie := σ.tie_order i hi heq
          rw [h2] at htie
          have hql : σ.perm.symm q = Fin.last d := Equiv.symm_apply_apply _ _
          rw [hql] at htie
          have := (σ.perm.symm ⟨i, by omega⟩).isLt
          simp at htie; omega
        · have hne : (σ.base ⟨i, by omega⟩).1 ≠ (σ.base ⟨i + 1, hi⟩).1 :=
            fun h => heq (Fin.ext h)
          change (σ.base ⟨i, by omega⟩).1 ≤ (σ.base q).1 - 1
          rw [← h2]; omega
      · rw [ite_eq_right h1, ite_eq_right h2]; exact hle
  tie_order := by
    intro i hi heq
    set q := σ.perm (Fin.last d)
    have hql : σ.perm.symm q = Fin.last d := Equiv.symm_apply_apply _ _
    have hq_pos : 0 < (σ.base q).1 := shiftRight_base_pos σ hnf
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, rotLeft, Equiv.coe_fn_mk]
    by_cases h1 : (⟨i, by omega⟩ : Fin (d + 1)) = q
    · by_cases h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = q
      · exfalso; have := congr_arg Fin.val (h1.trans h2.symm); simp at this
      · exfalso
        rw [ite_eq_left h1, ite_eq_right h2] at heq
        have hle := σ.base_mono i hi
        have hv := congr_arg Fin.val heq
        change (σ.base q).1 - 1 = (σ.base ⟨i + 1, hi⟩).1 at hv
        rw [← h1] at hv hq_pos; omega
    · by_cases h2 : (⟨i + 1, hi⟩ : Fin (d + 1)) = q
      · have hlt2 : (σ.perm.symm ⟨i, by omega⟩).1 + 1 < d + 1 := by
          have hne : σ.perm.symm ⟨i, by omega⟩ ≠ Fin.last d := by
            intro h; have h' := congr_arg σ.perm h
            rw [Equiv.apply_symm_apply] at h'; exact h1 h'
          have := (σ.perm.symm ⟨i, by omega⟩).isLt
          have : (σ.perm.symm ⟨i, by omega⟩).1 ≠ d := fun h => hne (Fin.ext h)
          omega
        rw [h2, hql, dite_eq_right (by simp), dite_eq_left hlt2]
        simp only [Fin.val_zero]; omega
      · rw [ite_eq_right h1, ite_eq_right h2] at heq
        have htie := σ.tie_order i hi heq
        have hlt1 : (σ.perm.symm ⟨i + 1, hi⟩).1 + 1 < d + 1 := by
          have hne : σ.perm.symm ⟨i + 1, hi⟩ ≠ Fin.last d := by
            intro h; have h' := congr_arg σ.perm h
            rw [Equiv.apply_symm_apply] at h'; exact h2 h'
          have := (σ.perm.symm ⟨i + 1, hi⟩).isLt
          have : (σ.perm.symm ⟨i + 1, hi⟩).1 ≠ d := fun h => hne (Fin.ext h)
          omega
        have hlt2 : (σ.perm.symm ⟨i, by omega⟩).1 + 1 < d + 1 := by
          have hne : σ.perm.symm ⟨i, by omega⟩ ≠ Fin.last d := by
            intro h; have h' := congr_arg σ.perm h
            rw [Equiv.apply_symm_apply] at h'; exact h1 h'
          have := (σ.perm.symm ⟨i, by omega⟩).isLt
          have : (σ.perm.symm ⟨i, by omega⟩).1 ≠ d := fun h => hne (Fin.ext h)
          omega
        rw [dite_eq_left hlt1, dite_eq_left hlt2]
        dsimp only; omega

private lemma shiftRight_not_boundary {d m : ℕ} (σ : CrossSimplex (d + 1) m)
    (hsign : σ.sign (Fin.last (d + 1)) = true)
    (hnf : ¬ (σ.perm (Fin.last d) = 0 ∧ σ.base 0 = 0)) :
    isBoundary (⟨σ.shiftRight hnf, hsign⟩, (0 : Fin (d + 2))) = false := by
  simp only [isBoundary, decide_eq_false_iff_not, not_and]
  intro _ hp hb
  have hq : σ.perm (Fin.last d) = Fin.last d := by
    have hperm_zero : (σ.shiftRight hnf).perm 0 = σ.perm (Fin.last d) := by
      change σ.perm ((rotLeft d).symm 0) = σ.perm (Fin.last d)
      congr 1
    exact hperm_zero.symm.trans hp
  have hpos : 0 < (σ.base (Fin.last d)).1 := by
    have h := shiftRight_base_pos σ hnf
    rwa [hq] at h
  have hval : (σ.base (Fin.last d)).1 - 1 = m := by
    simpa [CrossSimplex.shiftRight, hq] using congr_arg Fin.val hb
  have hlt := (σ.base (Fin.last d)).isLt
  omega

/-- Fixed-point-free involution pairing every interior facet of `UpperSimplex d m` with the
unique neighboring interior facet sharing the exact same `d + 1` vertices. -/
private def interiorMate {d m : ℕ} (p : { q : UpperFacet d m // isBoundary q = false }) :
    { q : UpperFacet d m // isBoundary q = false } :=
  if hj0 : p.1.2.1 = 0 then
    have hnb' : ¬ (p.1.1.1.perm 0 = Fin.last d ∧
        p.1.1.1.base (Fin.last d) = Fin.last m) := by
      intro h
      have htrue : isBoundary p.1 = true := by simp [isBoundary, hj0, h.1, h.2]
      have hfalse := p.2
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    ⟨(⟨p.1.1.1.shiftLeft hnb', p.1.1.2⟩, Fin.last (d + 1)), by simp [isBoundary]⟩
  else if hjd : p.1.2.1 = d + 1 then
    if hnf : p.1.1.1.perm (Fin.last d) = 0 ∧ p.1.1.1.base 0 = 0 then
      ⟨(⟨p.1.1.1.flipSign 0, by
          unfold CrossSimplex.flipSign; dsimp only
          have hne : Fin.last (d + 1) ≠ (0 : Fin (d + 2)) := by
            intro h; have := congr_arg Fin.val h; simp at this
          rw [ite_eq_right hne]; exact p.1.1.2⟩, p.1.2), by simp [isBoundary, hjd]⟩
    else
      ⟨(⟨p.1.1.1.shiftRight hnf, p.1.1.2⟩, 0), shiftRight_not_boundary p.1.1.1 p.1.1.2 hnf⟩
  else
    have hjpos : 0 < p.1.2.1 := Nat.pos_of_ne_zero hj0
    have hjlt : p.1.2.1 < d + 1 := by have := p.1.2.isLt; omega
    if hflip : (p.1.1.1.perm ⟨p.1.2.1 - 1, by omega⟩).1 =
          (p.1.1.1.perm ⟨p.1.2.1, hjlt⟩).1 + 1 ∧
        p.1.1.1.base (p.1.1.1.perm ⟨p.1.2.1, hjlt⟩) =
          p.1.1.1.base (p.1.1.1.perm ⟨p.1.2.1 - 1, by omega⟩) then
      let iFlip : Fin (d + 2) := ⟨(p.1.1.1.perm ⟨p.1.2.1 - 1, by omega⟩).1, by
        have := (p.1.1.1.perm ⟨p.1.2.1 - 1, by omega⟩).isLt; omega⟩
      ⟨(⟨p.1.1.1.flipSign iFlip, by
          unfold CrossSimplex.flipSign; dsimp only
          have hne : Fin.last (d + 1) ≠ iFlip := by
            intro h; have hv := congr_arg Fin.val h
            have := (p.1.1.1.perm ⟨p.1.2.1 - 1, by omega⟩).isLt
            simp [iFlip] at hv; omega
          rw [ite_eq_right hne]; exact p.1.1.2⟩, p.1.2), by simp [isBoundary, hj0]⟩
    else
      ⟨(⟨p.1.1.1.swapAdj p.1.2 hjpos hjlt hflip, p.1.1.2⟩, p.1.2), by simp [isBoundary, hj0]⟩

private lemma shiftRight_shiftLeft {d m : ℕ} (σ : CrossSimplex (d + 1) m)
    (hnb : ¬ (σ.perm 0 = Fin.last d ∧ σ.base (Fin.last d) = Fin.last m))
    (hnf : ¬ ((σ.shiftLeft hnb).perm (Fin.last d) = 0 ∧ (σ.shiftLeft hnb).base 0 = 0)) :
    (σ.shiftLeft hnb).shiftRight hnf = σ := by
  have hperm_last : (σ.shiftLeft hnb).perm (Fin.last d) = σ.perm 0 := by
    change σ.perm (rotLeft d (Fin.last d)) = σ.perm 0
    congr 1; ext; simp [rotLeft]
  ext i
  · rfl
  · change ((if i = (σ.shiftLeft hnb).perm (Fin.last d) then
        ⟨((σ.shiftLeft hnb).base ((σ.shiftLeft hnb).perm (Fin.last d))).1 - 1,
          by have := ((σ.shiftLeft hnb).base ((σ.shiftLeft hnb).perm (Fin.last d))).isLt; omega⟩
      else (σ.shiftLeft hnb).base i) : Fin (m + 1)).1 = (σ.base i).1
    by_cases h : i = σ.perm 0
    · have hi' : i = (σ.shiftLeft hnb).perm (Fin.last d) := h.trans hperm_last.symm
      rw [ite_eq_left hi']
      change ((σ.shiftLeft hnb).base ((σ.shiftLeft hnb).perm (Fin.last d))).1 - 1 = (σ.base i).1
      rw [hperm_last]
      simp [CrossSimplex.shiftLeft, h]
    · have hi' : i ≠ (σ.shiftLeft hnb).perm (Fin.last d) := fun he => h (he.trans hperm_last)
      rw [ite_eq_right hi']
      simp [CrossSimplex.shiftLeft, h]
  · exact congr_arg Fin.val (by
      change ((rotLeft d).symm.trans ((rotLeft d).trans σ.perm)) i = σ.perm i
      simp)

private lemma shiftLeft_shiftRight {d m : ℕ} (σ : CrossSimplex (d + 1) m)
    (hnf : ¬ (σ.perm (Fin.last d) = 0 ∧ σ.base 0 = 0))
    (hnb : ¬ ((σ.shiftRight hnf).perm 0 = Fin.last d ∧
      (σ.shiftRight hnf).base (Fin.last d) = Fin.last m)) :
    (σ.shiftRight hnf).shiftLeft hnb = σ := by
  have hq_pos := shiftRight_base_pos σ hnf
  have hperm_zero : (σ.shiftRight hnf).perm 0 = σ.perm (Fin.last d) := by
    change σ.perm ((rotLeft d).symm 0) = σ.perm (Fin.last d)
    congr 1
  ext i
  · rfl
  · change ((if i = (σ.shiftRight hnf).perm 0 then
        ⟨((σ.shiftRight hnf).base ((σ.shiftRight hnf).perm 0)).1 + 1,
          Nat.succ_lt_succ (shiftLeft_base_lt _ hnb)⟩
      else (σ.shiftRight hnf).base i) : Fin (m + 1)).1 = (σ.base i).1
    by_cases h : i = σ.perm (Fin.last d)
    · have hi' : i = (σ.shiftRight hnf).perm 0 := h.trans hperm_zero.symm
      rw [ite_eq_left hi']
      change ((σ.shiftRight hnf).base ((σ.shiftRight hnf).perm 0)).1 + 1 = (σ.base i).1
      rw [hperm_zero]
      simp only [CrossSimplex.shiftRight, ↓reduceIte]
      rw [h]; omega
    · have hi' : i ≠ (σ.shiftRight hnf).perm 0 := fun he => h (he.trans hperm_zero)
      rw [ite_eq_right hi']
      simp [CrossSimplex.shiftRight, h]
  · exact congr_arg Fin.val (by
      change ((rotLeft d).trans ((rotLeft d).symm.trans σ.perm)) i = σ.perm i
      simp)

private lemma interiorMate_involutive {d m : ℕ}
    (p : { q : UpperFacet d m // isBoundary q = false }) :
    interiorMate (interiorMate p) = p := by
  rcases p with ⟨⟨⟨σ, hsign⟩, j⟩, hnb⟩
  by_cases hj0 : j.1 = 0
  · set hnb' : ¬ (σ.perm 0 = Fin.last d ∧ σ.base (Fin.last d) = Fin.last m) := by
      intro h; have : isBoundary (⟨σ, hsign⟩, j) = true := by simp [isBoundary, hj0, h.1, h.2]
      rw [this] at hnb; exact Bool.noConfusion hnb
    have hstep1 : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
        ⟨(⟨σ.shiftLeft hnb', hsign⟩, Fin.last (d + 1)), by simp [isBoundary]⟩ := by
      unfold interiorMate; rw [dite_eq_left hj0]
    rw [hstep1]
    have hjd_ne : (Fin.last (d + 1)).1 ≠ 0 := by simp
    have hjd_eq : (Fin.last (d + 1)).1 = d + 1 := rfl
    have hnf' : ¬ ((σ.shiftLeft hnb').perm (Fin.last d) = 0 ∧ (σ.shiftLeft hnb').base 0 = 0) := by
      rintro ⟨hp, hb⟩
      have hq : σ.perm 0 = 0 := by
        have hpl : (σ.shiftLeft hnb').perm (Fin.last d) = σ.perm 0 := by
          change σ.perm (rotLeft d (Fin.last d)) = _; congr 1; ext; simp [rotLeft]
        exact hpl.symm.trans hp
      have hv := congr_arg Fin.val hb
      simp [CrossSimplex.shiftLeft, hq] at hv
    unfold interiorMate
    rw [dite_eq_right hjd_ne, dite_eq_left hjd_eq, dite_eq_right hnf']
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; exact shiftRight_shiftLeft σ hnb' hnf'
    · ext; simp [hj0]
  · by_cases hjd : j.1 = d + 1
    · by_cases hnf : σ.perm (Fin.last d) = 0 ∧ σ.base 0 = 0
      · have hstep1 : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
            ⟨(⟨σ.flipSign 0, by
              unfold CrossSimplex.flipSign; dsimp only
              have hne : Fin.last (d + 1) ≠ (0 : Fin (d + 2)) := by
                intro h; have := congr_arg Fin.val h; simp at this
              rw [ite_eq_right hne]; exact hsign⟩, j), by simp [isBoundary, hjd]⟩ := by
          unfold interiorMate; rw [dite_eq_right hj0, dite_eq_left hjd, dite_eq_left hnf]
        rw [hstep1]
        have hnf2 : (σ.flipSign 0).perm (Fin.last d) = 0 ∧ (σ.flipSign 0).base 0 = 0 := hnf
        unfold interiorMate; dsimp only
        rw [dite_eq_right hj0, dite_eq_left hjd, dite_eq_left hnf2]
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; exact σ.flipSign_flipSign 0
        · rfl
      · have hstep1 : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
            ⟨(⟨σ.shiftRight hnf, hsign⟩, 0), shiftRight_not_boundary σ hsign hnf⟩ := by
          unfold interiorMate; rw [dite_eq_right hj0, dite_eq_left hjd, dite_eq_right hnf]
        rw [hstep1]
        unfold interiorMate; dsimp only
        rw [dite_eq_left (Fin.val_zero _)]
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          exact shiftLeft_shiftRight σ hnf (by
            intro h; have h1 := shiftRight_not_boundary σ hsign hnf
            simp [isBoundary, h.1, h.2] at h1)
        · ext; simp [hjd]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hjlt : j.1 < d + 1 := by have := j.isLt; omega
      by_cases hflip : (σ.perm ⟨j.1 - 1, by omega⟩).1 = (σ.perm ⟨j.1, hjlt⟩).1 + 1 ∧
          σ.base (σ.perm ⟨j.1, hjlt⟩) = σ.base (σ.perm ⟨j.1 - 1, by omega⟩)
      · let iFlip : Fin (d + 2) := ⟨(σ.perm ⟨j.1 - 1, by omega⟩).1, by
          have := (σ.perm ⟨j.1 - 1, by omega⟩).isLt; omega⟩
        have hstep1 : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
            ⟨(⟨σ.flipSign iFlip, by
              unfold CrossSimplex.flipSign; dsimp only
              have hne : Fin.last (d + 1) ≠ iFlip := by
                intro h; have hv := congr_arg Fin.val h
                have := (σ.perm ⟨j.1 - 1, by omega⟩).isLt
                simp [iFlip] at hv; omega
              rw [ite_eq_right hne]; exact hsign⟩, j), by simp [isBoundary, hj0]⟩ := by
          unfold interiorMate; rw [dite_eq_right hj0, dite_eq_right hjd, dite_eq_left hflip]
        rw [hstep1]
        have hflip2 : ((σ.flipSign iFlip).perm ⟨j.1 - 1, by omega⟩).1 =
            ((σ.flipSign iFlip).perm ⟨j.1, hjlt⟩).1 + 1 ∧
            (σ.flipSign iFlip).base ((σ.flipSign iFlip).perm ⟨j.1, hjlt⟩) =
              (σ.flipSign iFlip).base ((σ.flipSign iFlip).perm ⟨j.1 - 1, by omega⟩) := hflip
        unfold interiorMate; dsimp only
        rw [dite_eq_right hj0, dite_eq_right hjd, dite_eq_left hflip2]
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; exact σ.flipSign_flipSign iFlip
        · rfl
      · have hstep1 : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
            ⟨(⟨σ.swapAdj j hjpos hjlt hflip, hsign⟩, j), by simp [isBoundary, hj0]⟩ := by
          unfold interiorMate; rw [dite_eq_right hj0, dite_eq_right hjd, dite_eq_right hflip]
        rw [hstep1]
        have hflip2 : ¬ (((σ.swapAdj j hjpos hjlt hflip).perm ⟨j.1 - 1, by omega⟩).1 =
            ((σ.swapAdj j hjpos hjlt hflip).perm ⟨j.1, hjlt⟩).1 + 1 ∧
            (σ.swapAdj j hjpos hjlt hflip).base
                ((σ.swapAdj j hjpos hjlt hflip).perm ⟨j.1, hjlt⟩) =
              (σ.swapAdj j hjpos hjlt hflip).base
                ((σ.swapAdj j hjpos hjlt hflip).perm ⟨j.1 - 1, by omega⟩)) := by
          rintro ⟨h1, h2⟩
          simp only [CrossSimplex.swapAdj, Equiv.trans_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right] at h1 h2
          set a := σ.perm ⟨j.1 - 1, by omega⟩
          set c := σ.perm ⟨j.1, hjlt⟩
          have hc_eq : c = ⟨a.1 + 1, by omega⟩ := Fin.ext h1
          have ha_eq : a = ⟨a.1, a.isLt⟩ := rfl
          have hbase_eq : σ.base ⟨a.1, a.isLt⟩ = σ.base ⟨a.1 + 1, by omega⟩ := by
            rw [← ha_eq, ← hc_eq]; exact h2
          have htie := σ.tie_order a.1 (by omega) hbase_eq
          rw [← ha_eq, ← hc_eq] at htie
          have ha_inv : σ.perm.symm a = ⟨j.1 - 1, by omega⟩ := Equiv.symm_apply_apply _ _
          have hc_inv : σ.perm.symm c = ⟨j.1, hjlt⟩ := Equiv.symm_apply_apply _ _
          rw [ha_inv, hc_inv] at htie
          dsimp only at htie; omega
        unfold interiorMate
        rw [dite_eq_right hj0, dite_eq_right hjd, dite_eq_right hflip2]
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          ext k
          · rfl
          · rfl
          · simp [CrossSimplex.swapAdj]
        · rfl

private lemma interiorMate_ne {d m : ℕ}
    (p : { q : UpperFacet d m // isBoundary q = false }) :
    interiorMate p ≠ p := by
  rcases p with ⟨⟨⟨σ, hsign⟩, j⟩, hnb⟩
  intro heq
  have hj_eq := congr_arg (fun x => x.1.2.1) heq
  have hσ_eq := congr_arg (fun x => x.1.1.1) heq
  unfold interiorMate at hj_eq hσ_eq
  by_cases hj0 : j.1 = 0
  · rw [dite_eq_left hj0] at hj_eq; simp at hj_eq; omega
  · by_cases hjd : j.1 = d + 1
    · by_cases hnf : σ.perm (Fin.last d) = 0 ∧ σ.base 0 = 0
      · rw [dite_eq_right hj0, dite_eq_left hjd, dite_eq_left hnf] at hσ_eq
        have hs := congr_arg (fun x : CrossSimplex (d + 1) m => x.sign 0) hσ_eq
        simp [CrossSimplex.flipSign] at hs
      · rw [dite_eq_right hj0, dite_eq_left hjd, dite_eq_right hnf] at hj_eq
        simp at hj_eq; omega
    · have hjlt : j.1 < d + 1 := by have := j.isLt; omega
      by_cases hflip : (σ.perm ⟨j.1 - 1, by omega⟩).1 = (σ.perm ⟨j.1, hjlt⟩).1 + 1 ∧
          σ.base (σ.perm ⟨j.1, hjlt⟩) = σ.base (σ.perm ⟨j.1 - 1, by omega⟩)
      · rw [dite_eq_right hj0, dite_eq_right hjd, dite_eq_left hflip] at hσ_eq
        let iFlip : Fin (d + 2) := ⟨(σ.perm ⟨j.1 - 1, by omega⟩).1, by
          have := (σ.perm ⟨j.1 - 1, by omega⟩).isLt; omega⟩
        have hs := congr_arg (fun x : CrossSimplex (d + 1) m => x.sign iFlip) hσ_eq
        simp [CrossSimplex.flipSign, iFlip] at hs
      · rw [dite_eq_right hj0, dite_eq_right hjd, dite_eq_right hflip] at hσ_eq
        have hp := congr_arg (fun x : CrossSimplex (d + 1) m =>
          x.perm ⟨j.1 - 1, by omega⟩) hσ_eq
        simp only [CrossSimplex.swapAdj, Equiv.trans_apply, Equiv.swap_apply_left] at hp
        have := σ.perm.injective hp
        have hv := congr_arg Fin.val this
        simp at hv; omega

private lemma interiorMate_vertex {d m : ℕ}
    (p : { q : UpperFacet d m // isBoundary q = false }) (r : Fin (d + 1)) :
    (interiorMate p).1.1.1.vertex ((interiorMate p).1.2.succAbove r) =
      p.1.1.1.vertex (p.1.2.succAbove r) := by
  rcases p with ⟨⟨⟨σ, hsign⟩, j⟩, hnb⟩
  by_cases hj0 : j.1 = 0
  · set hnb' : ¬ (σ.perm 0 = Fin.last d ∧ σ.base (Fin.last d) = Fin.last m) := by
      intro h; have : isBoundary (⟨σ, hsign⟩, j) = true := by simp [isBoundary, hj0, h.1, h.2]
      rw [this] at hnb; exact Bool.noConfusion hnb
    have hstep : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
        ⟨(⟨σ.shiftLeft hnb', hsign⟩, Fin.last (d + 1)), by simp [isBoundary]⟩ := by
      unfold interiorMate; rw [dite_eq_left hj0]
    rw [hstep]
    change (σ.shiftLeft hnb').vertex ((Fin.last (d + 1)).succAbove r) = σ.vertex (j.succAbove r)
    have hj_eq : j = 0 := Fin.ext hj0
    rw [hj_eq, Fin.succAbove_zero, Fin.succAbove_last]
    have hcumul : ∀ k : Fin (d + 3),
        (σ.shiftLeft hnb').cumul r.castSucc k = σ.cumul r.succ k := by
      intro k
      by_cases hk0 : k.1 = 0
      · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hkeq, (σ.shiftLeft hnb').cumul_zero, σ.cumul_zero]
      · by_cases hkd : k.1 ≤ d + 1
        · have hkeq : k = ⟨k.1, k.2⟩ := rfl
          rw [hkeq, (σ.shiftLeft hnb').cumul_mid r.castSucc k.1 (by omega) hkd,
            σ.cumul_mid r.succ k.1 (by omega) hkd]
          set p_idx : Fin (d + 1) := ⟨k.1 - 1, by omega⟩
          change ((σ.shiftLeft hnb').base p_idx).1 +
              (if (((σ.shiftLeft hnb').perm).symm p_idx).1 < r.1 then 1 else 0) =
            (σ.base p_idx).1 + (if (σ.perm.symm p_idx).1 < r.1 + 1 then 1 else 0)
          by_cases hpq : p_idx = σ.perm 0
          · have hbase : ((σ.shiftLeft hnb').base p_idx).1 = (σ.base p_idx).1 + 1 := by
              simp [CrossSimplex.shiftLeft, hpq]
            have hinv : σ.perm.symm p_idx = 0 := by
              rw [hpq]; exact Equiv.symm_apply_apply _ _
            have hinv' : (((σ.shiftLeft hnb').perm).symm p_idx).1 = d := by
              simp [CrossSimplex.shiftLeft, hinv, rotLeft]
            rw [hbase, hinv, hinv']
            have hr : r.1 < d + 1 := r.isLt
            have h1 : ¬ d < r.1 := by omega
            have h2 : (0 : Fin (d + 1)).1 < r.1 + 1 := by simp
            rw [ite_eq_right h1, ite_eq_left h2]
          · have hbase : ((σ.shiftLeft hnb').base p_idx).1 = (σ.base p_idx).1 := by
              simp [CrossSimplex.shiftLeft, hpq]
            have hinv_ne : σ.perm.symm p_idx ≠ 0 := by
              intro h
              have h1 := congr_arg σ.perm h
              rw [Equiv.apply_symm_apply] at h1
              exact hpq h1
            have hinv_ne_val : (σ.perm.symm p_idx).1 ≠ 0 :=
              fun h => hinv_ne (Fin.ext h)
            have hinv' : (((σ.shiftLeft hnb').perm).symm p_idx).1 = (σ.perm.symm p_idx).1 - 1 := by
              simp [CrossSimplex.shiftLeft, rotLeft, hinv_ne]
            rw [hbase, hinv']
            split_ifs <;> omega
        · have hkeq : k = ⟨d + 2, by omega⟩ := Fin.ext (show k.1 = d + 2 by have := k.isLt; omega)
          rw [hkeq, (σ.shiftLeft hnb').cumul_last, σ.cumul_last]
    ext i
    unfold CrossSimplex.vertex CrossSimplex.absVertex
    have hs : (σ.shiftLeft hnb').sign i = σ.sign i := rfl
    rw [hs, hcumul ⟨i.1 + 1, by omega⟩, hcumul ⟨i.1, by omega⟩]
  · by_cases hjd : j.1 = d + 1
    · have hj_eq : j = Fin.last (d + 1) := Fin.ext hjd
      by_cases hnf : σ.perm (Fin.last d) = 0 ∧ σ.base 0 = 0
      · have hstep : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
            ⟨(⟨σ.flipSign 0, by
              unfold CrossSimplex.flipSign; dsimp only
              have hne : Fin.last (d + 1) ≠ (0 : Fin (d + 2)) := by
                intro h; have := congr_arg Fin.val h; simp at this
              rw [ite_eq_right hne]; exact hsign⟩, j), by simp [isBoundary, hjd]⟩ := by
          unfold interiorMate; rw [dite_eq_right hj0, dite_eq_left hjd, dite_eq_left hnf]
        rw [hstep]
        change (σ.flipSign 0).vertex (j.succAbove r) = σ.vertex (j.succAbove r)
        rw [hj_eq, Fin.succAbove_last]
        ext i
        unfold CrossSimplex.vertex CrossSimplex.absVertex
        by_cases hi0 : i = 0
        · subst hi0
          have hc1 : σ.cumul r.castSucc ⟨1, by omega⟩ = 0 := by
            rw [σ.cumul_mid r.castSucc 1 (by omega) (by omega)]
            have hb0 : (σ.base 0).1 = 0 := by rw [hnf.2]; rfl
            have hp0 : σ.perm.symm 0 = Fin.last d := by
              rw [← hnf.1]; exact Equiv.symm_apply_apply _ _
            change (σ.base 0).1 + (if (σ.perm.symm 0).1 < r.1 then 1 else 0) = 0
            rw [hb0, hp0]
            simp only [Fin.val_last]
            have : ¬ d < r.1 := by omega
            simp [this]
          have hc0 : σ.cumul r.castSucc ⟨0, by omega⟩ = 0 := σ.cumul_zero r.castSucc
          have hcf1 : (σ.flipSign 0).cumul r.castSucc ⟨1, by omega⟩ = 0 := hc1
          have hcf0 : (σ.flipSign 0).cumul r.castSucc ⟨0, by omega⟩ = 0 := hc0
          change (if _ then ((_ - _ : ℕ) : ℤ) else -((_ - _ : ℕ) : ℤ)) =
            (if _ then ((_ - _ : ℕ) : ℤ) else -((_ - _ : ℕ) : ℤ))
          rw [show (⟨(0 : Fin (d + 2)).1 + 1, by omega⟩ : Fin (d + 3)) = ⟨1, by omega⟩ from rfl,
            show (⟨(0 : Fin (d + 2)).1, by omega⟩ : Fin (d + 3)) = ⟨0, by omega⟩ from rfl,
            hcf1, hcf0, hc1, hc0]
          simp
        · have hs : (σ.flipSign 0).sign i = σ.sign i := by
            simp [CrossSimplex.flipSign, hi0]
          rw [hs]; rfl
      · have hstep : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
            ⟨(⟨σ.shiftRight hnf, hsign⟩, 0), shiftRight_not_boundary σ hsign hnf⟩ := by
          unfold interiorMate; rw [dite_eq_right hj0, dite_eq_left hjd, dite_eq_right hnf]
        rw [hstep]
        change (σ.shiftRight hnf).vertex ((0 : Fin (d + 2)).succAbove r) = σ.vertex (j.succAbove r)
        rw [hj_eq, Fin.succAbove_last, Fin.succAbove_zero]
        have hq_pos := shiftRight_base_pos σ hnf
        have hcumul : ∀ k : Fin (d + 3),
            (σ.shiftRight hnf).cumul r.succ k = σ.cumul r.castSucc k := by
          intro k
          by_cases hk0 : k.1 = 0
          · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hkeq, (σ.shiftRight hnf).cumul_zero, σ.cumul_zero]
          · by_cases hkd : k.1 ≤ d + 1
            · have hkeq : k = ⟨k.1, k.2⟩ := rfl
              rw [hkeq, (σ.shiftRight hnf).cumul_mid r.succ k.1 (by omega) hkd,
                σ.cumul_mid r.castSucc k.1 (by omega) hkd]
              set p_idx : Fin (d + 1) := ⟨k.1 - 1, by omega⟩
              change ((σ.shiftRight hnf).base p_idx).1 +
                  (if (((σ.shiftRight hnf).perm).symm p_idx).1 < r.1 + 1 then 1 else 0) =
                (σ.base p_idx).1 + (if (σ.perm.symm p_idx).1 < r.1 then 1 else 0)
              by_cases hpq : p_idx = σ.perm (Fin.last d)
              · have hbase : ((σ.shiftRight hnf).base p_idx).1 = (σ.base p_idx).1 - 1 := by
                  simp [CrossSimplex.shiftRight, hpq]
                have hinv : σ.perm.symm p_idx = Fin.last d := by
                  rw [hpq]; exact Equiv.symm_apply_apply _ _
                have hinv' : (((σ.shiftRight hnf).perm).symm p_idx).1 = 0 := by
                  simp [CrossSimplex.shiftRight, hinv, rotLeft]
                rw [hbase, hinv, hinv']
                rw [← hpq] at hq_pos
                have hr : r.1 < d + 1 := r.isLt
                have h1 : 0 < r.1 + 1 := Nat.succ_pos _
                have h2 : ¬ (Fin.last d).1 < r.1 := by simp; omega
                rw [ite_eq_left h1, ite_eq_right h2]
                omega
              · have hbase : ((σ.shiftRight hnf).base p_idx).1 = (σ.base p_idx).1 := by
                  simp [CrossSimplex.shiftRight, hpq]
                have hinv_lt_d : (σ.perm.symm p_idx).1 < d := by
                  have hne : σ.perm.symm p_idx ≠ Fin.last d := by
                    intro h; have h1 := congr_arg σ.perm h
                    rw [Equiv.apply_symm_apply] at h1; exact hpq h1
                  have := (σ.perm.symm p_idx).isLt
                  have : (σ.perm.symm p_idx).1 ≠ d := fun h => hne (Fin.ext h)
                  omega
                have hinv' : (((σ.shiftRight hnf).perm).symm p_idx).1 =
                    (σ.perm.symm p_idx).1 + 1 := by
                  simp [CrossSimplex.shiftRight, rotLeft, hinv_lt_d]
                rw [hbase, hinv']
                split_ifs <;> omega
            · have hkeq : k = ⟨d + 2, by omega⟩ :=
                Fin.ext (show k.1 = d + 2 by have := k.isLt; omega)
              rw [hkeq, (σ.shiftRight hnf).cumul_last, σ.cumul_last]
        ext i
        unfold CrossSimplex.vertex CrossSimplex.absVertex
        have hs : (σ.shiftRight hnf).sign i = σ.sign i := rfl
        rw [hs, hcumul ⟨i.1 + 1, by omega⟩, hcumul ⟨i.1, by omega⟩]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hjlt : j.1 < d + 1 := by have := j.isLt; omega
      have hrne : (j.succAbove r).1 ≠ j.1 := fun h => Fin.succAbove_ne j r (Fin.ext h)
      by_cases hflip : (σ.perm ⟨j.1 - 1, by omega⟩).1 = (σ.perm ⟨j.1, hjlt⟩).1 + 1 ∧
          σ.base (σ.perm ⟨j.1, hjlt⟩) = σ.base (σ.perm ⟨j.1 - 1, by omega⟩)
      · let iFlip : Fin (d + 2) := ⟨(σ.perm ⟨j.1 - 1, by omega⟩).1, by
          have := (σ.perm ⟨j.1 - 1, by omega⟩).isLt; omega⟩
        have hstep : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
            ⟨(⟨σ.flipSign iFlip, by
              unfold CrossSimplex.flipSign; dsimp only
              have hne : Fin.last (d + 1) ≠ iFlip := by
                intro h; have hv := congr_arg Fin.val h
                have := (σ.perm ⟨j.1 - 1, by omega⟩).isLt
                simp [iFlip] at hv; omega
              rw [ite_eq_right hne]; exact hsign⟩, j), by simp [isBoundary, hj0]⟩ := by
          unfold interiorMate; rw [dite_eq_right hj0, dite_eq_right hjd, dite_eq_left hflip]
        rw [hstep]
        change (σ.flipSign iFlip).vertex (j.succAbove r) = σ.vertex (j.succAbove r)
        ext i
        unfold CrossSimplex.vertex CrossSimplex.absVertex
        by_cases hi : i = iFlip
        · subst hi
          set a := σ.perm ⟨j.1 - 1, by omega⟩
          set c := σ.perm ⟨j.1, hjlt⟩
          have ha_pos : 0 < a.1 := by omega
          have hc_eq : c = ⟨a.1 - 1, by omega⟩ := Fin.ext (show c.1 = a.1 - 1 by omega)
          have hinv_a : σ.perm.symm a = ⟨j.1 - 1, by omega⟩ := Equiv.symm_apply_apply _ _
          have hinv_c : σ.perm.symm c = ⟨j.1, hjlt⟩ := Equiv.symm_apply_apply _ _
          have habs0 : σ.cumul (j.succAbove r) ⟨a.1 + 1, by omega⟩ -
              σ.cumul (j.succAbove r) ⟨a.1, by omega⟩ = 0 := by
            rw [σ.cumul_mid (j.succAbove r) (a.1 + 1) (by omega) (by omega),
              σ.cumul_mid (j.succAbove r) a.1 ha_pos (by omega)]
            simp only [Nat.add_sub_cancel]
            have ha_fin : (⟨a.1, by omega⟩ : Fin (d + 1)) = a := rfl
            rw [ha_fin, ← hc_eq, hinv_a, hinv_c, hflip.2]
            change ((σ.base a).1 + if j.1 - 1 < (j.succAbove r).1 then 1 else 0) -
              ((σ.base a).1 + if j.1 < (j.succAbove r).1 then 1 else 0) = 0
            split_ifs <;> omega
          have habs0' : (σ.flipSign iFlip).cumul (j.succAbove r) ⟨a.1 + 1, by omega⟩ -
              (σ.flipSign iFlip).cumul (j.succAbove r) ⟨a.1, by omega⟩ = 0 := habs0
          change (if _ then ((_ - _ : ℕ) : ℤ) else -((_ - _ : ℕ) : ℤ)) =
            (if _ then ((_ - _ : ℕ) : ℤ) else -((_ - _ : ℕ) : ℤ))
          rw [show (⟨iFlip.1 + 1, by omega⟩ : Fin (d + 3)) = ⟨a.1 + 1, by omega⟩ from rfl,
            show (⟨iFlip.1, by omega⟩ : Fin (d + 3)) = ⟨a.1, by omega⟩ from rfl,
            habs0', habs0]
          simp
        · have hs : (σ.flipSign iFlip).sign i = σ.sign i := by
            simp [CrossSimplex.flipSign, hi]
          rw [hs]; rfl
      · have hstep : interiorMate ⟨(⟨σ, hsign⟩, j), hnb⟩ =
            ⟨(⟨σ.swapAdj j hjpos hjlt hflip, hsign⟩, j), by simp [isBoundary, hj0]⟩ := by
          unfold interiorMate; rw [dite_eq_right hj0, dite_eq_right hjd, dite_eq_right hflip]
        rw [hstep]
        change (σ.swapAdj j hjpos hjlt hflip).vertex (j.succAbove r) = σ.vertex (j.succAbove r)
        let jPrev : Fin (d + 1) := ⟨j.1 - 1, by omega⟩
        let jCurr : Fin (d + 1) := ⟨j.1, hjlt⟩
        have hcumul : ∀ k : Fin (d + 3),
            (σ.swapAdj j hjpos hjlt hflip).cumul (j.succAbove r) k =
              σ.cumul (j.succAbove r) k := by
          intro k
          by_cases hk0 : k.1 = 0
          · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hkeq, (σ.swapAdj j hjpos hjlt hflip).cumul_zero, σ.cumul_zero]
          · by_cases hkd : k.1 ≤ d + 1
            · have hkeq : k = ⟨k.1, k.2⟩ := rfl
              rw [hkeq, (σ.swapAdj j hjpos hjlt hflip).cumul_mid (j.succAbove r) k.1
                  (by omega) hkd,
                σ.cumul_mid (j.succAbove r) k.1 (by omega) hkd]
              set t := σ.perm.symm ⟨k.1 - 1, by omega⟩
              have hinv' : ((σ.swapAdj j hjpos hjlt hflip).perm).symm ⟨k.1 - 1, by omega⟩ =
                  Equiv.swap jPrev jCurr t := by
                simp [CrossSimplex.swapAdj, t, jPrev, jCurr]
              have hswap_iff : (Equiv.swap jPrev jCurr t).1 < (j.succAbove r).1 ↔
                  t.1 < (j.succAbove r).1 := by
                by_cases ht1 : t = jPrev
                · rw [ht1, Equiv.swap_apply_left]; simp [jPrev, jCurr]; omega
                · by_cases ht2 : t = jCurr
                  · rw [ht2, Equiv.swap_apply_right]; simp [jPrev, jCurr]; omega
                  · rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2]
              change (σ.base ⟨k.1 - 1, by omega⟩).1 +
                  (if (((σ.swapAdj j hjpos hjlt hflip).perm).symm ⟨k.1 - 1, by omega⟩).1 <
                      (j.succAbove r).1 then 1 else 0) =
                (σ.base ⟨k.1 - 1, by omega⟩).1 + (if t.1 < (j.succAbove r).1 then 1 else 0)
              rw [hinv']
              by_cases hcond : t.1 < (j.succAbove r).1
              · rw [ite_eq_left (hswap_iff.mpr hcond), ite_eq_left hcond]
              · rw [ite_eq_right (mt hswap_iff.mp hcond), ite_eq_right hcond]
            · have hkeq : k = ⟨d + 2, by omega⟩ :=
                Fin.ext (show k.1 = d + 2 by have := k.isLt; omega)
              rw [hkeq, (σ.swapAdj j hjpos hjlt hflip).cumul_last, σ.cumul_last]
        ext i
        unfold CrossSimplex.vertex CrossSimplex.absVertex
        have hs : (σ.swapAdj j hjpos hjlt hflip).sign i = σ.sign i := rfl
        rw [hs, hcumul ⟨i.1 + 1, by omega⟩, hcumul ⟨i.1, by omega⟩]

/-! ## Part 4: Double counting mod 2, Ky Fan's lemma, and Tucker's lemma -/

/-- A finite type with a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_involutive_ne {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  have hmain : ∀ S : Finset α, (∀ x ∈ S, f x ∈ S) → Even S.card := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hclosed
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨0, rfl⟩
      · let S' := (S.erase x).erase (f x)
        have hfx : f x ∈ S := hclosed x hx
        have hfx_in : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne x, hfx⟩
        have hsub : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
          · intro heq
            have hx' : x ∈ S' := heq ▸ hx
            have hx'' := Finset.mem_erase.mp (Finset.mem_erase.mp hx').2
            exact hx''.1 rfl
        have hclosed' : ∀ y ∈ S', f y ∈ S' := by
          intro y hy
          have h1 := Finset.mem_erase.mp hy
          have h2 := Finset.mem_erase.mp h1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed y h2.2⟩⟩
          · intro hfy; exact h2.1 (by rw [← hinv y, hfy, hinv x])
          · intro hfy; exact h1.1 (by rw [← hinv y, hfy])
        have hev' := ih S' hsub hclosed'
        have hcard : S.card = S'.card + 2 := by
          have hc1 : S'.card + 1 = (S.erase x).card :=
            Finset.card_erase_add_one hfx_in
          have hc2 : (S.erase x).card + 1 = S.card :=
            Finset.card_erase_add_one hx
          omega
        rw [hcard]
        obtain ⟨k, hk⟩ := hev'
        exact ⟨k + 1, by omega⟩
  exact hmain Finset.univ (fun _ _ => Finset.mem_univ _)

private lemma sum_mod_two_congr {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x ≡ g x [MOD 2]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [MOD 2] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- Set of labels assigned by `lam` to the vertices of a `d`-simplex `σ`. -/
private def simplexLabelSet {d m : ℕ} (lam : (Fin (d + 1) → ℤ) → ℤ)
    (σ : CrossSimplex d m) : Finset ℤ :=
  Finset.univ.image (fun r : Fin (d + 1) => lam (σ.vertex r))

/-- Set of labels assigned by `lam` to the `d + 1` vertices of facet `(σ, j)` of `σ`. -/
private def facetLabelSet {d m : ℕ} (lam : (Fin (d + 2) → ℤ) → ℤ)
    (σ : CrossSimplex (d + 1) m) (j : Fin (d + 2)) : Finset ℤ :=
  (Finset.univ.erase j).image (fun r : Fin (d + 2) => lam (σ.vertex r))

/-- **Ky Fan's Combinatorial Lemma (1952)** on the reflected Kuhn triangulation of the
`ℓ¹`-sphere of radius `m + 1`: any antipodal nonzero labeling without complementary edges
has an odd number of positive-alternating `d`-simplices. -/
private theorem ky_fan_odd (d m : ℕ) (lam : (Fin (d + 1) → ℤ) → ℤ)
    (hnz : ∀ v, (∑ i, (v i).natAbs = m + 1) → lam v ≠ 0)
    (hodd : ∀ v, (∑ i, (v i).natAbs = m + 1) → lam (-v) = -lam v)
    (hnc : ∀ (σ : CrossSimplex d m) (r q : Fin (d + 1)),
      lam (σ.vertex r) + lam (σ.vertex q) ≠ 0) :
    Odd (Finset.univ.filter (fun σ : CrossSimplex d m =>
      isPosAltSet (d + 1) (simplexLabelSet lam σ))).card := by
  induction d with
  | zero =>
    let vPos : Fin 1 → ℤ := fun _ => ((m + 1 : ℕ) : ℤ)
    have hvPos_sum : ∑ i : Fin 1, (vPos i).natAbs = m + 1 := by
      rw [Fin.sum_univ_one]; exact Int.natAbs_natCast (m + 1)
    have hnz0 : lam vPos ≠ 0 := hnz vPos hvPos_sum
    have hneg0 : lam (-vPos) = -lam vPos := hodd vPos hvPos_sum
    let σTrue : CrossSimplex 0 m :=
      ⟨fun _ => true, Fin.elim0, Equiv.refl _, fun _ hi => by omega, fun _ hi => by omega⟩
    let σFalse : CrossSimplex 0 m :=
      ⟨fun _ => false, Fin.elim0, Equiv.refl _, fun _ hi => by omega, fun _ hi => by omega⟩
    have hne_tf : σTrue ≠ σFalse := by
      intro h
      have := congr_arg (fun σ : CrossSimplex 0 m => σ.sign 0) h
      simp [σTrue, σFalse] at this
    have hvTrue : σTrue.vertex 0 = vPos := by
      ext i; fin_cases i
      simp [CrossSimplex.vertex, CrossSimplex.absVertex, CrossSimplex.cumul, σTrue, vPos]
    have hvFalse : σFalse.vertex 0 = -vPos := by
      ext i; fin_cases i
      simp [CrossSimplex.vertex, CrossSimplex.absVertex, CrossSimplex.cumul, σFalse, vPos]
    have hall : ∀ σ : CrossSimplex 0 m, σ = σTrue ∨ σ = σFalse := by
      intro σ
      cases hs : σ.sign 0
      · right; ext i
        · fin_cases i; exact hs
        · exact Fin.elim0 i
        · exact Fin.elim0 i
      · left; ext i
        · fin_cases i; exact hs
        · exact Fin.elim0 i
        · exact Fin.elim0 i
    have hpos_iff : ∀ σ : CrossSimplex 0 m,
        isPosAltSet 1 (simplexLabelSet lam σ) ↔ 0 < lam (σ.vertex 0) := by
      intro σ
      have himg : simplexLabelSet lam σ = {lam (σ.vertex 0)} := by
        ext y; simp [simplexLabelSet]
      rw [himg]
      unfold isPosAltSet
      have hnzσ : lam (σ.vertex 0) ≠ 0 := hnz _ (σ.sum_natAbs_vertex 0)
      have hfilt : ({lam (σ.vertex 0)} : Finset ℤ).filter
          (fun y => y.natAbs < (lam (σ.vertex 0)).natAbs) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; exact lt_irrefl _
      simp [hnzσ, hfilt]
    by_cases hgt : 0 < lam vPos
    · have hFeq : Finset.univ.filter (fun σ : CrossSimplex 0 m =>
          isPosAltSet 1 (simplexLabelSet lam σ)) = {σTrue} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hpos_iff]
        rcases hall σ with rfl | rfl
        · simp [hvTrue, hgt]
        · simp only [hvFalse, hneg0, hne_tf.symm, iff_false]; omega
      rw [hFeq, Finset.card_singleton]
      exact ⟨0, rfl⟩
    · have hFeq : Finset.univ.filter (fun σ : CrossSimplex 0 m =>
          isPosAltSet 1 (simplexLabelSet lam σ)) = {σFalse} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hpos_iff]
        rcases hall σ with rfl | rfl
        · simp only [hvTrue, hne_tf, iff_false]; exact hgt
        · simp only [hvFalse, hneg0, iff_true]; omega
      rw [hFeq, Finset.card_singleton]
      exact ⟨0, rfl⟩
  | succ d ih =>
    let lamEq : (Fin (d + 1) → ℤ) → ℤ := fun v => lam (Fin.snoc (α := fun _ => ℤ) v 0)
    have hsnoc_sum : ∀ v : Fin (d + 1) → ℤ,
        ∑ i : Fin (d + 2), (Fin.snoc (α := fun _ => ℤ) v 0 i).natAbs =
          ∑ i : Fin (d + 1), (v i).natAbs := by
      intro v
      rw [Fin.sum_univ_castSucc]
      simp
    have hsnoc_neg : ∀ v : Fin (d + 1) → ℤ,
        Fin.snoc (α := fun _ => ℤ) (-v) 0 = -Fin.snoc (α := fun _ => ℤ) v 0 := by
      intro v; ext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro k; simp
    have hIH : Odd (Finset.univ.filter (fun τ : CrossSimplex d m =>
        isPosAltSet (d + 1) (simplexLabelSet lamEq τ))).card := by
      apply ih lamEq
      · intro v hv; exact hnz _ (by rw [hsnoc_sum]; exact hv)
      · intro v hv; dsimp [lamEq]; rw [hsnoc_neg]; exact hodd _ (by rw [hsnoc_sum]; exact hv)
      · intro τ r q
        have hr := boundaryInv_vertex τ r
        have hq := boundaryInv_vertex τ q
        dsimp [lamEq]
        rw [← hr, ← hq]
        exact hnc (boundaryInv τ).1.1.1 _ _
    let goodFacet : UpperFacet d m → Prop := fun p =>
      isPosAltSet (d + 1) (facetLabelSet lam p.1.1 p.2)
    let allGood : Finset (UpperFacet d m) := Finset.univ.filter goodFacet
    let bdryGood : Finset (UpperFacet d m) :=
      allGood.filter (fun p => isBoundary p = true)
    let intGood : Finset (UpperFacet d m) :=
      allGood.filter (fun p => isBoundary p = false)
    have hsplit : allGood.card = bdryGood.card + intGood.card := by
      have hdisj : Disjoint bdryGood intGood := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        rw [hb1] at hb2; exact Bool.noConfusion hb2
      have hunion : bdryGood ∪ intGood = allGood := by
        ext p
        simp only [bdryGood, intGood, Finset.mem_union, Finset.mem_filter]
        cases isBoundary p <;> simp
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hbdry_card : bdryGood.card = (Finset.univ.filter (fun τ : CrossSimplex d m =>
        isPosAltSet (d + 1) (simplexLabelSet lamEq τ))).card := by
      refine Finset.card_bij
        (fun p hp => boundaryEquiv d m ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
      · intro p hp
        have hgood : goodFacet p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hbd : isBoundary p = true := (Finset.mem_filter.mp hp).2
        set τ := boundaryEquiv d m ⟨p, hbd⟩
        have hp_eq : boundaryInv τ = ⟨p, hbd⟩ := (boundaryEquiv d m).left_inv ⟨p, hbd⟩
        have hset : facetLabelSet lam p.1.1 p.2 = simplexLabelSet lamEq τ := by
          unfold facetLabelSet simplexLabelSet
          rw [image_erase_eq_image_succAbove]
          have h1 : (boundaryInv τ).1 = p := congr_arg Subtype.val hp_eq
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, lamEq]
          constructor
          · rintro ⟨r, rfl⟩
            refine ⟨r, ?_⟩
            rw [← boundaryInv_vertex τ r, h1]
          · rintro ⟨r, rfl⟩
            refine ⟨r, ?_⟩
            rw [← boundaryInv_vertex τ r, h1]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [← hset]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h := (boundaryEquiv d m).injective heq
        exact congr_arg Subtype.val h
      · intro τ hτ
        have hτ' := (Finset.mem_filter.mp hτ).2
        let q := boundaryInv τ
        refine ⟨q.1, ?_, (boundaryEquiv d m).right_inv τ⟩
        have hset : facetLabelSet lam q.1.1.1 q.1.2 = simplexLabelSet lamEq τ := by
          unfold facetLabelSet simplexLabelSet
          rw [image_erase_eq_image_succAbove]
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, lamEq]
          constructor
          · rintro ⟨r, rfl⟩; exact ⟨r, (congr_arg lam (boundaryInv_vertex τ r)).symm⟩
          · rintro ⟨r, rfl⟩; exact ⟨r, congr_arg lam (boundaryInv_vertex τ r)⟩
        simp only [bdryGood, allGood, goodFacet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hset.symm ▸ hτ', q.2⟩
    have hint_even : Even intGood.card := by
      let IntGoodType := { p : { q : UpperFacet d m // isBoundary q = false } // goodFacet p.1 }
      have hcard_eq : intGood.card = Fintype.card IntGoodType := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ h; exact congr_arg (fun x : IntGoodType => x.1.1) h
        · intro x _
          refine ⟨x.1.1, ?_, by rcases x with ⟨⟨_, _⟩, _⟩; rfl⟩
          simp only [intGood, allGood, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x.2, x.1.2⟩
      rw [hcard_eq]
      have hmate_good : ∀ p : { q : UpperFacet d m // isBoundary q = false },
          goodFacet p.1 → goodFacet (interiorMate p).1 := by
        intro p hp
        have hset : facetLabelSet lam (interiorMate p).1.1.1 (interiorMate p).1.2 =
            facetLabelSet lam p.1.1.1 p.1.2 := by
          unfold facetLabelSet
          rw [image_erase_eq_image_succAbove, image_erase_eq_image_succAbove]
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          simp_rw [interiorMate_vertex p]
        unfold goodFacet at hp ⊢
        rwa [hset]
      refine even_card_of_involutive_ne
        (fun x : IntGoodType => ⟨interiorMate x.1, hmate_good x.1 x.2⟩) ?_ ?_
      · intro x; apply Subtype.ext; exact interiorMate_involutive x.1
      · intro x h; exact interiorMate_ne x.1 (congr_arg Subtype.val h)
    have hall_odd : Odd allGood.card := by
      rw [hsplit, hbdry_card]
      obtain ⟨k, hk⟩ := hIH
      obtain ⟨l, hl⟩ := hint_even
      exact ⟨k + l, by omega⟩
    have hsum_eq : allGood.card = ∑ σ : UpperSimplex d m,
        (Finset.univ.filter (fun j : Fin (d + 2) =>
          isPosAltSet (d + 1) (facetLabelSet lam σ.1 j))).card := by
      have h1 : allGood.card = ∑ p : UpperFacet d m, if goodFacet p then 1 else 0 :=
        Finset.card_filter _ _
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact (Finset.card_filter _ _).symm
    have hsum_mod : allGood.card ≡
        ∑ σ : UpperSimplex d m,
          (if isPosAltSet (d + 2) (simplexLabelSet lam σ.1) ∨
              isNegAltSet (d + 2) (simplexLabelSet lam σ.1) then 1 else 0) [MOD 2] := by
      rw [hsum_eq]
      refine sum_mod_two_congr Finset.univ _ _ fun σ _ => ?_
      have hodd_σ := odd_card_posAlt_facets (d + 1) (fun r => lam (σ.1.vertex r))
        (fun r => hnz _ (σ.1.sum_natAbs_vertex r)) (fun r q => hnc σ.1 r q)
      change Odd (Finset.univ.filter (fun j => isPosAltSet (d + 1)
        (facetLabelSet lam σ.1 j))).card ↔
        isPosAltSet (d + 2) (simplexLabelSet lam σ.1) ∨
        isNegAltSet (d + 2) (simplexLabelSet lam σ.1) at hodd_σ
      by_cases h : isPosAltSet (d + 2) (simplexLabelSet lam σ.1) ∨
          isNegAltSet (d + 2) (simplexLabelSet lam σ.1)
      · have hodd' := hodd_σ.mpr h
        simp only [h, ↓reduceIte, Nat.ModEq]
        exact Nat.odd_iff.mp hodd'
      · have hev' : Even (Finset.univ.filter (fun j => isPosAltSet (d + 1)
            (facetLabelSet lam σ.1 j))).card := by
          have := mt hodd_σ.mp h
          rwa [odd_iff_not_even, not_not] at this
        simp only [h, ↓reduceIte, Nat.ModEq]
        exact Nat.even_iff.mp hev'
    have hrhs_eq :
        (∑ σ : UpperSimplex d m,
          (if isPosAltSet (d + 2) (simplexLabelSet lam σ.1) ∨
              isNegAltSet (d + 2) (simplexLabelSet lam σ.1) then 1 else 0)) =
        (Finset.univ.filter (fun σ : CrossSimplex (d + 1) m =>
          isPosAltSet (d + 2) (simplexLabelSet lam σ))).card := by
      let UPos := Finset.univ.filter (fun σ : UpperSimplex d m =>
        isPosAltSet (d + 2) (simplexLabelSet lam σ.1))
      let UNeg := Finset.univ.filter (fun σ : UpperSimplex d m =>
        isNegAltSet (d + 2) (simplexLabelSet lam σ.1))
      have hdisj : Disjoint UPos UNeg := by
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact not_isPosAltSet_and_isNegAltSet
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsum_split :
          (∑ σ : UpperSimplex d m,
            (if isPosAltSet (d + 2) (simplexLabelSet lam σ.1) ∨
                isNegAltSet (d + 2) (simplexLabelSet lam σ.1) then 1 else 0)) =
          UPos.card + UNeg.card := by
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_filter]
        congr 1; ext σ
        simp [UPos, UNeg]
      rw [hsum_split]
      let AllPos := Finset.univ.filter (fun σ : CrossSimplex (d + 1) m =>
        isPosAltSet (d + 2) (simplexLabelSet lam σ))
      let TopPos := AllPos.filter (fun σ => σ.sign (Fin.last (d + 1)) = true)
      let BotPos := AllPos.filter (fun σ => σ.sign (Fin.last (d + 1)) = false)
      have hall_split : AllPos.card = TopPos.card + BotPos.card := by
        have hd : Disjoint TopPos BotPos := by
          rw [Finset.disjoint_left]; intro σ h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact Bool.noConfusion e2
        have hu : TopPos ∪ BotPos = AllPos := by
          ext σ; simp only [TopPos, BotPos, Finset.mem_union, Finset.mem_filter]
          cases σ.sign (Fin.last (d + 1)) <;> simp
        rw [← hu, Finset.card_union_of_disjoint hd]
      have htop : UPos.card = TopPos.card := by
        refine Finset.card_bij (fun σ _ => σ.1) ?_ ?_ ?_
        · intro σ hσ
          simp only [TopPos, AllPos, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(Finset.mem_filter.mp hσ).2, σ.2⟩
        · intro σ₁ _ σ₂ _ h; exact Subtype.ext h
        · intro σ hσ
          have h1 := Finset.mem_filter.mp hσ
          exact ⟨⟨σ, h1.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1.1).2⟩, rfl⟩
      have hneg_labels : ∀ σ : CrossSimplex (d + 1) m,
          simplexLabelSet lam σ.neg = (simplexLabelSet lam σ).image (-·) := by
        intro σ; ext y
        simp only [simplexLabelSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩
          refine ⟨lam (σ.vertex r), ⟨r, rfl⟩, ?_⟩
          rw [σ.vertex_neg r, hodd _ (σ.sum_natAbs_vertex r)]
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
          refine ⟨r, ?_⟩
          rw [σ.vertex_neg r, hodd _ (σ.sum_natAbs_vertex r)]
      have hbot : UNeg.card = BotPos.card := by
        refine Finset.card_bij (fun σ _ => σ.1.neg) ?_ ?_ ?_
        · intro σ hσ
          have hneg : isNegAltSet (d + 2) (simplexLabelSet lam σ.1) :=
            (Finset.mem_filter.mp hσ).2
          simp only [BotPos, AllPos, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, by simp [CrossSimplex.neg, σ.2]⟩
          rw [hneg_labels σ.1]
          exact isPosAltSet_image_neg.mpr hneg
        · intro σ₁ _ σ₂ _ h
          apply Subtype.ext
          rw [← σ₁.1.neg_neg, ← σ₂.1.neg_neg, h]
        · intro σ hσ
          have h1 := Finset.mem_filter.mp hσ
          have hpos : isPosAltSet (d + 2) (simplexLabelSet lam σ) :=
            (Finset.mem_filter.mp h1.1).2
          have hsign_neg : σ.neg.sign (Fin.last (d + 1)) = true := by
            simp [CrossSimplex.neg, h1.2]
          refine ⟨⟨σ.neg, hsign_neg⟩, ?_, σ.neg_neg⟩
          simp only [UNeg, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← isPosAltSet_image_neg, ← hneg_labels σ.neg, σ.neg_neg]
          exact hpos
      rw [hall_split, htop, hbot]
    rw [hrhs_eq] at hsum_mod
    have h1 : allGood.card % 2 = 1 := Nat.odd_iff.mp hall_odd
    have h2 : (Finset.univ.filter (fun σ : CrossSimplex (d + 1) m =>
        isPosAltSet (d + 2) (simplexLabelSet lam σ))).card % 2 = allGood.card % 2 := hsum_mod.symm
    exact Nat.odd_iff.mpr (h2.trans h1)

/-- **Tucker's Combinatorial Lemma** on the reflected Kuhn triangulation of the `ℓ¹`-sphere of
radius `m + 1`: any antipodal labeling into `{±1, ..., ±d}` has a complementary edge inside some
`d`-simplex. -/
private theorem tucker_cross_sphere (d m : ℕ) (lam : (Fin (d + 1) → ℤ) → ℤ)
    (hvalid : ∀ v, (∑ i, (v i).natAbs = m + 1) →
      lam v ≠ 0 ∧ (lam v).natAbs ≤ d ∧ lam (-v) = -lam v) :
    ∃ (σ : CrossSimplex d m) (r q : Fin (d + 1)),
      lam (σ.vertex r) + lam (σ.vertex q) = 0 := by
  by_contra hnc
  push Not at hnc
  have hodd := ky_fan_odd d m lam (fun v hv => (hvalid v hv).1)
    (fun v hv => (hvalid v hv).2.2) hnc
  have hpos : 0 < (Finset.univ.filter (fun σ : CrossSimplex d m =>
      isPosAltSet (d + 1) (simplexLabelSet lam σ))).card := by
    obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  have halt : isPosAltSet (d + 1) (simplexLabelSet lam σ) := (Finset.mem_filter.mp hσ).2
  let absImg : Finset ℕ := (simplexLabelSet lam σ).image Int.natAbs
  have hcard_abs : absImg.card = d + 1 := by
    have hinj : Set.InjOn Int.natAbs (simplexLabelSet lam σ) :=
      fun x hx y hy hxy => halt.2.2.1 x hx y hy hxy
    rw [Finset.card_image_of_injOn hinj, halt.1]
  have hsub : absImg ⊆ Finset.Icc 1 d := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
    have hv := hvalid (σ.vertex r) (σ.sum_natAbs_vertex r)
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hv.1), hv.2.1⟩
  have hle := Finset.card_le_card hsub
  rw [hcard_abs, Nat.card_Icc] at hle
  omega

/-! ## Part 5: From Tucker's Lemma to the Borsuk–Ulam Theorem -/

/-- The Borsuk–Ulam theorem for all `d : ℕ`, deduced from Tucker's lemma via compactness of the
`ℓ¹`-unit sphere. -/
theorem borsuk_ulam_proof (d : ℕ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d))
    (hf : ContinuousOn f (Metric.sphere 0 1)) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, f x = f (-x) := by
  cases d with
  | zero =>
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨x, ?_, Subsingleton.elim _ _⟩
    simp [x]
  | succ d =>
    by_contra hno
    push Not at hno
    let g : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun x => f x - f (-x)
    have hg_cont : ContinuousOn g (Metric.sphere 0 1) := by
      have hneg_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (d + 2)) => f (-x))
          (Metric.sphere 0 1) :=
        hf.comp continuous_neg.continuousOn (fun x hx => by simpa [Metric.mem_sphere] using hx)
      exact hf.sub hneg_cont
    have hg_odd : ∀ x, g (-x) = -g x := fun x => by simp [g]
    have hg_ne : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, g x ≠ 0 := by
      intro x hx h0
      exact hno x hx (sub_eq_zero.mp h0)
    let K : Set (Fin (d + 2) → ℝ) := { v | ∑ i, |v i| = 1 }
    have hK_closed : IsClosed K :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_abs.comp (continuous_apply i))
        continuous_const
    have hK_sub : K ⊆ Metric.closedBall 0 1 := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      calc ‖v i‖ = |v i| := rfl
        _ ≤ ∑ j : Fin (d + 2), |v j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
        _ = 1 := hv
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : Fin (d + 2) → ℝ) 1).of_isClosed_subset hK_closed hK_sub
    have hK_nonempty : K.Nonempty := by
      refine ⟨fun i => if i = 0 then (1 : ℝ) else 0, ?_⟩
      show ∑ i : Fin (d + 2), |if i = 0 then (1 : ℝ) else 0| = 1
      have hterm : ∀ i : Fin (d + 2),
          |(if i = 0 then (1 : ℝ) else 0)| = if i = 0 then 1 else 0 :=
        fun i => by split_ifs <;> simp
      simp [hterm]
    let toEucl : (Fin (d + 2) → ℝ) → EuclideanSpace ℝ (Fin (d + 2)) :=
      (WithLp.equiv 2 (Fin (d + 2) → ℝ)).symm
    have htoEucl_cont : Continuous toEucl := PiLp.continuous_toLp 2 (fun _ : Fin (d + 2) => ℝ)
    have htoEucl_ne : ∀ v ∈ K, toEucl v ≠ 0 := by
      intro v hv h0
      have hv0 : v = 0 := by
        have := congr_arg (WithLp.equiv 2 (Fin (d + 2) → ℝ)) h0
        simpa [toEucl] using this
      rw [hv0] at hv
      simp [K] at hv
    let proj : (Fin (d + 2) → ℝ) → EuclideanSpace ℝ (Fin (d + 2)) :=
      fun v => (‖toEucl v‖⁻¹) • toEucl v
    have hproj_mem : ∀ v ∈ K, proj v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := by
      intro v hv
      have hn : ‖toEucl v‖ ≠ 0 := norm_ne_zero_iff.mpr (htoEucl_ne v hv)
      simp [proj, norm_smul, hn]
    have hproj_neg : ∀ v, proj (-v) = -proj v := by
      intro v
      have h1 : toEucl (-v) = -toEucl v := by ext i; rfl
      simp [proj, h1]
    have hproj_cont : ContinuousOn proj K :=
      (ContinuousOn.inv₀ (continuous_norm.comp htoEucl_cont).continuousOn fun v hv =>
        norm_ne_zero_iff.mpr (htoEucl_ne v hv)).smul htoEucl_cont.continuousOn
    let h : (Fin (d + 2) → ℝ) → (Fin (d + 1) → ℝ) :=
      fun v => (WithLp.equiv 2 (Fin (d + 1) → ℝ)) (g (proj v))
    have hh_cont : ContinuousOn h K :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin (d + 1) => ℝ)).comp_continuousOn
        (hg_cont.comp hproj_cont hproj_mem)
    have hh_odd : ∀ v, h (-v) = -h v := by
      intro v; ext i
      simp only [h, hproj_neg, hg_odd, Pi.neg_apply]
      rfl
    have hh_ne : ∀ v ∈ K, h v ≠ 0 := by
      intro v hv h0
      apply hg_ne (proj v) (hproj_mem v hv)
      exact (WithLp.equiv 2 _).injective (by simpa [h] using h0)
    obtain ⟨v₀, hv₀K, hv₀min⟩ :=
      hK_compact.exists_isMinOn hK_nonempty (continuous_norm.comp_continuousOn hh_cont)
    let δ : ℝ := ‖h v₀‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (hh_ne v₀ hv₀K)
    have hδ_le : ∀ v ∈ K, δ ≤ ‖h v‖ := fun v hv => hv₀min hv
    have huc := hK_compact.uniformContinuousOn_of_continuous hh_cont
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ_pos
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / η)
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hstep_lt : (2 : ℝ) / (m + 1 : ℕ) < η := by
      rw [div_lt_iff₀ hm_pos]
      have h1 : 2 / η < (m + 1 : ℕ) := by
        push_cast; linarith
      have h2 := (div_lt_iff₀ hη_pos).mp h1
      linarith
    let scale : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℝ) :=
      fun z i => (z i : ℝ) / ((m + 1 : ℕ) : ℝ)
    have hscale_K : ∀ z : Fin (d + 2) → ℤ,
        (∑ i, (z i).natAbs = m + 1) → scale z ∈ K := by
      intro z hz
      show ∑ i : Fin (d + 2), |(z i : ℝ) / ((m + 1 : ℕ) : ℝ)| = 1
      have hterm : ∀ i : Fin (d + 2),
          |(z i : ℝ) / ((m + 1 : ℕ) : ℝ)| = ((z i).natAbs : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        intro i
        rw [abs_div, abs_of_pos hm_pos]
        congr 1
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      simp_rw [hterm, ← Finset.sum_div]
      have hsum : (∑ i : Fin (d + 2), ((z i).natAbs : ℝ)) = ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hz
      rw [hsum, div_self (ne_of_gt hm_pos)]
    have hscale_neg : ∀ z : Fin (d + 2) → ℤ, scale (-z) = -scale z := by
      intro z; ext i; simp [scale, neg_div]
    let maxIdxSet (v : Fin (d + 2) → ℝ) : Finset (Fin (d + 1)) :=
      Finset.univ.filter (fun i : Fin (d + 1) => |h v i| = ‖h v‖)
    have hmax_nonempty : ∀ v, (maxIdxSet v).Nonempty := by
      intro v
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin (d + 1) => |h v i|)
        Finset.univ_nonempty
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      apply le_antisymm
      · exact norm_le_pi_norm (h v) i
      · rw [pi_norm_le_iff_of_nonneg (abs_nonneg (h v i))]
        intro j; exact hi j (Finset.mem_univ j)
    let lam : (Fin (d + 2) → ℤ) → ℤ := fun z =>
      let i := (maxIdxSet (scale z)).min' (hmax_nonempty (scale z))
      if 0 < h (scale z) i then (i.1 + 1 : ℤ) else -((i.1 + 1 : ℤ))
    have hlam_valid : ∀ z, (∑ i, (z i).natAbs = m + 1) →
        lam z ≠ 0 ∧ (lam z).natAbs ≤ d + 1 ∧ lam (-z) = -lam z := by
      intro z hz
      have hvK := hscale_K z hz
      let v := scale z
      let i := (maxIdxSet v).min' (hmax_nonempty v)
      have hi_mem : i ∈ maxIdxSet v := Finset.min'_mem _ _
      have hi_eq : |h v i| = ‖h v‖ := (Finset.mem_filter.mp hi_mem).2
      have hhi_ne : h v i ≠ 0 := by
        intro h0
        have hle := hδ_le v hvK
        rw [← hi_eq, h0, abs_zero] at hle
        linarith
      have hset_neg : maxIdxSet (scale (-z)) = maxIdxSet v := by
        ext j
        simp [maxIdxSet, v, hscale_neg, hh_odd, abs_neg, norm_neg]
      have hmin_neg : (maxIdxSet (scale (-z))).min' (hmax_nonempty (scale (-z))) = i := by
        congr 1
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [lam, v, i]; split_ifs <;> omega
      · dsimp only [lam, v, i]
        have hi_lt : i.1 < d + 1 := i.isLt
        split_ifs <;> omega
      · dsimp only [lam]
        rw [hmin_neg, hscale_neg, hh_odd]
        simp only [Pi.neg_apply]
        by_cases hpos : 0 < h v i
        · have hneg : ¬ 0 < -h v i := by linarith
          simp [v, i, hpos, hneg]
        · have hneg : 0 < -h v i := by
            rcases lt_trichotomy (h v i) 0 with hlt | heq | hgt
            · linarith
            · exact absurd heq hhi_ne
            · exact absurd hgt hpos
          simp [v, i, hpos, hneg]
    obtain ⟨σ, r, q, hcomp⟩ := tucker_cross_sphere (d + 1) m lam hlam_valid
    let zr := σ.vertex r
    let zq := σ.vertex q
    let u := scale zr
    let w := scale zq
    have huK : u ∈ K := hscale_K zr (σ.sum_natAbs_vertex r)
    have hwK : w ∈ K := hscale_K zq (σ.sum_natAbs_vertex q)
    have hdist_uw : dist u w < η := by
      have hle : dist u w ≤ (2 : ℝ) / (m + 1 : ℕ) := by
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        show |u j - w j| ≤ 2 / ((m + 1 : ℕ) : ℝ)
        have hsub : u j - w j = ((zr j : ℝ) - (zq j : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
          simp [u, w, scale, sub_div]
        rw [hsub, abs_div, abs_of_pos hm_pos]
        exact div_le_div_of_nonneg_right (σ.abs_vertex_sub_le_two r q j) hm_pos.le
      exact lt_of_le_of_lt hle hstep_lt
    have hdist_h : dist (h u) (h w) < δ := hη u huK w hwK hdist_uw
    let ir := (maxIdxSet u).min' (hmax_nonempty u)
    let iq := (maxIdxSet w).min' (hmax_nonempty w)
    have hir_mem : ir ∈ maxIdxSet u := Finset.min'_mem _ _
    have hiq_mem : iq ∈ maxIdxSet w := Finset.min'_mem _ _
    have hir_eq : |h u ir| = ‖h u‖ := (Finset.mem_filter.mp hir_mem).2
    have hiq_eq : |h w iq| = ‖h w‖ := (Finset.mem_filter.mp hiq_mem).2
    have hlam_r : lam zr = if 0 < h u ir then (ir.1 + 1 : ℤ) else -((ir.1 + 1 : ℤ)) := rfl
    have hlam_q : lam zq = if 0 < h w iq then (iq.1 + 1 : ℤ) else -((iq.1 + 1 : ℤ)) := rfl
    have hcomp' : lam zr + lam zq = 0 := hcomp
    rw [hlam_r, hlam_q] at hcomp'
    have hir_ge : δ ≤ |h u ir| := hir_eq ▸ hδ_le u huK
    have hiq_ge : δ ≤ |h w iq| := hiq_eq ▸ hδ_le w hwK
    have hcoord_le : |h u ir - h w ir| ≤ dist (h u) (h w) := by
      rw [dist_eq_norm]
      exact norm_le_pi_norm (h u - h w) ir
    split_ifs at hcomp' with hrpos hqpos hqpos
    · omega
    · have hi_eq : ir = iq := Fin.ext (by omega)
      rw [← hi_eq] at hiq_ge hqpos
      have hu_ge : δ ≤ h u ir := by rwa [abs_of_pos hrpos] at hir_ge
      have hw_le : h w ir ≤ -δ := by
        have hneg : h w ir ≤ 0 := le_of_not_gt hqpos
        rw [abs_of_nonpos hneg] at hiq_ge; linarith
      have hdiff : 2 * δ ≤ |h u ir - h w ir| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    · have hi_eq : ir = iq := Fin.ext (by omega)
      rw [← hi_eq] at hiq_ge hqpos
      have hu_le : h u ir ≤ -δ := by
        have hneg : h u ir ≤ 0 := le_of_not_gt hrpos
        rw [abs_of_nonpos hneg] at hir_ge; linarith
      have hw_ge : δ ≤ h w ir := by rwa [abs_of_pos hqpos] at hiq_ge
      have hdiff : 2 * δ ≤ |h u ir - h w ir| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    · omega

end chapter43.borsukUlam

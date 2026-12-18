/-
Copyright 2026 FormalBook contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AItoBit
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# Lattice paths and determinants of Pascal minors

The application on pp. 232–233 of Chapter 32. We prove the path-counting identity
by slicing the lattice into diagonals. At each slice multilinearity expands the
determinant as a sum over possible last steps. The determinants with a collision
vanish because two columns coincide. This is the cancellation in the
Lindström–Gessel–Viennot argument specialized to the Pascal lattice.
-/

namespace chapter32

open Finset Matrix

variable {n : ℕ}

/-- A square submatrix of Pascal's triangle, over the integers. -/
def pascalMinor (a b : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i j ↦ (a i).choose (b j)

/-- In reverse, a north step keeps the abscissa and an east step decreases it.
At zero there is just one possible predecessor. -/
def predecessors (x : ℕ) : Finset ℕ := {x - 1, x}

lemma mem_predecessors {x y : ℕ} : y ∈ predecessors x ↔ y ≤ x ∧ x ≤ y + 1 := by
  simp only [predecessors, mem_insert, mem_singleton]
  omega

/-- All possible ordered previous slices. -/
noncomputable def previousSlices (b : Fin n → ℕ) : Finset (Fin n → ℕ) := by
  classical
  exact (Fintype.piFinset fun i ↦ predecessors (b i)).filter StrictMono

lemma mem_previousSlices {b d : Fin n → ℕ} :
    d ∈ previousSlices b ↔ (∀ i, d i ∈ predecessors (b i)) ∧ StrictMono d := by
  classical
  simp only [previousSlices, mem_filter, Fintype.mem_piFinset]

lemma choose_sum_predecessors (a b : ℕ) (ha : 0 < a) :
    (a.choose b : ℤ) = ∑ d ∈ predecessors b, ((a - 1).choose d : ℤ) := by
  cases a with
  | zero => exact (Nat.not_lt_zero _ ha).elim
  | succ a =>
    cases b with
    | zero => simp [predecessors]
    | succ b => simp [predecessors, Nat.choose_succ_succ]

/-- Expand every column by Pascal's rule. Order can only be lost when two
adjacent paths meet, in which case the corresponding determinant vanishes. -/
theorem det_pascalMinor_step {a b : Fin n → ℕ} (ha : ∀ i, 0 < a i) (hb : StrictMono b) :
    (pascalMinor a b).det =
      ∑ d ∈ previousSlices b, (pascalMinor (fun i ↦ a i - 1) d).det := by
  classical
  let T := Fintype.piFinset fun i ↦ predecessors (b i)
  have hsub : previousSlices b ⊆ T := filter_subset _ _
  trans ∑ d ∈ T, (pascalMinor (fun i ↦ a i - 1) d).det
  · simp only [det_apply', pascalMinor, of_apply]
    rw [sum_comm (s := T)]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← mul_sum, ← prod_univ_sum (fun i ↦ predecessors (b i))
      (fun i x ↦ ((a (σ i) - 1).choose x : ℤ))]
    exact congrArg (_ * ·) (prod_congr rfl fun i _ ↦
      choose_sum_predecessors (a (σ i)) (b i) (ha _))
  · symm
    refine sum_subset hsub fun d hd hbad ↦ ?_
    have hstep := Fintype.mem_piFinset.mp hd
    by_cases h : Function.Injective d
    · exfalso
      refine hbad (mem_previousSlices.mpr ⟨hstep, ?_⟩)
      intro i j hij
      have hi := (mem_predecessors.mp (hstep i)).1
      have hj := (mem_predecessors.mp (hstep j)).2
      have hbij := hb hij
      exact lt_of_le_of_ne (by omega) (h.ne hij.ne)
    · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp h
      exact det_zero_of_column_eq hne fun k ↦ by simp [pascalMinor, heq]

lemma det_pascalMinor_zero {a b : Fin (n + 1) → ℕ} (ha : a 0 = 0) (hb : StrictMono b) :
    (pascalMinor a b).det = if b 0 = 0 then
      (pascalMinor (a ∘ Fin.succ) (b ∘ Fin.succ)).det else 0 := by
  rw [det_succ_row_zero, sum_eq_single 0]
  · by_cases h : b 0 = 0
    · simp [pascalMinor, ha, h, Fin.zero_succAbove, submatrix]
    · have hlt : a 0 < b 0 := ha.trans_lt (Nat.pos_of_ne_zero h)
      simp [pascalMinor, Nat.choose_eq_zero_of_lt hlt, h]
  · intro j _ hj
    have hlt : a 0 < b j := by
      rw [ha]
      exact lt_of_le_of_lt (Nat.zero_le _) (hb (Fin.pos_of_ne_zero hj))
    simp [pascalMinor, Nat.choose_eq_zero_of_lt hlt]
  · simp

lemma pred_strictMono {a : Fin (n + 1) → ℕ} (ha : StrictMono a) (h : a 0 ≠ 0) :
    StrictMono (fun i ↦ a i - 1) := by
  intro i j hij
  have hij' := ha hij
  have hi := ha.monotone (Fin.zero_le i)
  dsimp only
  omega

/-- A path is recorded by its abscissa on each diagonal `x + y = -t`, read
backwards. The source and step conditions force its value to stay zero after
the source, giving a unique representation even for a path of length zero.
Distinct paths must avoid each other only while both are active. -/
structure IsDisjointPaths (a b : Fin n → ℕ) (p : Fin n → ℕ → ℕ) : Prop where
  start : ∀ i, p i (a i) = 0
  finish : ∀ i, p i 0 = b i
  step : ∀ i t, p i (t + 1) ∈ predecessors (p i t)
  disjoint : ∀ i j, i ≠ j → ∀ t, t ≤ a i → t ≤ a j → p i t ≠ p j t

/-- Adjoin a stationary path of length zero. -/
def insertStationary (p : Fin n → ℕ → ℕ) : Fin (n + 1) → ℕ → ℕ :=
  Fin.cases (fun _ ↦ 0) p

private lemma insertStationary_injective : Function.Injective (insertStationary (n := n)) := by
  intro p q h
  funext i
  simpa [insertStationary] using congrFun h i.succ

/-- Extend all paths by one last step. -/
def prependSlice (b : Fin n → ℕ) (p : Fin n → ℕ → ℕ) (i : Fin n) : ℕ → ℕ
  | 0 => b i
  | t + 1 => p i t

private lemma prependSlice_injective (b : Fin n → ℕ) : Function.Injective (prependSlice b) := by
  intro p q h
  funext i t
  exact congrFun (congrFun h i) (t + 1)

open scoped Classical

/-- All disjoint systems from `(0,-aᵢ)` to `(bᵢ,-bᵢ)`. Either a zero-length
path must be removed or every path takes one backwards step. -/
noncomputable def pathSystems : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) →
    Finset (Fin n → ℕ → ℕ)
  | 0, _, _ => {fun _ _ ↦ 0}
  | n + 1, a, b =>
    if h : a 0 = 0 then
      if b 0 = 0 then
        (pathSystems (n := n) (a ∘ Fin.succ) (b ∘ Fin.succ)).image insertStationary
      else ∅
    else
      (previousSlices b).biUnion fun d ↦
        (pathSystems (fun i ↦ a i - 1) d).image (prependSlice b)
termination_by n a _ => (n, (List.ofFn a).headD 0)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · apply Prod.Lex.right
    simp only [List.ofFn_succ, List.headD_cons]
    omega

private lemma paths_zero {a b : Fin (n + 1) → ℕ} (h₁ : a 0 = 0) (h₂ : b 0 = 0)
    (hb : StrictMono b) (p : Fin (n + 1) → ℕ → ℕ) :
    IsDisjointPaths a b p ↔
      ∃ q, IsDisjointPaths (a ∘ Fin.succ) (b ∘ Fin.succ) q ∧ insertStationary q = p := by
  constructor
  · intro h
    refine ⟨p ∘ Fin.succ, ⟨fun i ↦ h.start i.succ, fun i ↦ h.finish i.succ,
      fun i ↦ h.step i.succ, fun i j hij ↦ h.disjoint _ _ ((Fin.succ_injective _).ne hij)⟩,
      ?_⟩
    funext i t
    cases i using Fin.cases with
    | zero =>
      have hz : p 0 t = 0 := by
        induction t with
        | zero => exact (h.finish _).trans h₂
        | succ t ih =>
          exact Nat.eq_zero_of_le_zero ((mem_predecessors.mp (h.step 0 t)).1.trans_eq ih)
      exact hz.symm
    | succ i => rfl
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Fin.cases rfl fun i ↦ hq.start i
    · exact Fin.cases h₂.symm fun i ↦ hq.finish i
    · exact Fin.cases (fun _ ↦ mem_predecessors.mpr ⟨le_rfl, Nat.zero_le _⟩) fun i ↦ hq.step i
    · intro i j hij t hi hj
      by_cases ht : t = 0
      · have hf : ∀ i, insertStationary q i 0 = b i := Fin.cases h₂.symm fun i ↦ hq.finish i
        rw [ht, hf, hf]
        exact hb.injective.ne hij
      cases i using Fin.cases with
      | zero => exact (ht (Nat.eq_zero_of_le_zero (hi.trans_eq h₁))).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (ht (Nat.eq_zero_of_le_zero (hj.trans_eq h₁))).elim
        | succ j => exact hq.disjoint i j (fun h ↦ hij (congrArg Fin.succ h)) t hi hj

private lemma paths_step {a b : Fin n → ℕ} (ha : ∀ i, 0 < a i) (hb : StrictMono b)
    (p : Fin n → ℕ → ℕ) :
    IsDisjointPaths a b p ↔ ∃ d ∈ previousSlices b,
      ∃ q, IsDisjointPaths (fun i ↦ a i - 1) d q ∧ prependSlice b q = p := by
  constructor
  · intro h
    let d := fun i ↦ p i 1
    have hs (i : Fin n) : d i ∈ predecessors (b i) := by
      rw [← h.finish]
      exact h.step _ _
    have hd : StrictMono d := by
      intro i j hij
      have hi := (mem_predecessors.mp (hs i)).1
      have hj := (mem_predecessors.mp (hs j)).2
      have hbij := hb hij
      exact lt_of_le_of_ne (by omega) (h.disjoint i j hij.ne 1 (ha i) (ha j))
    refine ⟨d, mem_previousSlices.mpr ⟨hs, hd⟩, fun i t ↦ p i (t + 1), ⟨?_, fun _ ↦ rfl,
      fun i t ↦ h.step i (t + 1), ?_⟩, ?_⟩
    · intro i
      rw [Nat.sub_add_cancel (ha i), h.start]
    · intro i j hij t hi hj
      exact h.disjoint i j hij _ (Nat.le_sub_iff_add_le (ha i) |>.mp hi)
        (Nat.le_sub_iff_add_le (ha j) |>.mp hj)
    · funext i t
      cases t with
      | zero => exact (h.finish i).symm
      | succ t => rfl
  · rintro ⟨d, hd, q, hq, rfl⟩
    refine ⟨?_, fun _ ↦ rfl, ?_, ?_⟩
    · intro i
      rw [← Nat.sub_add_cancel (ha i), prependSlice]
      exact hq.start i
    · intro i t
      cases t with
      | zero =>
        change q i 0 ∈ predecessors (b i)
        rw [hq.finish]
        exact (mem_previousSlices.mp hd).1 i
      | succ t => exact hq.step i t
    · intro i j hij t hi hj
      cases t with
      | zero => exact hb.injective.ne hij
      | succ t => exact hq.disjoint i j hij t (by omega) (by omega)

/-- The enumeration imposes exactly the endpoint, step and disjointness conditions. -/
theorem mem_pathSystems {a b : Fin n → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (p : Fin n → ℕ → ℕ) : p ∈ pathSystems a b ↔ IsDisjointPaths a b p := by
  induction n, a, b using pathSystems.induct with
  | case1 a b =>
    rw [pathSystems, mem_singleton]
    exact ⟨fun _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
      fun _ ↦ Subsingleton.elim _ _⟩
  | case2 n a b h₁ h₂ ih =>
    rw [pathSystems, dite_eq_left h₁, ite_eq_left h₂, mem_image, paths_zero h₁ h₂ hb]
    simp only [ih (ha.comp Fin.strictMono_succ) (hb.comp Fin.strictMono_succ)]
  | case3 n a b h₁ h₂ =>
    rw [pathSystems, dite_eq_left h₁, ite_eq_right h₂]
    exact ⟨fun h ↦ (notMem_empty _ h).elim, fun h ↦
      (h₂ ((h.finish 0).symm.trans (h₁ ▸ h.start 0))).elim⟩
  | case4 n a b h ih =>
    have hpos : ∀ i, 0 < a i := fun i ↦
      lt_of_lt_of_le (Nat.pos_of_ne_zero h) (ha.monotone (Fin.zero_le i))
    rw [pathSystems, dite_eq_right h, mem_biUnion, paths_step hpos hb]
    apply exists_congr
    intro d
    refine and_congr_right fun hd ↦ ?_
    simp only [mem_image, ih d (pred_strictMono ha h) (mem_previousSlices.mp hd).2]

lemma card_pathSystems_step {a b : Fin (n + 1) → ℕ} (ha : StrictMono a) (h : a 0 ≠ 0) :
    #(pathSystems a b) =
      ∑ d ∈ previousSlices b, #(pathSystems (fun i ↦ a i - 1) d) := by
  rw [pathSystems, dite_eq_right h, card_biUnion]
  · exact sum_congr rfl fun _ _ ↦ card_image_of_injective _ (prependSlice_injective b)
  · intro d hd e he hne
    refine disjoint_left.mpr fun s hs ht ↦ ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    obtain ⟨q, hq, heq⟩ := mem_image.mp ht
    have hqp := prependSlice_injective b heq
    subst q
    have hm := pred_strictMono ha h
    have hp' := (mem_pathSystems hm (mem_previousSlices.mp hd).2 p).mp hp
    have hq' := (mem_pathSystems hm (mem_previousSlices.mp he).2 p).mp hq
    exact hne (funext fun i ↦ (hp'.finish i).symm.trans (hq'.finish i))

/-- The binomial determinant counts vertex-disjoint systems of lattice paths. -/
theorem det_pascalMinor_eq_card {a b : Fin n → ℕ} (ha : StrictMono a) (hb : StrictMono b) :
    (pascalMinor a b).det = #(pathSystems a b) := by
  induction n, a, b using pathSystems.induct with
  | case1 a b => simp [pathSystems, det_isEmpty]
  | case2 n a b h₁ h₂ ih =>
    rw [det_pascalMinor_zero h₁ hb, ite_eq_left h₂, pathSystems, dite_eq_left h₁, ite_eq_left h₂,
      card_image_of_injective _ insertStationary_injective]
    exact ih (ha.comp Fin.strictMono_succ) (hb.comp Fin.strictMono_succ)
  | case3 n a b h₁ h₂ =>
    rw [det_pascalMinor_zero h₁ hb, ite_eq_right h₂, pathSystems, dite_eq_left h₁, ite_eq_right h₂]
    simp
  | case4 n a b h ih =>
    have hpos : ∀ i, 0 < a i := fun i ↦
      lt_of_lt_of_le (Nat.pos_of_ne_zero h) (ha.monotone (Fin.zero_le i))
    rw [det_pascalMinor_step hpos hb, card_pathSystems_step ha h, Nat.cast_sum]
    exact sum_congr rfl fun d hd ↦ ih d (pred_strictMono ha h) (mem_previousSlices.mp hd).2

/-- There is a system exactly when every source can reach its own target.
For the reverse implication, go west only when the remaining length forces it. -/
theorem pathSystems_nonempty_iff {a b : Fin n → ℕ} (ha : StrictMono a) (hb : StrictMono b) :
    (pathSystems a b).Nonempty ↔ ∀ i, b i ≤ a i := by
  induction n, a, b using pathSystems.induct with
  | case1 a b => simp [pathSystems]
  | case2 n a b h₁ h₂ ih =>
    rw [pathSystems, dite_eq_left h₁, ite_eq_left h₂, image_nonempty, Fin.forall_fin_succ, h₂, h₁,
      and_iff_right le_rfl]
    exact ih (ha.comp Fin.strictMono_succ) (hb.comp Fin.strictMono_succ)
  | case3 n a b h₁ h₂ =>
    rw [pathSystems, dite_eq_left h₁, ite_eq_right h₂, Fin.forall_fin_succ]
    simp [h₁, h₂]
  | case4 n a b h ih =>
    rw [pathSystems, dite_eq_right h, biUnion_nonempty]
    have ha' := pred_strictMono ha h
    constructor
    · rintro ⟨d, hd, hn⟩ i
      obtain ⟨hstep, hmono⟩ := mem_previousSlices.mp hd
      have hi : d i ≤ a i - 1 := (ih d ha' hmono).mp (image_nonempty.mp hn) i
      have hi' := (mem_predecessors.mp (hstep i)).2
      have hlo := ha.monotone (Fin.zero_le i)
      omega
    · intro hle
      let d := fun i ↦ min (b i) (a i - 1)
      have hd : StrictMono d := by
        intro i j hij
        have h₁ := hb hij
        have h₂ := ha' hij
        dsimp only [d] at *
        omega
      refine ⟨d, mem_previousSlices.mpr ⟨?_, hd⟩, image_nonempty.mpr ?_⟩
      · intro i
        rw [mem_predecessors]
        have := hle i
        dsimp only [d]
        omega
      · exact (ih d ha' hd).mpr fun i ↦ min_le_right _ _

/-- All minors of Pascal's triangle are nonnegative. -/
theorem det_pascalMinor_nonneg {a b : Fin n → ℕ} (ha : StrictMono a) (hb : StrictMono b) :
    0 ≤ (pascalMinor a b).det := by
  rw [det_pascalMinor_eq_card ha hb]
  exact Int.natCast_nonneg _

/-- The sharp criterion for a vanishing minor. -/
theorem det_pascalMinor_eq_zero_iff {a b : Fin n → ℕ} (ha : StrictMono a) (hb : StrictMono b) :
    (pascalMinor a b).det = 0 ↔ ∃ i, a i < b i := by
  rw [det_pascalMinor_eq_card ha hb, Int.natCast_eq_zero, ← not_ne_iff,
    ← Nat.pos_iff_ne_zero, card_pos,
    pathSystems_nonempty_iff ha hb]
  simp

/-- The single-path case. There are `a.choose b` paths with `a` steps ending
at abscissa `b`, including zero paths when `a < b`. -/
theorem card_latticePaths (a b : ℕ) :
    #(pathSystems (n := 1) (fun _ ↦ a) (fun _ ↦ b)) = a.choose b := by
  have h (x : ℕ) : StrictMono (fun _ : Fin 1 ↦ x) := by
    intro i j hij
    exact (hij.ne (Subsingleton.elim i j)).elim
  have heq := det_pascalMinor_eq_card (h a) (h b)
  rw [det_fin_one] at heq
  exact Int.ofNat_inj.mp heq.symm

/-- The example on pp. 232–233 has 66 systems of disjoint paths. -/
theorem det_pascalMinor_example :
    (pascalMinor ![3, 4, 6] ![1, 3, 4]).det = 66 := by
  rw [det_fin_three]
  decide

/-- Even if the target assignment is arbitrary, vertex-disjointness forces it
to be the identity. Here `p i t` is the abscissa on the diagonal `x + y = -t`,
so equality at a common time means equality of the two vertices. -/
theorem disjointPaths_perm_eq_one {a b : Fin n → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (σ : Equiv.Perm (Fin n)) (p : Fin n → ℕ → ℕ)
    (hstart : ∀ i, p i (a i) = 0) (hend : ∀ i, p i 0 = b (σ i))
    (hstep : ∀ i t, t < a i → p i (t + 1) ∈ predecessors (p i t))
    (hdisj : ∀ i j, i ≠ j → ∀ t, t ≤ a i → t ≤ a j → p i t ≠ p j t) :
    σ = 1 := by
  have hσ : StrictMono σ := by
    intro i j hij
    apply hb.lt_iff_lt.mp
    rw [← hend i, ← hend j]
    have hlt := ha hij
    have h : ∀ t, t ≤ a i → p i t < p j t := by
      intro t ht
      induction ht using Nat.decreasingInduction with
      | self =>
        exact lt_of_le_of_ne (by rw [hstart]; exact Nat.zero_le _)
          (hdisj i j hij.ne _ le_rfl hlt.le)
      | of_succ t ht ih =>
        have hi := (mem_predecessors.mp (hstep i t ht)).2
        have hj := (mem_predecessors.mp (hstep j t (lt_trans ht hlt))).1
        exact lt_of_le_of_ne (by omega) (hdisj i j hij.ne t (by omega) (by omega))
    exact h 0 (Nat.zero_le _)
  exact Equiv.ext (fun i ↦ congrFun hσ.eq_id i)

/-- Count the systems in the illustrated grid using its determinant. -/
theorem card_pathSystems_example :
    #(pathSystems ![3, 4, 6] ![1, 3, 4]) = 66 := by
  have ha : StrictMono ![3, 4, 6] := Fin.strictMono_iff_lt_succ.mpr (by decide)
  have hb : StrictMono ![1, 3, 4] := Fin.strictMono_iff_lt_succ.mpr (by decide)
  exact Int.ofNat_inj.mp ((det_pascalMinor_eq_card ha hb).symm.trans det_pascalMinor_example)

end chapter32

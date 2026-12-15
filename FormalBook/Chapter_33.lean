/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cayley's formula for the number of trees

Each of the four approaches in Chapter 33 gives a proof of Cayley's formula.
We use parent maps throughout. The roots are the fixed points and every parent
chain must terminate at a root. Forgetting the parent pointers gives an ordinary
undirected graph, with one prescribed root per component.

* `cayley` follows Avron and Dershowitz. Cutting at a marked non-root gives
  the double count in equation (3), and relabeling gives the count for a
  prescribed set of roots, including the boundary cases.
* `forestNumber_recursion` and `forestNumber_by_recursion` give the Riordan–Rényi
  proof of equations (1) and (2) by root deletion and binomial expansion.
* `matrix_tree` proves Kirchhoff's theorem by multilinearity of the determinant
  in the Laplacian rows. This replaces the Binet–Cauchy step in the book.
  `cayley_matrix_tree` evaluates the cofactor for the complete graph.
* `joyalEquiv` and `cayley_joyal` give Joyal's bijection. The labels of the
  periodic points in sorted order determine the path between the marked ends.

## Reference

M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, sixth edition, pp. 235–240.
-/

open Finset Function SimpleGraph

namespace chapter33

variable {V : Type*} {f : V → V} {x r s : V}

/-- Following the parent pointers from `x` ends at the fixed point `r`. -/
inductive EndsAt (f : V → V) : V → V → Prop
  | root {r : V} (h : f r = r) : EndsAt f r r
  | step {x r : V} (h : EndsAt f (f x) r) : EndsAt f x r

/-- Each component has a root and every parent chain terminates. -/
def IsForest (f : V → V) : Prop := ∀ x, ∃ r, EndsAt f x r

lemma EndsAt.fixed (h : EndsAt f x r) : f r = r := by
  induction h with
  | root he => exact he
  | step _ ih => exact ih

lemma EndsAt.next (h : EndsAt f x r) : EndsAt f (f x) r := by
  cases h with
  | root he => rw [he]; exact .root he
  | step h => exact h

lemma EndsAt.forward {P : V → Prop} (h : EndsAt f x r) (hx : P x)
    (step : ∀ y, P y → P (f y)) : P r := by
  induction h with
  | root _ => exact hx
  | step _ ih => exact ih (step _ hx)

lemma EndsAt.eq_of_fixed (h : EndsAt f x r) (hx : f x = x) : r = x :=
  h.forward (P := (· = x)) rfl (by rintro _ rfl; exact hx)

lemma EndsAt.unique (h : EndsAt f x r) (h' : EndsAt f x s) : r = s :=
  (h.forward (P := fun y => EndsAt f y s) h' (fun _ hy => hy.next)).eq_of_fixed h.fixed
    |>.symm

/-- The root of a vertex in a rooted forest. -/
noncomputable def rootOf (f : V → V) (x : V) : V := by
  classical
  exact if h : ∃ r, EndsAt f x r then h.choose else x

lemma IsForest.endsAt (hf : IsForest f) (x : V) : EndsAt f x (rootOf f x) := by
  rw [rootOf, dite_eq_left (hf x)]
  exact (hf x).choose_spec

section Counting

variable [DecidableEq V]

/-- Changing only the parent of `x` preserves termination if the modified chain
from `x` itself terminates. -/
lemma IsForest.update_of_terminates (hf : IsForest f) {v : V}
    (hx : ∃ r, EndsAt (update f x v) x r) : IsForest (update f x v) := by
  intro y
  obtain ⟨r, hr⟩ := hf y
  induction hr with
  | @root y he =>
    by_cases h : y = x
    · exact h.symm ▸ hx
    · exact ⟨y, .root (by rwa [update_of_ne h])⟩
  | @step y r _ ih =>
    by_cases h : y = x
    · exact h.symm ▸ hx
    · obtain ⟨s, hs⟩ := ih
      exact ⟨s, .step (by rwa [update_of_ne h])⟩

/-- Cutting the edge from `x` to its parent leaves that parent outside the new
component of `x`. Otherwise the new component is closed under the old parent map
and contains no old root. -/
lemma IsForest.cut (hf : IsForest f) (hx : f x ≠ x) :
    IsForest (update f x x) ∧ rootOf (update f x x) (f x) ≠ x := by
  have hc : EndsAt (update f x x) x x := .root (update_self ..)
  have hg := hf.update_of_terminates ⟨x, hc⟩
  refine ⟨hg, fun he => ?_⟩
  have hp := hg.endsAt (f x)
  rw [he] at hp
  obtain ⟨r, hr⟩ := hf x
  have hclosed : EndsAt (update f x x) r x := by
    refine hr.forward (P := fun y => EndsAt (update f x x) y x) hc fun y hy => ?_
    by_cases hyx : y = x
    · rwa [hyx]
    · simpa only [update_of_ne hyx] using hy.next
  have hrx : r ≠ x := by rintro rfl; exact hx hr.fixed
  exact hrx (hclosed.eq_of_fixed (by rw [update_of_ne hrx, hr.fixed])).symm

/-- Attach the component rooted at `x` to any vertex outside that component. -/
lemma IsForest.attach (hf : IsForest f) {v : V} (hx : f x = x) (hv : rootOf f v ≠ x) :
    IsForest (update f x v) := by
  have lift : ∀ {y r}, EndsAt f y r → r ≠ x → EndsAt (update f x v) y r := by
    intro y r hy
    induction hy with
    | root he =>
      intro h
      exact .root (by rwa [update_of_ne h])
    | @step y r hy ih =>
      intro h
      have hyx : y ≠ x := by
        rintro rfl
        exact h ((EndsAt.step hy).eq_of_fixed hx)
      exact .step (by rw [update_of_ne hyx]; exact ih h)
  exact hf.update_of_terminates ⟨_, .step (by rw [update_self]; exact lift (hf.endsAt v) hv)⟩

variable [Fintype V] {k : ℕ}

/-- The fixed points of the parent map are the roots. -/
def roots (f : V → V) : Finset V := {x | f x = x}

@[simp] lemma mem_roots : x ∈ roots f ↔ f x = x := by simp [roots]

/-- Rooted forests on the labeled vertex set `V` with `k` roots. -/
noncomputable def forests (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Finset (V → V) := by
  classical
  exact {f | IsForest f ∧ #(roots f) = k}

@[simp] lemma mem_forests : f ∈ forests V k ↔ IsForest f ∧ #(roots f) = k := by
  simp [forests]

lemma roots_cut (f : V → V) (x : V) : roots (update f x x) = insert x (roots f) := by
  ext y
  by_cases h : y = x <;> simp [h]

lemma roots_attach (f : V → V) {v : V} (hv : v ≠ x) :
    roots (update f x v) = (roots f).erase x := by
  ext y
  by_cases h : y = x
  · simp [h, hv]
  · simp [h]

private lemma cut_mem (hf : f ∈ forests V k) (hx : x ∈ (roots f)ᶜ) :
    update f x x ∈ forests V (k + 1) ∧
      x ∈ (roots (update f x x)).erase (rootOf (update f x x) (f x)) := by
  obtain ⟨h, hk⟩ := mem_forests.mp hf
  have hn := mem_compl.mp hx
  obtain ⟨hg, hr⟩ := h.cut (mt mem_roots.mpr hn)
  refine ⟨mem_forests.mpr ⟨hg, ?_⟩, mem_erase.mpr ⟨hr.symm, ?_⟩⟩
  · rw [roots_cut, card_insert_of_notMem hn, hk]
  · simp

private lemma attach_mem {v : V} (hf : f ∈ forests V (k + 1))
    (hx : x ∈ (roots f).erase (rootOf f v)) :
    update f x v ∈ forests V k ∧ x ∈ (roots (update f x v))ᶜ := by
  obtain ⟨h, hk⟩ := mem_forests.mp hf
  obtain ⟨hr, hx⟩ := mem_erase.mp hx
  have hv : v ≠ x := by
    rintro rfl
    exact hr ((h.endsAt v).eq_of_fixed (mem_roots.mp hx)).symm
  have hg := h.attach (mem_roots.mp hx) hr.symm
  refine ⟨mem_forests.mpr ⟨hg, ?_⟩, ?_⟩
  · rw [roots_attach f hv, card_erase_of_mem hx, hk, Nat.add_sub_cancel]
  · simp [hv]

/-- Equation (3). Mark a non-root `x` and cut the edge to its parent `v`.
In the new forest, `x` is one of the `k` roots distinct from the root of `v`. -/
theorem double_counting (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    (Fintype.card V - k) * #(forests V k) =
      k * Fintype.card V * #(forests V (k + 1)) := by
  let cuts : Finset (Σ _ : V → V, V) := (forests V k).sigma fun f => (roots f)ᶜ
  let joins : Finset (Σ _ : V → V, Σ _ : V, V) :=
    (forests V (k + 1)).sigma fun g => univ.sigma fun v => (roots g).erase (rootOf g v)
  have hc : #cuts = (Fintype.card V - k) * #(forests V k) := by
    dsimp only [cuts]
    rw [card_sigma]
    calc
      _ = ∑ _ ∈ forests V k, (Fintype.card V - k) := by
        exact sum_congr rfl fun f hf => by rw [card_compl, (mem_forests.mp hf).2]
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hj : #joins = k * Fintype.card V * #(forests V (k + 1)) := by
    dsimp only [joins]
    rw [card_sigma]
    calc
      _ = ∑ _ ∈ forests V (k + 1), ∑ _ : V, k := by
        refine sum_congr rfl fun f hf => ?_
        rw [card_sigma]
        refine sum_congr rfl fun v _ => ?_
        obtain ⟨h, hk⟩ := mem_forests.mp hf
        rw [card_erase_of_mem (mem_roots.mpr (h.endsAt v).fixed), hk, Nat.add_sub_cancel]
      _ = _ := by simp only [sum_const, card_univ, smul_eq_mul]; ring
  rw [← hc, ← hj]
  refine card_bij' (fun ⟨f, x⟩ _ => ⟨update f x x, f x, x⟩)
    (fun ⟨g, v, x⟩ _ => ⟨update g x v, x⟩) ?_ ?_ ?_ ?_
  · rintro ⟨f, x⟩ h
    simpa only [cuts, joins, mem_sigma, mem_univ, true_and] using
      cut_mem (mem_sigma.mp h).1 (mem_sigma.mp h).2
  · rintro ⟨g, v, x⟩ h
    simp only [cuts, joins, mem_sigma, mem_univ, true_and] at h ⊢
    exact attach_mem h.1 h.2
  · rintro ⟨f, x⟩ _
    simp [update_idem]
  · rintro ⟨g, v, x⟩ h
    have hx : g x = x := mem_roots.mp (mem_erase.mp (mem_sigma.mp (mem_sigma.mp h).2).2).2
    simp [update_idem, update_eq_self_iff, hx]

/-- If every vertex is a root, no edges can be present. -/
theorem forests_top (V : Type*) [Fintype V] [DecidableEq V] :
    forests V (Fintype.card V) = {id} := by
  ext f
  rw [mem_forests, mem_singleton, card_eq_iff_eq_univ]
  constructor
  · intro h
    exact funext fun x => mem_roots.mp (by rw [h.2]; exact mem_univ x)
  · rintro rfl
    exact ⟨fun x => ⟨x, .root rfl⟩, by ext; simp⟩

/-- The number `F(n,k)` of labeled rooted forests with `k` components. -/
theorem card_forests (V : Type*) [Fintype V] [DecidableEq V] (hk : 0 < k)
    (hkn : k ≤ Fintype.card V) :
    #(forests V k) = (Fintype.card V - 1).choose (k - 1) *
      Fintype.card V ^ (Fintype.card V - k) := by
  induction hkn using Nat.decreasingInduction with
  | self => simp [forests_top]
  | of_succ k h ih =>
    have hchoose : (Fintype.card V - 1).choose k * k =
        (Fintype.card V - 1).choose (k - 1) * (Fintype.card V - k) := by
      simpa only [show k - 1 + 1 = k by omega,
        show Fintype.card V - 1 - (k - 1) = Fintype.card V - k by omega] using
        Nat.choose_succ_right_eq (Fintype.card V - 1) (k - 1)
    have hpow : Fintype.card V ^ (Fintype.card V - k) =
        Fintype.card V ^ (Fintype.card V - (k + 1)) * Fintype.card V := by
      rw [← pow_succ, show Fintype.card V - (k + 1) + 1 = Fintype.card V - k by omega]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card V - k by omega)
    rw [double_counting, ih (by omega), Nat.add_sub_cancel, hpow]
    calc
      _ = ((Fintype.card V - 1).choose k * k) * Fintype.card V *
          Fintype.card V ^ (Fintype.card V - (k + 1)) := by ring
      _ = _ := by rw [hchoose]; ring

omit [Fintype V] [DecidableEq V] in
lemma IsForest.relabel {W : Type*} (hf : IsForest f) (e : V ≃ W) : IsForest (e.conj f) := by
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨r, hr⟩ := hf y
  refine ⟨e r, ?_⟩
  induction hr with
  | root h => exact .root (by simp [h])
  | step _ ih => exact .step (by simpa using ih)

lemma roots_relabel {W : Type*} [Fintype W] [DecidableEq W] (e : V ≃ W)
    (f : V → V) :
    roots (e.conj f) = (roots f).map e.toEmbedding := by
  ext x
  rw [mem_map_equiv, mem_roots, mem_roots, Equiv.conj_apply, ← Equiv.eq_symm_apply]

/-- The specific labels chosen as roots do not affect the count. -/
lemma card_forests_relabel (A B : Finset V) (h : #A = #B) (k : ℕ) :
    #{f ∈ forests V k | roots f = A} = #{f ∈ forests V k | roots f = B} := by
  obtain ⟨e, rfl⟩ := Equiv.Perm.exists_map_finset_eq A B h
  refine card_equiv e.conj fun f => ?_
  have hiff : IsForest (e.conj f) ↔ IsForest f := by
    refine ⟨fun hf => ?_, fun hf => hf.relabel e⟩
    simpa only [← Equiv.conj_symm, Equiv.symm_apply_apply] using hf.relabel e.symm
  simp only [mem_filter, mem_forests, hiff, roots_relabel, card_map, map_inj]

/-- Partition the rooted forests according to their root sets. -/
lemma card_forests_by_roots (A : Finset V) :
    #(forests V #A) =
      (Fintype.card V).choose #A * #{f ∈ forests V #A | roots f = A} := by
  have hm : Set.MapsTo (roots (V := V)) (forests V #A)
      (powersetCard #A (univ : Finset V) : Set (Finset V)) :=
    fun f hf => mem_powersetCard.mpr ⟨subset_univ _, (mem_forests.mp hf).2⟩
  calc
    _ = ∑ B ∈ powersetCard #A (univ : Finset V), #{f ∈ forests V #A | roots f = B} :=
      card_eq_sum_card_fiberwise hm
    _ = ∑ _ ∈ powersetCard #A (univ : Finset V), #{f ∈ forests V #A | roots f = A} :=
      sum_congr rfl fun B hB => card_forests_relabel B A (mem_powersetCard.mp hB).2 _
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard, card_univ]

/-- Equation (2), for a nonempty proper set of prescribed roots.
For the boundary case with all vertices roots see `forests_top`. -/
theorem card_forests_with_roots (A : Finset V) (hA : A.Nonempty)
    (h : #A < Fintype.card V) :
    #{f ∈ forests V #A | roots f = A} =
      #A * Fintype.card V ^ (Fintype.card V - #A - 1) := by
  have hp := card_pos.mpr hA
  have hid : Fintype.card V * (Fintype.card V - 1).choose (#A - 1) =
      (Fintype.card V).choose #A * #A := by
    simpa only [show Fintype.card V - 1 + 1 = Fintype.card V by omega,
      show #A - 1 + 1 = #A by omega] using
      Nat.add_one_mul_choose_eq (Fintype.card V - 1) (#A - 1)
  apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos h.le)
  rw [← card_forests_by_roots, card_forests V hp h.le, ← mul_assoc, ← hid,
    mul_comm (Fintype.card V), mul_assoc, ← pow_succ',
    show Fintype.card V - #A - 1 + 1 = Fintype.card V - #A by omega]

end Counting

/-! ### Forgetting the parent pointers -/

/-- The simple graph obtained by forgetting loops and edge directions. -/
def parentGraph (f : V → V) : SimpleGraph V := fromRel fun x y => f x = y

lemma EndsAt.reachable (h : EndsAt f x r) : (parentGraph f).Reachable x r := by
  induction h with
  | root _ => exact .rfl
  | @step y r _ ih =>
    by_cases h : y = f y
    · exact h.symm ▸ ih
    · exact (Adj.reachable (G := parentGraph f) (u := y) (v := f y)
        ⟨h, Or.inl rfl⟩).trans ih

lemma IsForest.rootOf_eq_of_reachable (hf : IsForest f) {y : V}
    (h : (parentGraph f).Reachable x y) : rootOf f x = rootOf f y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    refine Eq.trans ?_ ih
    rcases hab.2 with he | he
    · exact (hf.endsAt a).next.unique (he.symm ▸ hf.endsAt b)
    · exact ((hf.endsAt b).next.unique (he.symm ▸ hf.endsAt a)).symm

/-- Each parent edge is a bridge, by the cut operation in the double count. -/
lemma IsForest.parent_isBridge (hf : IsForest f) (hx : f x ≠ x) :
    (parentGraph f).IsBridge s(x, f x) := by
  classical
  have hle : (parentGraph f).deleteEdges {s(x, f x)} ≤ parentGraph (update f x x) := by
    intro a b hab
    obtain ⟨⟨hne, hor⟩, hdel⟩ := deleteEdges_adj.mp hab
    refine ⟨hne, ?_⟩
    rcases hor with ha | hb
    · have hax : a ≠ x := by
        rintro rfl
        exact hdel (by simp [ha])
      exact Or.inl (by simpa [hax] using ha)
    · have hbx : b ≠ x := by
        rintro rfl
        exact hdel (by simp [hb, Sym2.eq_swap])
      exact Or.inr (by simpa [hbx] using hb)
  obtain ⟨hg, hne⟩ := hf.cut hx
  refine isBridge_iff.mpr fun h => hne ?_
  exact (hg.rootOf_eq_of_reachable (h.mono hle).symm).trans
    ((hg.endsAt x).eq_of_fixed (update_self ..))

lemma IsForest.isAcyclic (hf : IsForest f) : (parentGraph f).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr fun x y h => ?_
  rcases h.2 with he | he
  · subst y
    exact hf.parent_isBridge h.ne.symm
  · subst x
    rw [Sym2.eq_swap]
    exact hf.parent_isBridge h.ne

/-- An undirected forest with one vertex of the prescribed set in each component. -/
def RootedAt (G : SimpleGraph V) (A : Finset V) : Prop :=
  G.IsAcyclic ∧ ∀ x, ∃! r, r ∈ A ∧ G.Reachable x r

lemma IsForest.rootedAt [Fintype V] [DecidableEq V] (hf : IsForest f) :
    RootedAt (parentGraph f) (roots f) := by
  refine ⟨hf.isAcyclic, fun x => ⟨_, ⟨mem_roots.mpr (hf.endsAt x).fixed,
    (hf.endsAt x).reachable⟩, fun y hy => ?_⟩⟩
  exact ((hf.endsAt y).eq_of_fixed (mem_roots.mp hy.1)).symm.trans
    (hf.rootOf_eq_of_reachable hy.2.symm)

/-- A chain that terminates cannot contain a nontrivial two-cycle. -/
lemma EndsAt.eq_of_two_cycle (h : EndsAt f x r) (he : f (f x) = x) : f x = x := by
  induction h with
  | root hx => exact hx
  | step _ ih => exact (ih (congrArg f he)).symm.trans he

/-- A fixed root set determines the orientation of every edge of a forest. -/
lemma IsForest.parentGraph_inj [Fintype V] [DecidableEq V] {g : V → V}
    (hf : IsForest f) (hr : roots f = roots g) (he : parentGraph f = parentGraph g) :
    f = g := by
  funext x
  obtain ⟨r, h⟩ := hf x
  induction h with
  | @root y hy =>
    have : y ∈ roots g := hr ▸ mem_roots.mpr hy
    exact hy.trans (mem_roots.mp this).symm
  | @step y r h ih =>
    by_cases hy : f y = y
    · have : y ∈ roots g := hr ▸ mem_roots.mpr hy
      exact hy.trans (mem_roots.mp this).symm
    have ha : (parentGraph g).Adj y (f y) := he ▸
      (show (parentGraph f).Adj y (f y) from ⟨Ne.symm hy, Or.inl rfl⟩)
    rcases ha.2 with ha | ha
    · exact ha.symm
    · exact (hy ((EndsAt.step h).eq_of_two_cycle (ih.trans ha))).elim

/-- Orient an undirected forest toward its prescribed roots. Each non-root points
to a neighbor closer to its root. The resulting subgraph has the same components,
so by acyclicity it has all the original edges. -/
theorem RootedAt.exists_parent [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} (h : RootedAt G A) :
    ∃ f, IsForest f ∧ roots f = A ∧ parentGraph f = G := by
  choose R hR hu using fun x => show ∃ r, _ ∧ ∀ y, _ → y = r from h.2 x
  have hc : ∀ {x y}, G.Reachable x y → R x = R y :=
    fun {x y} hxy => hu y _ ⟨(hR x).1, hxy.symm.trans (hR x).2⟩
  let d (x : V) := G.dist x (R x)
  have step : ∀ x, ∃ y, (x ∈ A ∧ y = x) ∨ (x ∉ A ∧ G.Adj x y ∧ d y < d x) := by
    intro x
    by_cases hx : x ∈ A
    · exact ⟨x, Or.inl ⟨hx, rfl⟩⟩
    have hne : x ≠ R x := fun he => hx (he.symm ▸ (hR x).1)
    obtain ⟨p, hp⟩ := (hR x).2.exists_walk_length_eq_dist
    have hn := Walk.not_nil_of_ne (p := p) hne
    have ha := p.adj_snd hn
    refine ⟨p.snd, Or.inr ⟨hx, ha, ?_⟩⟩
    dsimp only [d]
    rw [← hc ha.reachable, ← hp, ← p.length_tail_add_one hn]
    exact Nat.lt_succ_of_le (dist_le p.tail)
  choose f hs using step
  have hf : IsForest f := by
    intro x
    induction hn : d x using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases hs x with ⟨_, hx⟩ | ⟨_, _, hlt⟩
      · exact ⟨x, .root hx⟩
      · obtain ⟨r, hr⟩ := ih (d (f x)) (hn ▸ hlt) (f x) rfl
        exact ⟨r, .step hr⟩
  have hr : roots f = A := by
    ext x
    rw [mem_roots]
    rcases hs x with ⟨hx, he⟩ | ⟨hx, ha, _⟩
    · exact iff_of_true he hx
    · exact iff_of_false ha.ne.symm hx
  have hsub : parentGraph f ≤ G := by
    have hadj : ∀ x, f x ≠ x → G.Adj x (f x) := by
      intro x hx
      exact ((hs x).resolve_left fun he => hx he.2).2.1
    intro x y hxy
    rcases hxy.2 with he | he
    · subst y
      exact hadj x hxy.ne.symm
    · subst x
      exact (hadj y hxy.ne).symm
  have reach : ∀ x, (parentGraph f).Reachable x (R x) := by
    intro x
    have hp := (hf.endsAt x).reachable
    have hm : rootOf f x ∈ A := hr ▸ mem_roots.mpr (hf.endsAt x).fixed
    rw [← hu x _ ⟨hm, hp.mono hsub⟩]
    exact hp
  have hreach : (parentGraph f).Reachable = G.Reachable := by
    funext x y
    refine propext ⟨fun hxy => hxy.mono hsub, fun hxy => ?_⟩
    exact (reach x).trans ((hc hxy).symm ▸ (reach y).symm)
  have hmax := (maximal_isAcyclic_iff_reachable_eq hsub hf.isAcyclic).mpr hreach
  exact ⟨f, hf, hr, le_antisymm hsub (hmax.le_of_ge ⟨le_rfl, h.1⟩ hsub)⟩

/-- Count undirected labeled forests with exactly one prescribed root per tree
by forgetting the orientation of a parent map. -/
theorem card_rootedAt_eq [Fintype V] [DecidableEq V] (A : Finset V) :
    Nat.card {G : SimpleGraph V // RootedAt G A} =
      #{f ∈ forests V #A | roots f = A} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  refine card_bij (fun f _ => parentGraph f) ?_ ?_ ?_
  · intro f hf
    obtain ⟨h, rfl⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_univ _, (mem_forests.mp h).1.rootedAt⟩
  · intro f hf g hg he
    obtain ⟨h, hA⟩ := mem_filter.mp hf
    exact (mem_forests.mp h).1.parentGraph_inj (hA.trans (mem_filter.mp hg).2.symm) he
  · intro G hG
    obtain ⟨f, hf, hA, he⟩ := RootedAt.exists_parent (mem_filter.mp hG).2
    exact ⟨f, mem_filter.mpr ⟨mem_forests.mpr ⟨hf, congrArg card hA⟩, hA⟩, he⟩

/-- **Cayley's forest formula** (equation (2)). The vertices of `A` must occur in
different components and each component must contain one of them. When every
vertex is a root, there is a single forest, including on the empty vertex set. -/
theorem card_rootedAt [Fintype V] (A : Finset V) :
    Nat.card {G : SimpleGraph V // RootedAt G A} =
      if #A = Fintype.card V then 1 else #A * Fintype.card V ^ (Fintype.card V - #A - 1) := by
  classical
  rw [card_rootedAt_eq]
  split
  next h =>
    obtain rfl := A.eq_univ_of_card h
    simp [forests_top, filter_singleton, roots]
  next h =>
    have hlt : #A < Fintype.card V := lt_of_le_of_ne (card_le_univ A) h
    rcases A.eq_empty_or_nonempty with rfl | hA
    · obtain ⟨x⟩ := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hlt)
      rw [card_empty, zero_mul, card_eq_zero]
      refine eq_empty_iff_forall_notMem.mpr fun f hf => ?_
      obtain ⟨hf, he⟩ := mem_filter.mp hf
      have hm := mem_roots.mpr (((mem_forests.mp hf).1.endsAt x).fixed)
      rw [he] at hm
      exact notMem_empty _ hm
    · exact card_forests_with_roots A hA hlt

lemma rootedAt_singleton_iff (G : SimpleGraph V) (r : V) :
    RootedAt G {r} ↔ G.IsTree := by
  constructor
  · intro h
    have hr : ∀ x, G.Reachable x r := by
      intro x
      obtain ⟨y, ⟨hy, hxy⟩, _⟩ := h.2 x
      rwa [← mem_singleton.mp hy]
    let : Nonempty V := ⟨r⟩
    exact ⟨⟨fun x y => (hr x).trans (hr y).symm⟩, h.1⟩
  · intro h
    exact ⟨h.isAcyclic, fun x => ⟨r, ⟨mem_singleton_self _, h.connected x r⟩,
      fun y hy => mem_singleton.mp hy.1⟩⟩

/-- **Cayley's formula**. There are `n ^ (n - 2)` labeled trees on a nonempty
set of `n` vertices. The singleton case is included. -/
theorem cayley (V : Type*) [Fintype V] [Nonempty V] :
    Nat.card {G : SimpleGraph V // G.IsTree} = Fintype.card V ^ (Fintype.card V - 2) := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have h := card_rootedAt ({r} : Finset V)
  simp only [rootedAt_singleton_iff, card_singleton, one_mul, Nat.sub_sub] at h
  split at h
  next hn => simpa [← hn] using h
  next => exact h

/-! ### The Riordan–Rényi recursion -/

section Recursion

/-- The prescribed roots are the first `k` labels of the `n`-element vertex set. -/
noncomputable def forestNumber (n k : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // RootedAt G {i : Fin n | i.val < k}}

theorem forestNumber_eq (n k : ℕ) (hk : k ≤ n) :
    forestNumber n k = if k = n then 1 else k * n ^ (n - k - 1) := by
  rw [forestNumber, card_rootedAt, Fin.card_filter_val_lt, min_eq_right hk, Fintype.card_fin]

/-- Delete the distinguished root `none`. Each child of that root becomes a root. -/
def prune (f : Option V → Option V) (x : V) : V := (f (some x)).getD x

lemma IsForest.prune {f : Option V → Option V} (hf : IsForest f) :
    IsForest (chapter33.prune f) := by
  have aux : ∀ {y r}, EndsAt f y r → ∀ x, y = some x → ∃ s, EndsAt (chapter33.prune f) x s := by
    intro y r hy
    induction hy with
    | @root y he =>
      rintro x rfl
      exact ⟨x, .root (by simp [chapter33.prune, he])⟩
    | @step y r _ ih =>
      rintro x rfl
      cases he : f (some x) with
      | none => exact ⟨x, .root (by simp [chapter33.prune, he])⟩
      | some z =>
        obtain ⟨s, hs⟩ := ih z he
        exact ⟨s, .step (by simpa [chapter33.prune, he] using hs)⟩
  exact fun x => aux (hf.endsAt (some x)) x rfl

variable [DecidableEq V]

/-- Add a root `none` and attach the vertices of `X` to it. -/
def graft (X : Finset V) (g : V → V) : Option V → Option V
  | none => none
  | some x => if x ∈ X then none else some (g x)

lemma IsForest.graft (hf : IsForest f) (X : Finset V) :
    IsForest (chapter33.graft X f) := by
  have h0 : EndsAt (chapter33.graft X f) none none := .root rfl
  have h1 (x : V) (hx : x ∈ X) : EndsAt (chapter33.graft X f) (some x) none :=
    .step (by rw [chapter33.graft, ite_eq_left hx]; exact h0)
  rintro (_ | x)
  · exact ⟨_, h0⟩
  obtain ⟨r, hr⟩ := hf x
  induction hr with
  | @root y hy =>
    by_cases h : y ∈ X
    · exact ⟨_, h1 y h⟩
    · exact ⟨_, .root (by simp [chapter33.graft, h, hy])⟩
  | @step y _ _ ih =>
    by_cases h : y ∈ X
    · exact ⟨_, h1 y h⟩
    · obtain ⟨s, hs⟩ := ih
      exact ⟨s, .step (by simpa [chapter33.graft, h] using hs)⟩

variable [Fintype V]

/-- The parent maps of forests with prescribed root set `A`. -/
noncomputable def withRoots (A : Finset V) := {f ∈ forests V #A | roots f = A}

@[simp] lemma mem_withRoots {A : Finset V} :
    f ∈ withRoots A ↔ IsForest f ∧ roots f = A := by
  simp only [withRoots, mem_filter, mem_forests]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, congrArg card h.2⟩, h.2⟩⟩

lemma card_withRoots (A : Finset V) :
    #(withRoots A) = forestNumber (Fintype.card V) #A := by
  let e := Fintype.equivFin V
  let B : Finset (Fin (Fintype.card V)) := {i | i.val < #A}
  have hB : #(A.map e.toEmbedding) = #B := by
    rw [card_map, show #B = _ from Fin.card_filter_val_lt, min_eq_right (card_le_univ A)]
  rw [forestNumber, card_rootedAt_eq]
  change #(withRoots A) = #{f ∈ forests (Fin (Fintype.card V)) #B | roots f = B}
  rw [← card_forests_relabel _ _ hB, ← hB]
  change #(withRoots A) = #(withRoots (A.map e.toEmbedding))
  refine card_equiv e.conj fun f => ?_
  have hiff : IsForest (e.conj f) ↔ IsForest f := by
    refine ⟨fun hf => ?_, fun hf => hf.relabel e⟩
    simpa only [← Equiv.conj_symm, Equiv.symm_apply_apply] using hf.relabel e.symm
  simp only [mem_withRoots, hiff, roots_relabel, map_inj]

/-- The children of the distinguished root. -/
def children (f : Option V → Option V) : Finset V := {x | f (some x) = none}

omit [DecidableEq V] in
@[simp] lemma mem_children {f : Option V → Option V} :
    x ∈ children f ↔ f (some x) = none := by simp [children]

lemma roots_prune (f : Option V → Option V) :
    roots (prune f) = eraseNone (roots f) ∪ children f := by
  ext x
  simp only [mem_roots, mem_union, mem_eraseNone, mem_children, prune]
  cases f (some x) <;> simp

lemma roots_graft {A X : Finset V} (hd : Disjoint A X) (h : roots f = A ∪ X) :
    roots (graft X f) = insertNone A := by
  ext x
  cases x with
  | none => simp [graft]
  | some x =>
    rw [mem_roots, some_mem_insertNone, graft]
    by_cases hx : x ∈ X
    · simp [hx, disjoint_right.mp hd hx]
    · simp [hx, ← mem_roots, h]

/-- Delete one root and record the subset of non-roots that were adjacent to it. -/
lemma root_deletion (A : Finset V) :
    #(withRoots (insertNone A)) = ∑ X ∈ powerset Aᶜ, #(withRoots (A ∪ X)) := by
  rw [← card_sigma (σ := fun _ => V → V)]
  refine card_bij' (fun f _ => ⟨children f, prune f⟩)
    (fun ⟨X, g⟩ _ => graft X g) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨h, he⟩ := mem_withRoots.mp hf
    refine mem_sigma.mpr ⟨mem_powerset.mpr ?_, mem_withRoots.mpr ⟨h.prune, ?_⟩⟩
    · intro x hx
      refine mem_compl.mpr fun ha => ?_
      have hy : some x ∈ roots f := he.symm ▸ some_mem_insertNone.mpr ha
      exact Option.some_ne_none _ ((mem_roots.mp hy).symm.trans (mem_children.mp hx))
    · rw [roots_prune, he, eraseNone_insertNone]
  · rintro ⟨X, g⟩ h
    obtain ⟨hx, hg⟩ := mem_sigma.mp h
    obtain ⟨h, he⟩ := mem_withRoots.mp hg
    exact mem_withRoots.mpr ⟨h.graft X,
      roots_graft (subset_compl_iff_disjoint_left.mp (mem_powerset.mp hx)) he⟩
  · intro f hf
    have he := (mem_withRoots.mp hf).2
    funext y
    cases y with
    | none => exact ((mem_roots (f := f) (x := none)).mp (by rw [he]; simp)).symm
    | some x =>
      simp only [graft, mem_children, prune]
      cases f (some x) <;> simp
  · rintro ⟨X, g⟩ h
    have he : roots g = A ∪ X := (mem_withRoots.mp (mem_sigma.mp h).2).2
    have hX : children (graft X g) = X := by
      ext x
      by_cases hx : x ∈ X <;> simp [graft, hx]
    have hg : prune (graft X g) = g := by
      funext x
      by_cases hx : x ∈ X
      · have : g x = x := mem_roots.mp (by rw [he]; exact mem_union_right _ hx)
        simp [prune, graft, hx, this]
      · simp [prune, graft, hx]
    simp [hX, hg]

/-- Equation (1). Delete the first root, choosing its `i` children among the
`n - k` non-roots. The remaining forest has `k - 1 + i` prescribed roots. -/
theorem forestNumber_recursion {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    forestNumber n k = ∑ i ∈ range (n - k + 1),
      (n - k).choose i * forestNumber (n - 1) (k - 1 + i) := by
  let A : Finset (Fin (n - 1)) := {i | i.val < k - 1}
  have hA : #A = k - 1 := Fin.card_filter_val_lt.trans (min_eq_right (by omega))
  have hc : #Aᶜ = n - k := by rw [card_compl, Fintype.card_fin, hA]; omega
  calc
    _ = #(withRoots (insertNone A)) := by
      rw [card_withRoots, card_insertNone, Fintype.card_option, Fintype.card_fin, hA,
        Nat.sub_add_cancel hk, Nat.sub_add_cancel (show 1 ≤ n by omega)]
    _ = ∑ X ∈ powerset Aᶜ, forestNumber (n - 1) (k - 1 + #X) := by
      rw [root_deletion]
      refine sum_congr rfl fun X hx => ?_
      rw [card_withRoots, Fintype.card_fin,
        card_union_of_disjoint (subset_compl_iff_disjoint_left.mp (mem_powerset.mp hx)), hA]
    _ = _ := by
      rw [sum_powerset_apply_card (fun i => forestNumber (n - 1) (k - 1 + i)), hc]
      simp only [smul_eq_mul]

private lemma binomial_sum (n d : ℕ) :
    ∑ i ∈ range (d + 1), d.choose i * n ^ (d - i) = (n + 1) ^ d := by
  rw [Nat.add_comm n, add_pow]
  simp [mul_comm]

private lemma weighted_binomial_sum (n d : ℕ) :
    ∑ i ∈ range (d + 1), d.choose i * i * n ^ (d - i) = d * (n + 1) ^ (d - 1) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [sum_range_succ', mul_zero, zero_mul, add_zero, Nat.add_sub_cancel,
      ← binomial_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Nat.add_one_mul_choose_eq, Nat.succ_sub_succ_eq_sub, mul_assoc]

private lemma forestNumber_zero {n : ℕ} (h : 0 < n) : forestNumber n 0 = 0 := by
  let x : Fin n := ⟨0, h⟩
  have he : IsEmpty {G : SimpleGraph (Fin n) // RootedAt G {i : Fin n | i.val < 0}} := by
    refine ⟨fun G => ?_⟩
    obtain ⟨y, ⟨hy, _⟩, _⟩ := G.2.2 x
    simp at hy
  exact Nat.card_of_isEmpty

private lemma forestNumber_self (n : ℕ) : forestNumber n n = 1 := by
  rw [forestNumber, card_rootedAt_eq]
  have hu : ({i : Fin n | i.val < n} : Finset (Fin n)) = univ := by ext i; simp
  rw [hu, card_univ, forests_top]
  simp [filter_singleton, roots]

/-- The third proof: solve equation (1) by induction and the binomial theorem,
independently of the double count. -/
theorem forestNumber_by_recursion (n k : ℕ) (hkn : k ≤ n) :
    forestNumber n k = if k = n then 1 else k * n ^ (n - k - 1) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact forestNumber_self 0
  | succ n ih =>
    by_cases h : k = n + 1
    · simp [h, forestNumber_self]
    rw [ite_eq_right h]
    cases k with
    | zero => rw [forestNumber_zero (by omega), zero_mul]
    | succ k =>
      have hlt : k < n := by omega
      have hp : 0 < n := by omega
      have hi (j : ℕ) (hj : j ≤ n) : n * forestNumber n j = j * n ^ (n - j) := by
        rw [ih j hj]
        split
        next he => simp [he]
        next he =>
          rw [mul_left_comm, ← pow_succ', show n - j - 1 + 1 = n - j by omega]
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [forestNumber_recursion (by omega) hkn, mul_sum, Nat.succ_sub_succ_eq_sub,
        Nat.add_sub_cancel, Nat.add_sub_cancel]
      calc
        _ = ∑ i ∈ range (n - k + 1), (k * ((n - k).choose i * n ^ (n - k - i)) +
            (n - k).choose i * i * n ^ (n - k - i)) := by
          refine sum_congr rfl fun i hi' => ?_
          have hki : k + i ≤ n := by have := mem_range.mp hi'; omega
          rw [mul_left_comm, hi _ hki, ← Nat.sub_sub]
          ring
        _ = k * (n + 1) ^ (n - k) + (n - k) * (n + 1) ^ (n - k - 1) := by
          rw [sum_add_distrib, ← mul_sum, binomial_sum, weighted_binomial_sum]
        _ = _ := by
          have hd : (n + 1) ^ (n - k) = (n + 1) ^ (n - k - 1) * (n + 1) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n - k)]
          rw [hd]
          suffices h : k * (n + 1) + (n - k) = n * (k + 1) by
            simpa only [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm] using
              congrArg (· * (n + 1) ^ (n - k - 1)) h
          rw [mul_add, mul_one, add_assoc, Nat.add_sub_of_le hlt.le, mul_add, mul_one,
            Nat.mul_comm k]

/-- Cayley's formula by the third proof, taking a single prescribed root. -/
theorem cayley_recursion (n : ℕ) :
    Nat.card {T : SimpleGraph (Fin (n + 1)) // T.IsTree} = (n + 1) ^ (n - 1) := by
  have h := forestNumber_by_recursion (n + 1) 1 (by omega)
  have he : ({i : Fin (n + 1) | i.val < 1} : Finset (Fin (n + 1))) = {0} := by
    ext i
    rw [mem_filter, mem_singleton, ← Fin.val_inj]
    simp
  rw [forestNumber, he] at h
  simp only [rootedAt_singleton_iff, Nat.add_sub_cancel, one_mul] at h
  split at h
  next hn => simpa [show n = 0 by omega] using h
  next => exact h

end Recursion

/-! ### The matrix-tree theorem

Expand the determinant by multilinearity in the rows. This works directly with
the graph Laplacian, without fixing an orientation of all the edges in advance.
-/

section Kirchhoff

open Matrix

variable [DecidableEq V] [Fintype V]

/-- A root gives a unit row, and every other vertex a difference of two unit rows. -/
def parentRow (x y : V) : V → ℤ :=
  if y = x then Pi.single x 1 else Pi.single x 1 - Pi.single y 1

/-- Matrix recording the choices of parents at every vertex. -/
def parentMatrix (f : V → V) : Matrix V V ℤ := Matrix.of fun x => parentRow x (f x)

omit [Fintype V] [DecidableEq V] in
lemma EndsAt.exists_child (h : EndsAt f x r) (hx : f x ≠ x) :
    ∃ y, f y ≠ y ∧ f (f y) = f y := by
  induction h with
  | root he => exact (hx he).elim
  | @step y _ _ ih =>
    by_cases h : f (f y) = f y
    · exact ⟨y, hx, h⟩
    · exact ih h

/-- The determinant of the parent matrix of a forest is one. When the parent
of `x` is a root, add its row to the row of `x` to make `x` another root. -/
lemma IsForest.det_parentMatrix (hf : IsForest f) : (parentMatrix f).det = 1 := by
  induction hn : Fintype.card V - #(roots f) using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases h : f = id
    · have hI : parentMatrix (id : V → V) = 1 := by
        ext x y
        simp [parentMatrix, parentRow, Pi.single_apply, Matrix.one_apply, eq_comm]
      rw [h, hI, det_one]
    obtain ⟨z, hz⟩ := Function.ne_iff.mp h
    obtain ⟨x, hx, he⟩ := (hf.endsAt z).exists_child hz
    have hu : parentMatrix (update f x x) =
        (parentMatrix f).updateRow x (parentMatrix f x + parentMatrix f (f x)) := by
      ext i j
      by_cases hi : i = x
      · subst i
        simp [updateRow_apply, parentMatrix, parentRow, hx, he]
      · simp [updateRow_apply, parentMatrix, hi]
    have hnx : x ∉ roots f := mt mem_roots.mp hx
    have hcard : #(roots (update f x x)) = #(roots f) + 1 := by
      rw [roots_cut, card_insert_of_notMem hnx]
    have hlt : Fintype.card V - #(roots (update f x x)) < n := by
      have := card_le_univ (roots (update f x x))
      omega
    rw [← det_updateRow_add_self _ hx.symm, ← hu]
    exact ih _ hlt (hf.cut hx).1 rfl

/-- If a parent chain never reaches a root then the indicator of all such
vertices is a nonzero vector in the kernel. -/
lemma det_parentMatrix_eq_zero (hf : ¬ IsForest f) : (parentMatrix f).det = 0 := by
  classical
  let v : V → ℤ := fun x => if ∃ r, EndsAt f x r then 0 else 1
  obtain ⟨x, hx⟩ := not_forall.mp hf
  have hv : parentMatrix f *ᵥ v = 0 := by
    funext y
    change parentRow y (f y) ⬝ᵥ v = 0
    by_cases hy : f y = y
    · have h : ∃ r, EndsAt f y r := ⟨y, .root hy⟩
      simp [parentRow, hy, v, h]
    · have he : (∃ r, EndsAt f y r) ↔ ∃ r, EndsAt f (f y) r :=
        ⟨fun ⟨r, hr⟩ => ⟨r, hr.next⟩, fun ⟨r, hr⟩ => ⟨r, .step hr⟩⟩
      simp [parentRow, hy, sub_dotProduct, v, he]
  exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := x) (by simp [v, hx])

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At the root we select the root itself, elsewhere we select a neighbor. -/
def choices (r x : V) : Finset V := if x = r then {x} else G.neighborFinset x

lemma mem_choices :
    f ∈ Fintype.piFinset (choices G r) ↔ roots f = {r} ∧ parentGraph f ≤ G := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    have ha (x : V) (hne : f x ≠ x) : G.Adj x (f x) := by
      by_cases hx : x = r
      · exact (hne (by simpa [choices, hx] using h x)).elim
      · simpa [choices, hx] using h x
    constructor
    · ext x
      rw [mem_roots, mem_singleton]
      by_cases hx : x = r
      · exact iff_of_true (by simpa [choices, hx] using h x) hx
      · have : G.Adj x (f x) := by simpa [choices, hx] using h x
        exact iff_of_false this.ne.symm hx
    · intro x y hxy
      rcases hxy.2 with he | he
      · subst y
        exact ha x hxy.ne.symm
      · subst x
        exact (ha y hxy.ne).symm
  · rintro ⟨hr, hG⟩ x
    by_cases hx : x = r
    · rw [choices, ite_eq_left hx, mem_singleton, ← mem_roots, hr, mem_singleton]
      exact hx
    · have hne : f x ≠ x := by rw [Ne, ← mem_roots, hr, mem_singleton]; exact hx
      rw [choices, ite_eq_right hx, mem_neighborFinset]
      exact hG ⟨hne.symm, Or.inl rfl⟩

/-- For all but the distinguished row, summing over the neighbors gives
the corresponding row of the graph Laplacian. -/
lemma sum_parentRow (r : V) :
    (G.lapMatrix ℤ).updateRow r (Pi.single r 1) =
      Matrix.of fun x => ∑ y ∈ choices G r x, parentRow x y := by
  ext x j
  by_cases hx : x = r
  · subst x
    simp [choices, parentRow, updateRow_apply]
  rw [updateRow_ne hx, Matrix.of_apply, choices, ite_eq_right hx, Finset.sum_apply]
  have h := G.lapMatrix_mulVec_apply' x (Pi.single j (1 : ℤ))
  rw [mulVec_single_one] at h
  refine h.trans (sum_congr rfl fun y hy => ?_)
  have ha : G.Adj x y := by simpa using hy
  have hne := ha.ne.symm
  simp [parentRow, hne, Pi.single_apply, eq_comm]

open scoped Classical in
/-- Spanning trees of `G` are exactly the terminating choices of parents
once a root is prescribed. -/
lemma card_spanningTrees (r : V) :
    Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} =
      #{f ∈ Fintype.piFinset (choices G r) | IsForest f} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  refine card_bij (fun f _ => parentGraph f) ?_ ?_ ?_
  · intro f hf
    obtain ⟨h, hf⟩ := mem_filter.mp hf
    obtain ⟨hr, hle⟩ := (mem_choices G).mp h
    exact mem_filter.mpr ⟨mem_univ _, hle, (rootedAt_singleton_iff _ r).mp (hr ▸ hf.rootedAt)⟩
  · intro f hf g hg he
    obtain ⟨h, hf⟩ := mem_filter.mp hf
    exact hf.parentGraph_inj (((mem_choices G).mp h).1.trans
      ((mem_choices G).mp (mem_filter.mp hg).1).1.symm) he
  · intro T hT
    obtain ⟨hle, h⟩ := (mem_filter.mp hT).2
    obtain ⟨f, hf, hr, rfl⟩ := ((rootedAt_singleton_iff T r).mpr h).exists_parent
    exact ⟨f, mem_filter.mpr ⟨(mem_choices G).mpr ⟨hr, hle⟩, hf⟩, rfl⟩

/-- Kirchhoff's theorem with the cofactor expressed by replacing the root row. -/
theorem matrix_tree_updateRow (r : V) :
    ((G.lapMatrix ℤ).updateRow r (Pi.single r 1)).det =
      (Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} : ℤ) := by
  classical
  rw [sum_parentRow, card_spanningTrees G r]
  calc
    _ = ∑ f ∈ Fintype.piFinset (choices G r), (parentMatrix f).det :=
      detRowAlternating.toMultilinearMap.map_sum_finset parentRow (choices G r)
    _ = ∑ f ∈ Fintype.piFinset (choices G r), if IsForest f then (1 : ℤ) else 0 := by
      refine sum_congr rfl fun f _ => ?_
      split
      · exact IsForest.det_parentMatrix ‹_›
      · exact det_parentMatrix_eq_zero ‹_›
    _ = _ := by rw [sum_boole]

/-- **Kirchhoff's matrix-tree theorem**. Deleting any one row and the matching
column from the Laplacian gives a determinant counting the spanning trees. -/
theorem matrix_tree {n : ℕ} (H : SimpleGraph (Fin (n + 1))) [DecidableRel H.Adj]
    (r : Fin (n + 1)) :
    ((H.lapMatrix ℤ).submatrix r.succAbove r.succAbove).det =
      (Nat.card {T : SimpleGraph (Fin (n + 1)) // T ≤ H ∧ T.IsTree} : ℤ) := by
  rw [← matrix_tree_updateRow H r, det_succ_row _ r, sum_eq_single r]
  · have hm : ((H.lapMatrix ℤ).updateRow r (Pi.single r 1)).submatrix r.succAbove r.succAbove =
        (H.lapMatrix ℤ).submatrix r.succAbove r.succAbove := by
      ext i j
      rw [submatrix_apply, updateRow_ne (r.succAbove_ne i), submatrix_apply]
    rw [hm, updateRow_self, Pi.single_eq_same, ← two_mul, pow_mul]
    simp
  · intro j _ hj
    simp [updateRow_apply, hj]
  · simp

/-- For the complete graph the deleted Laplacian is `(n + 1) I - J`,
where `J` is the all-ones matrix. Evaluate it as a rank-one perturbation. -/
theorem complete_cofactor {n : ℕ} (r : Fin (n + 1)) :
    (((⊤ : SimpleGraph (Fin (n + 1))).lapMatrix ℤ).submatrix r.succAbove r.succAbove).det =
      ((n : ℤ) + 1) ^ (n - 1) := by
  let a : ℚ := n + 1
  have ha : a ≠ 0 := by unfold a; positivity
  let u : Fin n → ℚ := fun _ => 1
  let v : Fin n → ℚ := fun _ => -a⁻¹
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_det]
  have hm : ((((⊤ : SimpleGraph (Fin (n + 1))).lapMatrix ℤ).submatrix
      r.succAbove r.succAbove).map (fun i => (i : ℚ))) =
        a • (1 + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    rw [lapMatrix_top, map_apply, submatrix_apply, Matrix.sub_apply, Matrix.natCast_apply,
      Fintype.card_fin, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    by_cases hij : i = j
    · subst j
      simp [u, v]
      change (n : ℚ) = a * (1 + -a⁻¹)
      rw [mul_add, mul_one, mul_neg, mul_inv_cancel₀ ha]
      simp [a]
    · have hne : r.succAbove i ≠ r.succAbove j := Fin.succAbove_right_injective.ne hij
      simp [u, v, hij, hne, ha]
  rw [hm, det_smul, det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  have hdot : 1 + v ⬝ᵥ u = a⁻¹ := by
    simp [dotProduct, u, v]
    field_simp
    simp [a]
  rw [hdot]
  push_cast
  change a ^ n * a⁻¹ = a ^ (n - 1)
  cases n with
  | zero => simp [a]
  | succ n => rw [pow_succ, Nat.add_sub_cancel, mul_assoc, mul_inv_cancel₀ ha, mul_one]

/-- The second proof of Cayley's formula, by evaluating any Laplacian cofactor. -/
theorem cayley_matrix_tree (n : ℕ) :
    Nat.card {T : SimpleGraph (Fin (n + 1)) // T.IsTree} = (n + 1) ^ (n - 1) := by
  have h := matrix_tree (⊤ : SimpleGraph (Fin (n + 1))) 0
  rw [complete_cofactor] at h
  simp only [le_top, true_and] at h
  exact_mod_cast h.symm

end Kirchhoff

/-! ### Joyal's bijection -/

/-- The ordered spine of a doubly marked tree, starting at `x` and ending at its root. -/
inductive Spine (f : V → V) : V → List V → Prop
  | last {x : V} (hx : f x = x) : Spine f x [x]
  | cons {x y : V} {l : List V} (he : f x = y) (hx : x ∉ l) (h : Spine f y l) :
      Spine f x (x :: l)

variable {l m : List V} {a b : V} {g : V → V}

lemma Spine.mem (h : Spine f a l) : a ∈ l := by cases h <;> simp

lemma Spine.nodup (h : Spine f a l) : l.Nodup := by
  induction h with
  | last => simp
  | cons _ hn _ ih => exact List.nodup_cons.mpr ⟨hn, ih⟩

lemma Spine.closed (h : Spine f a l) (hx : x ∈ l) : f x ∈ l := by
  induction h with
  | last he => simp_all
  | cons he _ h ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons.mpr (Or.inr (he.symm ▸ h.mem))
    · exact List.mem_cons.mpr (Or.inr (ih hx))

lemma Spine.no_predecessor (h : Spine f a l) (hx : f x = a) (hne : f x ≠ x) :
    x ∉ l := by
  cases h with
  | last => simp [← hx, hne.symm]
  | cons _ hn h =>
    intro hxl
    rcases List.mem_cons.mp hxl with rfl | hxl
    · exact hne hx
    · exact hn (hx ▸ h.closed hxl)

lemma EndsAt.spine (h : EndsAt f x r) : ∃ l, Spine f x l := by
  induction h with
  | root hx => exact ⟨_, .last hx⟩
  | @step x _ _ ih =>
    by_cases hx : f x = x
    · exact ⟨_, .last hx⟩
    obtain ⟨l, hl⟩ := ih
    exact ⟨_, .cons rfl (hl.no_predecessor rfl hx) hl⟩

lemma Spine.endpoint (h : Spine f a l) : ∃ r ∈ l, ∀ x ∈ l, EndsAt f x r := by
  induction h with
  | @last x hx => exact ⟨x, by simp, by simpa using EndsAt.root hx⟩
  | cons he _ h ih =>
    obtain ⟨r, hr, hall⟩ := ih
    refine ⟨r, List.mem_cons.mpr (Or.inr hr), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .step (by rw [he]; exact hall _ h.mem)
    · exact hall _ hy

lemma Spine.congr (h : Spine f a l) (he : ∀ x ∈ l, g x = f x) : Spine g a l := by
  induction h with
  | last hx => exact .last ((he _ (by simp)).trans hx)
  | cons hx hn _ ih =>
    exact .cons ((he _ (by simp)).trans hx) hn (ih fun x h => he x (List.mem_cons_of_mem _ h))

lemma Spine.unique (h : Spine f a l) (h' : Spine f a m) : l = m := by
  induction h generalizing m with
  | last hx =>
    cases h' with
    | last => rfl
    | cons hy hn h => exact (hn ((hy.symm.trans hx) ▸ h.mem)).elim
  | cons hx hn h ih =>
    cases h' with
    | last hy => exact (hn ((hx.symm.trans hy) ▸ h.mem)).elim
    | cons hy _ h' => exact congrArg (_ :: ·) (ih ((hy.symm.trans hx) ▸ h'))

lemma Spine.determine (h : Spine f a l) (h' : Spine g b l) :
    a = b ∧ ∀ x ∈ l, f x = g x := by
  induction h generalizing b with
  | last hx =>
    cases h' with
    | last hy => exact ⟨rfl, by simpa using hx.trans hy.symm⟩
    | cons _ _ h => exact (List.not_mem_nil h.mem).elim
  | cons hx _ h ih =>
    cases h' with
    | last => exact (List.not_mem_nil h.mem).elim
    | cons hy _ h' =>
      obtain ⟨he, hall⟩ := ih h'
      exact ⟨rfl, by simpa using And.intro (hx.trans (he.trans hy.symm)) hall⟩

section Update

variable [DecidableEq V]

lemma make_spine (f : V → V) (hl : l.Nodup) (hne : l ≠ []) :
    ∃ g a, Spine g a l ∧ ∀ x ∉ l, g x = f x := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    by_cases h : l = []
    · subst l
      refine ⟨update f x x, x, .last (update_self ..), ?_⟩
      intro y hy
      exact update_of_ne (by simpa using hy) _ _
    obtain ⟨g, a, ha, he⟩ := ih hl h
    refine ⟨update g x a, x, .cons (update_self ..) hx (ha.congr ?_), ?_⟩
    · exact fun y hy => update_of_ne (show y ≠ x by rintro rfl; contradiction) _ _
    · intro y hy
      simp only [List.mem_cons, not_or] at hy
      rw [update_of_ne hy.1, he y hy.2]

/-- Assign the letters in an arbitrary list to the labels of a repetition-free
list of the same length, leaving the other values unchanged. -/
private lemma assign_list (g : V → V) (hl : l.Nodup) (he : l.length = m.length) :
    ∃ f, l.map f = m ∧ ∀ x ∉ l, f x = g x := by
  induction l generalizing m with
  | nil =>
    obtain rfl : m = [] := by simpa using he.symm
    exact ⟨g, rfl, fun _ _ => rfl⟩
  | cons x l ih =>
    cases m with
    | nil => simp at he
    | cons y m =>
      obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
      obtain ⟨f, hf, he⟩ := ih hl (by simpa using he)
      refine ⟨update f x y, ?_, ?_⟩
      · rw [List.map_cons, update_self, ← hf]
        exact congrArg (y :: ·) (List.map_congr_left fun z hz =>
          update_of_ne (show z ≠ x by rintro rfl; contradiction) _ _)
      · intro z hz
        simp only [List.mem_cons, not_or] at hz
        rw [update_of_ne hz.1, he _ hz.2]

end Update

variable [LinearOrder V] [Fintype V]

omit [LinearOrder V] in
/-- Every orbit of a self-map of a finite set eventually enters a cycle. -/
lemma eventually_periodic (f : V → V) (x : V) : ∃ n, f^[n] x ∈ periodicPts f := by
  obtain ⟨m, n, he, hne⟩ : ∃ m n, f^[m] x = f^[n] x ∧ m ≠ n := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] x)
  wlog h : m < n generalizing m n
  · exact this n m he.symm hne.symm (by omega)
  refine ⟨m, mk_mem_periodicPts (show 0 < n - m by omega) ?_⟩
  change f^[n - m] (f^[m] x) = f^[m] x
  rw [← iterate_add_apply, Nat.sub_add_cancel h.le, he]

/-- Permuting a set of labels and linking the images in order gives a marked
rooted tree. The parent of any vertex outside the spine remains unchanged. -/
def Joyal (f g : V → V) (a : V) : Prop :=
  ∃ l, Spine g a l ∧ l.toFinset.sort.map f = l ∧ ∀ x ∉ l, g x = f x

omit [Fintype V] in
lemma Spine.image_eq (hl : l.toFinset.sort.map f = l) : l.toFinset.image f = l.toFinset := by
  ext x
  rw [mem_image, List.mem_toFinset]
  conv_rhs => rw [← hl, List.mem_map]
  simp

/-- All vertices lead to the spine because exactly one root is present. -/
lemma Spine.reaches (h : Spine g a l) (hg : g ∈ forests V 1) (x : V) :
    ∃ r ∈ l, EndsAt g x r := by
  obtain ⟨hf, hk⟩ := mem_forests.mp hg
  obtain ⟨r, hr, hall⟩ := h.endpoint
  obtain ⟨s, hs⟩ := hf x
  have he := card_le_one.mp hk.le s (mem_roots.mpr hs.fixed) r (mem_roots.mpr (hall _ hr).fixed)
  exact ⟨s, he.symm ▸ hr, hs⟩

/-- Any finite set on which `f` acts as a permutation lies on the spine.
Indeed, its difference with the spine is mapped onto itself and hence cannot
lead to a root. -/
lemma Spine.contains (h : Spine g a l) (hg : g ∈ forests V 1)
    (hl : l.toFinset.sort.map f = l) (he : ∀ x ∉ l, g x = f x)
    (M : Finset V) (hM : M.image f = M) : M ⊆ l.toFinset := by
  let D := M \ l.toFinset
  have hD : D ⊆ D.image f := by
    intro x hx
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (show x ∈ M.image f by rwa [hM])
    exact mem_image.mpr ⟨y, mem_sdiff.mpr ⟨hy, fun hyl =>
      hn (by rw [← Spine.image_eq hl]; exact mem_image_of_mem f hyl)⟩, rfl⟩
  have hd := eq_of_subset_of_card_le hD card_image_le
  intro x hx
  by_contra hn
  obtain ⟨r, hr, hx'⟩ := h.reaches hg x
  have hs : r ∈ D := by
    refine hx'.forward (P := fun y => y ∈ D) (mem_sdiff.mpr ⟨hx, hn⟩) fun y hy => ?_
    rw [he y (by simpa using (mem_sdiff.mp hy).2), hd]
    exact mem_image_of_mem f hy
  exact (mem_sdiff.mp hs).2 (List.mem_toFinset.mpr hr)

omit [Fintype V] in
/-- The order on the spine and the arrows off it determine the original map. -/
lemma Joyal.unique_map {f' : V → V} (h : Joyal f g a) (h' : Joyal f' g a) :
    f = f' := by
  obtain ⟨l, hl, hf, he⟩ := h
  obtain ⟨m, hm, hf', he'⟩ := h'
  obtain rfl := hl.unique hm
  funext x
  by_cases hx : x ∈ l
  · exact List.map_inj_left.mp (hf.trans hf'.symm) x (by simpa using hx)
  · exact (he _ hx).symm.trans (he' _ hx)

/-- Given the marked tree, assign the labels in sorted order to the vertices
on the spine in path order. -/
lemma exists_joyal_map (hg : g ∈ forests V 1) (a : V) : ∃ f, Joyal f g a := by
  obtain ⟨l, hl⟩ := ((mem_forests.mp hg).1.endsAt a).spine
  obtain ⟨f, hf, he⟩ := assign_list (m := l) g (l.toFinset.sort_nodup (· ≤ ·))
    (by rw [length_sort, List.toFinset_card_of_nodup hl.nodup])
  exact ⟨f, l, hl, hf, fun x hx => (he x (by simpa using hx)).symm⟩

/-- The spine is the maximal invariant set, so both marked endpoints and all
parents are determined by the map. -/
lemma Joyal.unique_tree {g' : V → V} (h : Joyal f g a) (h' : Joyal f g' b)
    (hg : g ∈ forests V 1) (hg' : g' ∈ forests V 1) : g = g' ∧ a = b := by
  obtain ⟨l, hl, hf, he⟩ := h
  obtain ⟨m, hm, hf', he'⟩ := h'
  have heq : l.toFinset = m.toFinset :=
    Subset.antisymm (hm.contains hg' hf' he' _ (Spine.image_eq hf))
      (hl.contains hg hf he _ (Spine.image_eq hf'))
  have hlist : l = m := hf.symm.trans (by rwa [heq])
  subst m
  obtain ⟨ha, hi⟩ := hl.determine hm
  refine ⟨funext fun x => ?_, ha⟩
  by_cases hx : x ∈ l
  · exact hi _ hx
  · exact (he _ hx).trans (he' _ hx).symm

/-- Given a self-map, arrange its periodic points in the order of the images
of the sorted periodic points. Link them in that order, retaining every arrow
outside the spine. -/
lemma exists_joyal_tree [Nonempty V] (f : V → V) :
    ∃ p ∈ forests V 1 ×ˢ (univ : Finset V), Joyal f p.1 p.2 := by
  classical
  let M := (periodicPts f).toFinset
  let l := M.sort.map f
  have hm : M.image f = M := by
    apply Finset.coe_injective
    rw [coe_image]
    simpa [M] using (bijOn_periodicPts f).image_eq
  have hL : l.toFinset = M := by
    calc
      _ = M.image f := by ext x; simp [l]
      _ = _ := hm
  have hd : l.Nodup := by
    refine List.Nodup.map_on ?_ (M.sort_nodup (· ≤ ·))
    intro x hx y hy he
    exact (card_image_iff.mp (congrArg card hm)) (by simpa using hx) (by simpa using hy) he
  have hn : l ≠ [] := by
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨n, hx⟩ := eventually_periodic f x
    have hmem : f^[n] x ∈ l.toFinset := by rw [hL]; simpa [M]
    intro he
    simp [he] at hmem
  obtain ⟨g, a, hl, he⟩ := make_spine f hd hn
  refine ⟨(g, a), mem_product.mpr ⟨mem_forests.mpr ?_, mem_univ _⟩,
    l, hl, by rw [hL], he⟩
  obtain ⟨r, hr, hall⟩ := hl.endpoint
  have ht : ∀ x, EndsAt g x r := by
    intro x
    obtain ⟨n, hn⟩ := eventually_periodic f x
    induction n generalizing x with
    | zero =>
      apply hall
      rw [← List.mem_toFinset, hL]
      simpa [M] using hn
    | succ n ih =>
      by_cases hx : x ∈ l
      · exact hall _ hx
      · exact .step (by rw [he x hx]; exact ih _ hn)
  refine ⟨fun x => ⟨r, ht x⟩, card_eq_one.mpr ⟨r, ?_⟩⟩
  ext x
  rw [mem_roots, mem_singleton]
  exact ⟨fun hx => ((ht x).eq_of_fixed hx).symm, by rintro rfl; exact (ht x).fixed⟩

/-- **Joyal's bijection** between self-maps and trees with ordered left and right
endpoints, which may coincide. The left endpoint starts the spine and the right
endpoint is the unique root of the resulting parent map. -/
noncomputable def joyalEquiv (V : Type*) [LinearOrder V] [Fintype V] [Nonempty V] :
    (V → V) ≃ V × {T : SimpleGraph V // T.IsTree} × V := by
  choose p hp h using (exists_joyal_tree (V := V))
  have hg (f : V → V) : (p f).1 ∈ forests V 1 := (mem_product.mp (hp f)).1
  choose r hr using fun f => card_eq_one.mp (mem_forests.mp (hg f)).2
  have ht (f : V → V) : (parentGraph (p f).1).IsTree := by
    rw [← rootedAt_singleton_iff _ (r f), ← hr]
    exact (mem_forests.mp (hg f)).1.rootedAt
  refine Equiv.ofBijective (fun f => ((p f).2, ⟨parentGraph (p f).1, ht f⟩, r f)) ⟨?_, ?_⟩
  · intro f f' he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
    have hr' : roots (p f).1 = roots (p f').1 := by rw [hr, hr, he.2.2]
    have hpar := (mem_forests.mp (hg f)).1.parentGraph_inj hr' he.2.1
    exact (h f).unique_map (by rw [hpar, he.1]; exact h f')
  · rintro ⟨a, ⟨T, hT⟩, b⟩
    obtain ⟨g, hfg, hrg, rfl⟩ := ((rootedAt_singleton_iff T b).mpr hT).exists_parent
    have hm : g ∈ forests V 1 := mem_forests.mpr ⟨hfg, by rw [hrg, card_singleton]⟩
    obtain ⟨f, hf⟩ := exists_joyal_map hm a
    obtain ⟨he, ha⟩ := (h f).unique_tree hf (hg f) hm
    have hb : r f = b := by
      have hh := hr f
      rwa [he, hrg, singleton_inj, eq_comm] at hh
    exact ⟨f, Prod.ext ha (Prod.ext (Subtype.ext (congrArg parentGraph he)) hb)⟩

/-- The first proof: count the ordered pair of endpoints independently. -/
theorem cayley_joyal (V : Type*) [LinearOrder V] [Fintype V] [Nonempty V] :
    Nat.card {T : SimpleGraph V // T.IsTree} = Fintype.card V ^ (Fintype.card V - 2) := by
  have h := Nat.card_congr (joyalEquiv V)
  rw [Nat.card_fun, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := V)] at h
  by_cases hn : Fintype.card V = 1
  · simpa [hn] using h.symm
  have hp : 2 ≤ Fintype.card V := by have := Fintype.card_pos (α := V); omega
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := V))
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := V))
  rw [mul_assoc, ← h, mul_assoc, ← pow_succ, ← pow_succ',
    show Fintype.card V - 2 + 1 + 1 = Fintype.card V by omega]

end chapter33

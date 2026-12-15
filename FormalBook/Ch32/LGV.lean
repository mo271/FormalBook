/-
Copyright 2026 FormalBook contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AItoBit
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Lattice paths and determinants

A topological sweep of a directed acyclic graph gives each vertex a single
opportunity to send a walker along a weighted outgoing edge. This makes the
first collision visible at a cut of the sweep. Multilinearity at that cut
annihilates colliding configurations by equality of two rows.

We use the same expansion to derive the formula of Binet and Cauchy.
-/

namespace chapter32

open Matrix Finset Equiv

variable {I V R : Type*} [Fintype I] [DecidableEq I] [Fintype V] [CommRing R]

/-- Row multilinearity, expressed as a sum over all choices of intermediate vertices. -/
theorem det_through_vertices (P : Matrix I V R) (Q : Matrix V I R) :
    (P * Q).det = ∑ f : I → V, (∏ i, P i (f i)) * (Q.submatrix f id).det := by
  conv_lhs => rw [← det_transpose]
  conv_rhs =>
    enter [2, f, 2]
    rw [← det_transpose]
  simp only [det_apply', transpose_apply, submatrix_apply, id_eq, Matrix.mul_apply,
    prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun f _ ↦ sum_congr rfl fun σ _ ↦ by
    rw [prod_mul_distrib, mul_left_comm]

section BinetCauchy

variable [LinearOrder V] {n : ℕ}

/-- The square minor obtained from a set of columns uses increasing order. -/
def columns (s : {s : Finset V // #s = n}) : Fin n ↪o V :=
  s.val.orderEmbOfFin s.property

omit [Fintype V] in
private lemma image_columns (s : {s : Finset V // #s = n}) (σ : Perm (Fin n)) :
    univ.image (columns s ∘ σ) = s.val := by
  ext x
  rw [mem_image, ← Finset.mem_coe, ← s.val.range_orderEmbOfFin s.property]
  exact ⟨fun ⟨i, _, h⟩ ↦ ⟨σ i, h⟩, fun ⟨i, h⟩ ↦
    ⟨σ.symm i, mem_univ _, by simpa [columns] using h⟩⟩

/-- Binet–Cauchy. The formula also holds with an empty sum when there are fewer
intermediate vertices than rows. -/
theorem binet_cauchy (P : Matrix (Fin n) V R) (Q : Matrix V (Fin n) R) :
    (P * Q).det = ∑ s : {s : Finset V // #s = n},
      (P.submatrix id (columns s)).det * (Q.submatrix (columns s) id).det := by
  classical
  rw [det_through_vertices]
  let T := (univ : Finset (Fin n → V)).filter Function.Injective
  let F := fun f : Fin n → V ↦ (∏ i, P i (f i)) * (Q.submatrix f id).det
  trans ∑ f ∈ T, F f
  · symm
    apply sum_subset (subset_univ T)
    intro f hf hn
    obtain ⟨i, j, h, hne⟩ := Function.not_injective_iff.mp
      (show ¬ Function.Injective f from fun h ↦ hn (mem_filter.mpr ⟨hf, h⟩))
    exact mul_eq_zero_of_right _ (det_zero_of_row_eq hne (by
      funext k
      simp [h]))
  let φ := fun p : {s : Finset V // #s = n} × Perm (Fin n) ↦ columns p.1 ∘ p.2
  symm
  trans ∑ p, F (φ p)
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← det_transpose (P.submatrix _ _), det_apply', sum_mul]
    refine sum_congr rfl fun σ _ ↦ ?_
    dsimp only [F, φ]
    have hdet := det_permute σ (Q.submatrix (columns s) id)
    rw [submatrix_submatrix, Function.comp_id] at hdet
    rw [hdet]
    simp only [transpose_apply, submatrix_apply, id_eq, Function.comp_apply]
    ring
  · refine sum_bij (fun p _ ↦ φ p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p _
      exact mem_filter.mpr ⟨mem_univ _, (columns p.1).injective.comp p.2.injective⟩
    · rintro ⟨s, σ⟩ _ ⟨t, τ⟩ _ heq
      have h : s = t := Subtype.ext <| (image_columns s σ).symm.trans <|
        (congrArg (univ.image ·) heq).trans (image_columns t τ)
      subst t
      exact Prod.ext rfl (Equiv.ext fun i ↦ (columns s).injective (congrFun heq i))
    · intro f hf
      have hfi : Function.Injective f := (mem_filter.mp hf).2
      let s : {s : Finset V // #s = n} :=
        ⟨univ.image f, (card_image_of_injective _ hfi).trans (card_fin n)⟩
      have hm (i : Fin n) : f i ∈ Set.range (columns s) := by
        rw [columns, range_orderEmbOfFin]
        exact mem_image_of_mem f (mem_univ i)
      choose g hg using hm
      have hg' : Function.Injective g := fun i j h ↦
        hfi ((hg i).symm.trans ((congrArg (columns s) h).trans (hg j)))
      let σ := Equiv.ofBijective g ⟨hg', Finite.surjective_of_injective hg'⟩
      exact ⟨(s, σ), mem_univ _, funext hg⟩

end BinetCauchy

section LGV

variable [DecidableEq V]

/-- At time `t` each vertex of rank `t` may send its walker along an outgoing edge.
Omitted edges have weight zero. A walker that stays at its own rank has stopped
permanently. Each path thus has a unique sequence of positions, including a
stationary sequence for a path of length zero. -/
def layer (ρ : V → ℕ) (w : V → V → R) (t : ℕ) : Matrix V V R :=
  .of fun x y ↦ if x = y then 1 else if ρ x = t ∧ ρ x < ρ y then w x y else 0

/-- The suffix path matrix. Its `x,j` entry counts paths from `x` to `b j`
using edges from ranks `t, …, t + m - 1`. -/
def pathMatrix (ρ : V → ℕ) (w : V → V → R) (b : I → V) :
    ℕ → ℕ → Matrix V I R
  | 0, _ => .of fun x j ↦ if x = b j then 1 else 0
  | m + 1, t => layer ρ w t * pathMatrix ρ w b m (t + 1)

/-- A system consists of initial positions `a` followed by a tuple of positions
after each sweep step. The final tuple must be `c`, otherwise its weight is zero. -/
def systemWeight (ρ : V → ℕ) (w : V → V → R) (c : I → V) :
    {m : ℕ} → ℕ → (I → V) → (Fin m → I → V) → R
  | 0, _, a, _ => if a = c then 1 else 0
  | _ + 1, t, a, p =>
    (∏ i, layer ρ w t (a i) (p 0 i)) *
      systemWeight ρ w c (t + 1) (p 0) (fun u ↦ p u.succ)

/-- A visit may take place at any time, including the initial and final cuts. -/
def Visits {m : ℕ} (a : I → V) (p : Fin m → I → V) (i : I) (x : V) : Prop :=
  a i = x ∨ ∃ u, p u i = x

/-- Distinct paths share no vertex, even at different times. -/
def VertexDisjoint {m : ℕ} (a : I → V) (p : Fin m → I → V) : Prop :=
  ∀ i j x, Visits a p i x → Visits a p j x → i = j

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
lemma visits_succ {m : ℕ} {a : I → V} {p : Fin (m + 1) → I → V} {i : I} {x : V} :
    Visits a p i x ↔ a i = x ∨ Visits (p 0) (fun u ↦ p u.succ) i x := by
  simp only [Visits, Fin.exists_fin_succ]

variable {m t : ℕ} {ρ : V → ℕ} {w : V → V → R} {a c : I → V}

omit [Fintype V] [DecidableEq I] in
private lemma valid_step {p : Fin (m + 1) → I → V}
    (h : systemWeight ρ w c t a p ≠ 0) (i : I) :
    a i = p 0 i ∨ (ρ (a i) = t ∧ ρ (a i) < ρ (p 0 i)) := by
  by_contra hn
  have hz : layer ρ w t (a i) (p 0 i) = 0 := by
    simp [layer, show a i ≠ p 0 i from fun h' ↦ hn (.inl h'),
      show ¬ (ρ (a i) = t ∧ ρ (a i) < ρ (p 0 i)) from fun h' ↦ hn (.inr h')]
  exact h (by rw [systemWeight, prod_eq_zero (mem_univ i) hz, zero_mul])

omit [Fintype V] [DecidableEq I] in
private lemma tail_nonzero {p : Fin (m + 1) → I → V}
    (h : systemWeight ρ w c t a p ≠ 0) :
    systemWeight ρ w c (t + 1) (p 0) (fun u ↦ p u.succ) ≠ 0 :=
  fun hz ↦ h (by rw [systemWeight, hz, mul_zero])

omit [Fintype V] [DecidableEq I] in
private lemma past_visit {p : Fin m → I → V} {x : V} {i : I}
    (h : systemWeight ρ w c t a p ≠ 0) (hx : ρ x < t) (hvisit : Visits a p i x) :
    a i = x := by
  induction m generalizing a t with
  | zero => simpa [Visits] using hvisit
  | succ m ih =>
    rcases visits_succ.mp hvisit with h' | h'
    · exact h'
    have hfinal := ih (tail_nonzero h) (by omega) h'
    rcases valid_step h i with he | ⟨hl, hr⟩
    · exact he.trans hfinal
    · rw [hfinal] at hr
      omega

omit [Fintype V] [DecidableEq I] in
private lemma disjoint_step {p : Fin (m + 1) → I → V}
    (h : systemWeight ρ w c t a p ≠ 0) (ha : Function.Injective a) :
    VertexDisjoint a p ↔ VertexDisjoint (p 0) (fun u ↦ p u.succ) := by
  constructor
  · intro hd i j x hi hj
    exact hd i j x (visits_succ.mpr (.inr hi)) (visits_succ.mpr (.inr hj))
  · intro hd
    have cross (i j : I) (hj : Visits (p 0) (fun u ↦ p u.succ) j (a i)) : i = j := by
      rcases valid_step h i with he | ⟨hl, _⟩
      · exact hd i j _ (.inl he.symm) hj
      have hje := past_visit (tail_nonzero h) (by omega) hj
      rcases valid_step h j with he | ⟨hl', hr'⟩
      · exact ha (he.trans hje).symm
      · rw [hje] at hr'
        omega
    intro i j x hi hj
    rcases visits_succ.mp hi with rfl | hi
    · rcases visits_succ.mp hj with he | hj
      · exact ha he.symm
      · exact cross i j hj
    · rcases visits_succ.mp hj with rfl | hj
      · exact (cross j i hi).symm
      · exact hd i j _ hi hj

open scoped Classical

/-- Sum of the weights of the vertex-disjoint systems with prescribed targets. -/
noncomputable def disjointSum (ρ : V → ℕ) (w : V → V → R) (m t : ℕ) (a c : I → V) : R :=
  ∑ p : Fin m → I → V, if VertexDisjoint a p then systemWeight ρ w c t a p else 0

private lemma disjointSum_succ (ha : Function.Injective a) :
    disjointSum ρ w (m + 1) t a c =
      ∑ y : I → V, (∏ i, layer ρ w t (a i) (y i)) * disjointSum ρ w m (t + 1) y c := by
  unfold disjointSum
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ I → V)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  change (if VertexDisjoint a (Fin.cons y p) then systemWeight ρ w c t a (Fin.cons y p)
    else 0) = _
  rw [mul_ite_zero]
  have hw : systemWeight ρ w c t a (Fin.cons y p) =
      (∏ i, layer ρ w t (a i) (y i)) * systemWeight ρ w c (t + 1) y p := by
    simp [systemWeight]
  rw [← hw]
  by_cases h : systemWeight ρ w c t a (Fin.cons y p) = 0
  · simp [h]
  · simp only [disjoint_step h ha, Fin.cons_zero, Fin.cons_succ]

private lemma disjointSum_zero (ha : Function.Injective a) :
    disjointSum ρ w 0 t a c = if a = c then 1 else 0 := by
  have hd (p : Fin 0 → I → V) : VertexDisjoint a p := by
    intro i j x hi hj
    simp [Visits] at hi hj
    exact ha (hi.trans hj.symm)
  simp [disjointSum, hd, systemWeight]

private lemma disjointSum_eq_zero (ha : ¬ Function.Injective a) :
    disjointSum ρ w m t a c = 0 := by
  apply sum_eq_zero
  intro p _
  exact ite_eq_right (fun hd ↦ ha fun i j he ↦ hd i j _ (.inl he) (.inl rfl))

/-- The Lindström–Gessel–Viennot lemma. The rank function orders the vertices
topologically. Take `t = 0` and `m` greater than every rank for the whole graph.
No hypotheses on the sources or targets are needed, even for coincident rows. -/
theorem lindstrom_gessel_viennot (ρ : V → ℕ) (w : V → V → R) (m t : ℕ) (a b : I → V) :
    ((pathMatrix ρ w b m t).submatrix a id).det =
      ∑ σ : Perm I, (Perm.sign σ : ℤ) * disjointSum ρ w m t a (b ∘ σ) := by
  induction m generalizing a t with
  | zero =>
    by_cases ha : Function.Injective a
    · rw [← det_transpose, det_apply']
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [disjointSum_zero ha]
      simp only [pathMatrix, transpose_apply, submatrix_apply, of_apply, id_eq]
      by_cases he : a = b ∘ σ
      · simp [he]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
        rw [ite_eq_right he, prod_eq_zero (mem_univ i) (ite_eq_right hi)]
    · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp ha
      rw [det_zero_of_row_eq hne (by funext k; simp [heq])]
      simp [disjointSum_eq_zero ha]
  | succ m ih =>
    by_cases ha : Function.Injective a
    · have hmat : (pathMatrix ρ w b (m + 1) t).submatrix a id =
          (layer ρ w t).submatrix a id * pathMatrix ρ w b m (t + 1) := by
        ext i j
        simp [pathMatrix, Matrix.mul_apply]
      rw [hmat, det_through_vertices]
      simp_rw [ih, disjointSum_succ ha, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun σ _ ↦ sum_congr rfl fun y _ ↦ mul_left_comm _ _ _
    · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp ha
      rw [det_zero_of_row_eq hne (by funext k; simp [heq])]
      simp [disjointSum_eq_zero ha]

/-- Weights of individual trajectories in the sweep, including the final test. -/
def trajectoryWeight (ρ : V → ℕ) (w : V → V → R) (y : V) :
    {m : ℕ} → ℕ → V → (Fin m → V) → R
  | 0, _, x, _ => if x = y then 1 else 0
  | _ + 1, t, x, p =>
    layer ρ w t x (p 0) * trajectoryWeight ρ w y (t + 1) (p 0) (fun u ↦ p u.succ)

omit [Fintype V] [DecidableEq I] in
lemma systemWeight_eq_prod (p : Fin m → I → V) :
    systemWeight ρ w c t a p =
      ∏ i, trajectoryWeight ρ w (c i) t (a i) (fun u ↦ p u i) := by
  induction m generalizing a t with
  | zero =>
    simp only [systemWeight, trajectoryWeight]
    by_cases h : a = c
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h, prod_eq_zero (mem_univ i) (ite_eq_right hi)]
  | succ m ih =>
    rw [systemWeight, ih]
    simp only [trajectoryWeight, prod_mul_distrib]

omit [Fintype I] [DecidableEq I] in
lemma pathMatrix_eq_sum (b : I → V) (x : V) (j : I) :
    pathMatrix ρ w b m t x j =
      ∑ p : Fin m → V, trajectoryWeight ρ w (b j) t x p := by
  induction m generalizing t x with
  | zero => simp [pathMatrix, trajectoryWeight]
  | succ m ih =>
    rw [pathMatrix, Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ V)).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [ih, mul_sum]
    exact sum_congr rfl fun p _ ↦ rfl

end LGV

section DirectedGraph

variable [DecidableEq V] (E : V → V → Prop)
open scoped Classical

/-- Acyclicity for a directed graph excludes every nonempty closed walk. -/
def Acyclic : Prop := ∀ v, ¬ Relation.TransGen E v v

/-- The number of strict predecessors provides a canonical topological rank. -/
noncomputable def rank (v : V) : ℕ := #{u | Relation.TransGen E u v}

omit [DecidableEq V] in
theorem Acyclic.rank_lt_card (h : Acyclic E) (x : V) :
    rank E x < Fintype.card V := by
  rw [← card_univ]
  exact card_lt_card ((ssubset_iff_of_subset (subset_univ _)).mpr
    ⟨x, mem_univ _, fun hx ↦ h x (mem_filter.mp hx).2⟩)

omit [DecidableEq V] in
theorem Acyclic.rank_lt (h : Acyclic E) {x y : V} (he : E x y) :
    rank E x < rank E y := by
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, .tail (mem_filter.mp hz).2 he⟩
  · intro hsub
    exact h x (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ x, .single he⟩))).2

/-- A path is stored at the successive cuts of the topological sweep. It may
use the edge `x → y` at the unique time `rank E x`, and otherwise stays put.
The bound and strict increase above give every outgoing edge its turn, in order.
Deleting stationary steps recovers the ordinary sequence of vertices. -/
def IsPath (y : V) : {m : ℕ} → ℕ → V → (Fin m → V) → Prop
  | 0, _, x, _ => x = y
  | _ + 1, t, x, p =>
    (x = p 0 ∨ rank E x = t ∧ E x (p 0)) ∧
      IsPath y (t + 1) (p 0) (fun u ↦ p u.succ)

/-- The product of weights along the nonstationary steps. -/
def pathWeight (w : V → V → R) : {m : ℕ} → V → (Fin m → V) → R
  | 0, _, _ => 1
  | _ + 1, x, p =>
    (if x = p 0 then 1 else w x (p 0)) * pathWeight w (p 0) (fun u ↦ p u.succ)

variable (w : V → V → R)

private lemma trajectory_eq (h : Acyclic E) {m t : ℕ} (x y : V) (p : Fin m → V) :
    trajectoryWeight (rank E) (fun x y ↦ if E x y then w x y else 0) y t x p =
      if IsPath E y t x p then pathWeight w x p else 0 := by
  induction m generalizing t x with
  | zero => by_cases hxy : x = y <;> simp [hxy, trajectoryWeight, IsPath, pathWeight]
  | succ m ih =>
    rw [trajectoryWeight, ih, IsPath, pathWeight]
    by_cases he : x = p 0
    · simp [layer, he]
    by_cases ht : rank E x = t
    · by_cases hedge : E x (p 0)
      · subst t
        simp [layer, he, hedge, h.rank_lt E hedge, mul_ite]
      · simp [layer, he, hedge]
    · simp [layer, he, ht]

/-- Path matrix defined by summing weights of paths from each source to each target. -/
noncomputable def weightedPathMatrix (a b : I → V) : Matrix I I R :=
  .of fun i j ↦ ∑ p : Fin (Fintype.card V) → V with IsPath E (b j) 0 (a i) p,
    pathWeight w (a i) p

/-- Chapter 32, equation (3), for any finite weighted acyclic directed graph.
The product multiplies all individual edge weights. The two filters impose
pairwise vertex-disjointness and the endpoints prescribed by the permutation. -/
theorem lgv (h : Acyclic E) (a b : I → V) :
    (weightedPathMatrix E w a b).det =
      ∑ σ : Perm I, (Perm.sign σ : ℤ) *
        ∑ p : Fin (Fintype.card V) → I → V with
          VertexDisjoint a p ∧ ∀ i, IsPath E (b (σ i)) 0 (a i) (fun t ↦ p t i),
            ∏ i, pathWeight w (a i) (fun t ↦ p t i) := by
  let z := fun x y ↦ if E x y then w x y else 0
  have heq : weightedPathMatrix E w a b =
      (pathMatrix (rank E) z b (Fintype.card V) 0).submatrix a id := by
    ext i j
    simp only [weightedPathMatrix, of_apply, submatrix_apply, id_eq, pathMatrix_eq_sum,
      sum_filter, z, trajectory_eq E w h]
  rw [heq, lindstrom_gessel_viennot]
  refine sum_congr rfl fun σ _ ↦ congrArg (_ * ·) ?_
  rw [disjointSum, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [systemWeight_eq_prod, z, trajectory_eq E w h, Function.comp_apply]
  by_cases hp : ∀ i, IsPath E (b (σ i)) 0 (a i) (fun t ↦ p t i)
  · simp [hp]
  · obtain ⟨i, hi⟩ := not_forall.mp hp
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi)]
    simp [hp]

/-- Ordinary paths, recording the vertices after the source. -/
def Follows (y : V) : V → List V → Prop
  | x, [] => x = y
  | x, z :: zs => E x z ∧ Follows y z zs

/-- Drop the stationary steps of a trajectory. -/
def moves : {m : ℕ} → V → (Fin m → V) → List V
  | 0, _, _ => []
  | _ + 1, x, p =>
    let next := moves (p 0) (fun u ↦ p u.succ)
    if x = p 0 then next else p 0 :: next

variable {E} {x y : V} {m t : ℕ}

private lemma moves_spec {p : Fin m → V} (hp : IsPath E y t x p) :
    Follows E y x (moves x p) ∧ (moves x p ≠ [] → t ≤ rank E x) := by
  induction m generalizing t x with
  | zero => simp [moves, Follows, IsPath] at hp ⊢; exact hp
  | succ m ih =>
    rw [IsPath] at hp
    obtain ⟨hf, ht⟩ := ih hp.2
    rw [moves]
    by_cases h : x = p 0
    · subst x
      simp only [ite_true]
      exact ⟨hf, fun hn ↦ le_trans (Nat.le_succ _) (ht hn)⟩
    · obtain ⟨hr, he⟩ := hp.1.resolve_left h
      rw [ite_eq_right h, Follows]
      exact ⟨⟨he, hf⟩, fun _ ↦ hr.ge⟩

private lemma moves_injective {p q : Fin m → V}
    (hp : IsPath E y t x p) (hq : IsPath E y t x q) (he : moves x p = moves x q) :
    p = q := by
  induction m generalizing t x with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rw [IsPath] at hp hq
    simp only [moves] at he
    have same : p 0 = q 0 := by
      by_cases h₁ : x = p 0 <;> by_cases h₂ : x = q 0
      · exact h₁.symm.trans h₂
      · rw [ite_eq_left h₁, ite_eq_right h₂] at he
        have h := (moves_spec hp.2).2 (by rw [he]; simp)
        have hk := (hq.1.resolve_left h₂).1
        rw [← h₁, hk] at h
        omega
      · rw [ite_eq_right h₁, ite_eq_left h₂] at he
        have h := (moves_spec hq.2).2 (by rw [← he]; simp)
        have hk := (hp.1.resolve_left h₁).1
        rw [← h₂, hk] at h
        omega
      · rw [ite_eq_right h₁, ite_eq_right h₂] at he
        exact (List.cons.inj he).1
    have hpt := hp.2
    rw [same] at he hpt
    have htail : moves (q 0) (fun i ↦ p i.succ) = moves (q 0) (fun i ↦ q i.succ) := by
      by_cases h : x = q 0 <;> simpa [h] using he
    funext i
    exact Fin.cases same (fun j ↦ congrFun (ih hpt hq.2 htail) j) i

private lemma moves_surj (h : Acyclic E) (hm : Fintype.card V ≤ t + m)
    {l : List V} (hl : Follows E y x l) (ht : l ≠ [] → t ≤ rank E x) :
    ∃ p : Fin m → V, IsPath E y t x p ∧ moves x p = l := by
  induction m generalizing l x t with
  | zero =>
    have hnil : l = [] := by
      by_contra hn
      have := ht hn
      have := h.rank_lt_card E x
      omega
    subst l
    exact ⟨fun _ ↦ x, hl, rfl⟩
  | succ m ih =>
    by_cases hnow : l ≠ [] ∧ rank E x = t
    · cases l with
      | nil => exact (hnow.1 rfl).elim
      | cons z zs =>
        rw [Follows] at hl
        have hr := h.rank_lt E hl.1
        obtain ⟨q, hq, heq⟩ := ih (t := t + 1) (by omega) hl.2 (fun _ ↦ by omega)
        have hxz : x ≠ z := fun H ↦ hr.ne (congrArg (rank E) H)
        refine ⟨Fin.cons z q, ?_, ?_⟩
        · simp only [IsPath, Fin.cons_zero, Fin.cons_succ]
          exact ⟨.inr ⟨hnow.2, hl.1⟩, hq⟩
        · simp only [moves, Fin.cons_zero, Fin.cons_succ, ite_eq_right hxz, heq]
    · have hnext (hn : l ≠ []) : t + 1 ≤ rank E x :=
        lt_of_le_of_ne (ht hn) (fun he ↦ hnow ⟨hn, he.symm⟩)
      obtain ⟨q, hq, heq⟩ := ih (t := t + 1) (by omega) hl hnext
      refine ⟨Fin.cons x q, ?_, ?_⟩
      · simp only [IsPath, Fin.cons_zero, Fin.cons_succ, true_or, true_and]
        exact hq
      · simp only [moves, Fin.cons_zero, Fin.cons_succ, ite_true, heq]

/-- Every ordinary directed path, including a trivial path, occurs exactly once
in the finite trajectory representation used by the determinant formula. -/
theorem paths_bijective (h : Acyclic E) (x y : V) :
    Set.BijOn (moves (m := Fintype.card V) x)
      {p | IsPath E y 0 x p} {l | Follows E y x l} := by
  refine ⟨fun _ hp ↦ (moves_spec hp).1, fun _ hp _ hq he ↦ moves_injective hp hq he, ?_⟩
  intro l hl
  exact moves_surj h (by simp) hl (fun _ ↦ Nat.zero_le _)

/-- Product of weights in ordinary list notation. -/
def edgeProduct (w : V → V → R) : V → List V → R
  | _, [] => 1
  | x, z :: zs => w x z * edgeProduct w z zs

omit [Fintype V] in
/-- Deleting stationary steps preserves the edge product. -/
theorem edgeProduct_moves (x : V) (p : Fin m → V) :
    edgeProduct w x (moves x p) = pathWeight w x p := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [moves, pathWeight]
    by_cases h : x = p 0
    · subst x
      simp [ih]
    · simp [h, edgeProduct, ih]

omit [Fintype I] [DecidableEq I] [Fintype V] in
/-- Visits in the trajectory representation are precisely the vertices of the
ordinary path. In particular, waiting steps do not change disjointness. -/
theorem visits_iff_mem_moves (a : I → V) (p : Fin m → I → V) (i : I) (x : V) :
    Visits a p i x ↔ x ∈ a i :: moves (a i) (fun u ↦ p u i) := by
  induction m generalizing a with
  | zero => simp [Visits, moves, eq_comm]
  | succ m ih =>
    rw [visits_succ, ih, moves]
    by_cases h : a i = p 0 i
    · simp [h, eq_comm, or_self_left]
    · simp [h, eq_comm]

end DirectedGraph
end chapter32

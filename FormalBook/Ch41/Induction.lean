/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two inductive proofs of Turán's theorem

We work on finite subsets of a fixed vertex type so that deleting vertices does not
change the type. The number of ordered adjacent pairs in a set is twice its edge count.
-/

@[expose] public section

namespace chapter41

open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of ordered adjacent pairs in `a × b`. -/
private def pairs (a b : Finset V) : ℚ :=
  ∑ x ∈ a, ∑ y ∈ b, if G.Adj x y then 1 else 0

private lemma pairs_comm (a b : Finset V) : pairs G a b = pairs G b a := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by simp only [G.adj_comm x y]

private lemma pairs_le {a b : Finset V} {d : ℚ}
    (h : ∀ x ∈ a, (#{y ∈ b | G.Adj x y} : ℚ) ≤ d) :
    pairs G a b ≤ #a * d := by
  simpa only [pairs, sum_boole, sum_const, nsmul_eq_mul] using
    sum_le_sum (s := a) h

private lemma pairs_split [DecidableEq V] {a s : Finset V} (ha : a ⊆ s) (b : Finset V) :
    pairs G s b = pairs G a b + pairs G (s \ a) b := by
  unfold pairs
  rw [← sum_union disjoint_sdiff, union_sdiff_of_subset ha]

private lemma split_vertices [DecidableEq V] {a s : Finset V} (ha : a ⊆ s) :
    pairs G s s = pairs G a a + pairs G (s \ a) a + pairs G (s \ a) s := by
  rw [pairs_split G ha, pairs_comm G a s, pairs_split G ha]

/-- The arithmetic in the first proof. Here `k` is the size of a largest clique.
The book uses an extremal graph with `k = r`. Allowing `k ≤ r` avoids passing to one. -/
private lemma remove_clique_bound {k b r e e' : ℚ} (hk : k ≤ r)
    (hk₀ : 0 ≤ k) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (he : e ≤ k * (k - 1) + 2 * b * (k - 1) + e')
    (ih : r * e' ≤ (r - 1) * b ^ 2) :
    r * e ≤ (r - 1) * (b + k) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ k + 2 * b by positivity)
  linarith only [mul_le_mul_of_nonneg_left he hr, ih, h]

/-- Induction on the vertex set, removing a maximum clique at each step. -/
private lemma remove_clique {r : ℕ} (s : Finset V)
    (hf : ∀ t ⊆ s, G.IsClique t → #t ≤ r) :
    r * pairs G s s ≤ ((r : ℚ) - 1) * (#s : ℚ) ^ 2 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp [pairs]
    let C := s.powerset.filter fun t : Finset V ↦ G.IsClique t
    have mem (t : Finset V) : t ∈ C ↔ t ⊆ s ∧ G.IsClique t := by simp [C]
    have hsingle : {v} ∈ C := (mem _).mpr ⟨singleton_subset_iff.mpr hv, by simp⟩
    obtain ⟨a, ha, hmax⟩ := C.exists_max_image card ⟨_, hsingle⟩
    obtain ⟨has, hcl⟩ := (mem _).mp ha
    have hne : a.Nonempty := card_pos.mp (by simpa using hmax _ hsingle)
    let b := s \ a
    have hmiss (x : V) (hx : x ∈ s) : (#{y ∈ a | G.Adj x y} : ℚ) ≤ #a - 1 := by
      suffices h : {y ∈ a | G.Adj x y} ⊂ a by
        rw [le_sub_iff_add_le]
        exact_mod_cast card_lt_card h
      rw [filter_ssubset]
      by_contra! h
      have hxa : x ∉ a := fun hxa ↦ (h x hxa).ne rfl
      have hi : G.IsClique (↑(insert x a) : Set V) := by
        rw [coe_insert, isClique_insert_of_notMem hxa]
        exact ⟨hcl, h⟩
      have hle := hmax (insert x a) ((mem _).mpr ⟨insert_subset hx has, hi⟩)
      simp [card_insert_of_notMem hxa] at hle
    have haa := pairs_le G (a := a) fun x hx ↦ hmiss x (has hx)
    have hba := pairs_le G (a := b) fun x hx ↦ hmiss x (sdiff_subset hx)
    have hind := ih b (sdiff_ssubset has hne) fun t ht ↦ hf t (ht.trans sdiff_subset)
    have hc : (#s : ℚ) = #b + (#a : ℚ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card has).symm
    rw [hc]
    apply remove_clique_bound (by exact_mod_cast hf a has hcl)
      (by positivity) (by positivity) (by positivity) _ hind
    rw [split_vertices G has, pairs_comm G _ s, pairs_split G has, pairs_comm G a (s \ a)]
    change pairs G a a + pairs G b a + (pairs G b a + pairs G b b) ≤ _
    linarith only [haa, hba]

/-- The arithmetic in the second proof. The remaining square vanishes when the
maximum degree `d` is exactly `q` times the size `b` of the part left out. -/
private lemma max_degree_bound {q d b e e' : ℚ} (hq : 0 < q)
    (he : e ≤ e' + 2 * d * b) (ih : q * e' ≤ (q - 1) * d ^ 2) :
    (q + 1) * e ≤ q * (b + d) ^ 2 := by
  apply le_of_mul_le_mul_left _ hq
  have ha := mul_le_mul_of_nonneg_left he (show 0 ≤ q * (q + 1) by positivity)
  have hb := mul_le_mul_of_nonneg_left ih (show 0 ≤ q + 1 by positivity)
  linarith only [ha, hb, sq_nonneg (d - q * b)]

/-- Induction on the clique bound, passing to the neighbors of a vertex of maximum degree.
We count in the comparison graph directly: keep all edges among the neighbors and put in
all possible edges between them and the remaining vertices. -/
private lemma max_degree (r : ℕ) (s : Finset V)
    (hf : ∀ t ⊆ s, G.IsClique t → #t ≤ r) :
    r * pairs G s s ≤ ((r : ℚ) - 1) * (#s : ℚ) ^ 2 := by
  classical
  induction r generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp [pairs]
    · simpa using hf {v} (singleton_subset_iff.mpr hv) (by simp)
  | succ q ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [pairs]
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image (fun x ↦ #{y ∈ s | G.Adj x y}) hs
    let a := s.filter (G.Adj v)
    let b := s \ a
    have has : a ⊆ s := filter_subset _ _
    have hf' (t : Finset V) (ht : t ⊆ a) (hc : G.IsClique t) : #t ≤ q := by
      have ht' (x : V) (hx : x ∈ t) := (mem_filter.mp (ht hx)).2
      have hn : v ∉ t := fun h ↦ (ht' v h).ne rfl
      have hi : G.IsClique (↑(insert v t) : Set V) := by
        rw [coe_insert, isClique_insert_of_notMem hn]
        exact ⟨hc, ht'⟩
      simpa [card_insert_of_notMem hn] using hf _ (insert_subset hv (ht.trans has)) hi
    have hba : pairs G b a ≤ #b * (#a : ℚ) :=
      pairs_le G fun _ _ ↦ Nat.cast_le.mpr (card_filter_le _ _)
    have hbs : pairs G b s ≤ #b * (#a : ℚ) :=
      pairs_le G fun x hx ↦ Nat.cast_le.mpr (hmax x (sdiff_subset hx))
    have he : pairs G s s ≤ pairs G a a + 2 * (#a : ℚ) * #b := by
      rw [split_vertices G has]
      change pairs G a a + pairs G b a + pairs G b s ≤ _
      linarith only [hba, hbs]
    have hc : (#s : ℚ) = #b + (#a : ℚ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card has).symm
    rw [hc, Nat.cast_succ, add_sub_cancel_right]
    rcases q.eq_zero_or_pos with rfl | hq
    · have ha : a = ∅ := by
        by_contra! h
        obtain ⟨x, hx⟩ := h
        simpa using hf' {x} (singleton_subset_iff.mpr hx) (by simp)
      simpa [ha, show pairs G ∅ ∅ = 0 by simp [pairs]] using he
    · exact max_degree_bound (by exact_mod_cast hq) he (ih a hf')

variable [Fintype V] {r : ℕ}

omit [DecidableRel G.Adj] in
private lemma clique_bound (hf : G.CliqueFree (r + 1)) :
    ∀ t ⊆ (univ : Finset V), G.IsClique t → #t ≤ r := by
  intro t _ ht
  have hc : G.IsNClique #t t := ⟨ht, rfl⟩
  exact Nat.le_of_not_gt fun h ↦ hc.not_cliqueFree (hf.mono h)

private lemma edge_bound (hr : 0 < r)
    (h : r * pairs G univ univ ≤ ((r : ℚ) - 1) * (#(univ : Finset V) : ℚ) ^ 2) :
    2 * r * #G.edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 := by
  have he : pairs G univ univ = 2 * (#G.edgeFinset : ℚ) := by
    simp only [pairs, sum_boole, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree,
      ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  rw [card_univ, he, ← Nat.cast_one, ← Nat.cast_sub hr] at h
  rw [mul_comm 2, mul_assoc]
  exact_mod_cast h

/-- Turán's first proof, by induction on the number of vertices. -/
theorem turan_remove_clique (hr : 0 < r) (hf : G.CliqueFree (r + 1)) :
    2 * r * #G.edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 :=
  edge_bound G hr (remove_clique G univ (clique_bound G hf))

/-- Erdős's second proof, by induction on the forbidden clique size. -/
theorem turan_max_degree (hr : 0 < r) (hf : G.CliqueFree (r + 1)) :
    2 * r * #G.edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 :=
  edge_bound G hr (max_degree G r univ (clique_bound G hf))

end chapter41

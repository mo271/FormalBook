/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum

/-!
# Disjoint systems of distinct representatives

The final exercise in Chapter 30 of *Proofs from THE BOOK* (sixth edition, p. 217).

Call a point saturated if it occurs in exactly `k` sets. We choose a system of
distinct representatives that uses every saturated point, by applying Hall to
an enlarged family. Removing the chosen representatives then lowers the upper
bound on the number of occurrences by one.
-/

public section

open Finset Function

namespace chapter30

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {k : ℕ}

/-- Counting incidences yields Hall's condition for the original family. -/
lemma hall_of_uniform (A : ι → Finset α) (hk : 0 < k)
    (hsize : ∀ i, #(A i) = k) (hdeg : ∀ x, #{i | x ∈ A i} ≤ k) (s : Finset ι) :
    #s ≤ #(s.biUnion A) := by
  apply Nat.le_of_mul_le_mul_right _ hk
  refine card_mul_le_card_mul (fun i x => x ∈ A i) ?_ ?_
  · intro i hi
    rw [← hsize i]
    exact card_le_card fun x hx =>
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hx⟩, hx⟩
  · intro x _
    refine le_trans (card_le_card ?_) (hdeg x)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

/-- An SDR that uses every point of degree `k`. Add one extra set for each
point in the union in excess of the number of original sets. All extra sets
consist of the unsaturated points. Thus an SDR of the enlarged family uses
every point and only original sets can use the saturated points. -/
theorem exists_sdr_covering_saturated (A : ι → Finset α) (hk : 0 < k)
    (hsize : ∀ i, #(A i) = k) (hdeg : ∀ x, #{i | x ∈ A i} ≤ k) :
    ∃ f : ι → α, Injective f ∧ (∀ i, f i ∈ A i) ∧
      ∀ x, #{i | x ∈ A i} = k → x ∈ Set.range f := by
  classical
  let U := univ.biUnion A
  have hn : Fintype.card ι ≤ #U := by
    simpa only [card_univ] using hall_of_uniform A hk hsize hdeg univ
  let d := #U - Fintype.card ι
  let B : ι ⊕ Fin d → Finset α :=
    Sum.elim A (fun _ => {x ∈ U | #{i | x ∈ A i} < k})
  have hB (j) : B j ⊆ U := by
    cases j with
    | inl i => exact fun x hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
    | inr _ => exact filter_subset _ _
  have hall (s : Finset (ι ⊕ Fin d)) : #s ≤ #(s.biUnion B) := by
    rw [← card_toLeft_add_card_toRight]
    rcases s.toRight.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · rw [h, card_empty, add_zero]
      refine (hall_of_uniform A hk hsize hdeg s.toLeft).trans (card_le_card ?_)
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨.inl i, mem_toLeft.mp hi, hxi⟩
    -- Every point outside the union of the selected sets is saturated, and
    -- all its occurrences are among the unselected original sets.
    have hmiss : #(U \ s.biUnion B) ≤ #s.toLeftᶜ := by
      apply Nat.le_of_mul_le_mul_right _ hk
      refine card_mul_le_card_mul' (fun i x => x ∈ A i) ?_ ?_
      · intro x hx
        obtain ⟨hU, hnot⟩ := mem_sdiff.mp hx
        have hfull : k ≤ #{i | x ∈ A i} := by
          refine le_of_not_gt fun hlt => hnot (mem_biUnion.mpr ?_)
          exact ⟨.inr j, mem_toRight.mp hj, mem_filter.mpr ⟨hU, hlt⟩⟩
        refine hfull.trans (card_le_card ?_)
        intro i hi
        have hxi := (mem_filter.mp hi).2
        refine mem_filter.mpr ⟨mem_compl.mpr fun hs => hnot ?_, hxi⟩
        exact mem_biUnion.mpr ⟨.inl i, mem_toLeft.mp hs, hxi⟩
      · intro i _
        rw [← hsize i]
        exact card_le_card fun x hx => (mem_filter.mp hx).2
    have hsub : s.biUnion B ⊆ U := by
      intro x hx
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
      exact hB j hj
    rw [card_sdiff_of_subset hsub, card_compl] at hmiss
    have hr : #s.toRight ≤ #U - Fintype.card ι := by
      simpa only [Fintype.card_fin] using card_le_univ s.toRight
    have := card_le_univ s.toLeft
    omega
  obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  have honto : univ.image g = U := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ => hB j (hmem j)) ?_
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_sum, Fintype.card_fin,
      Nat.add_sub_of_le hn]
  refine ⟨g ∘ Sum.inl, hg.comp Sum.inl_injective, fun i => hmem (.inl i), fun x hx => ?_⟩
  have hU : x ∈ U := by
    obtain ⟨i, hi⟩ := card_pos.mp (hx.symm ▸ hk)
    exact mem_biUnion.mpr ⟨i, mem_filter.mp hi⟩
  obtain ⟨i | j, _, rfl⟩ := mem_image.mp (honto.symm ▸ hU)
  · exact ⟨i, rfl⟩
  · have hlt : #{i | g (.inr j) ∈ A i} < k := (mem_filter.mp (hmem (.inr j))).2
    exact (hlt.ne hx).elim

/-- **Disjoint systems of distinct representatives.** Suppose each indexed
set has size `k` and every point belongs to at most `k` of the sets. Each
column of `f` is an SDR, and the `k` entries of row `i` are distinct and
exhaust `A i`. The indexed sets themselves may coincide. -/
theorem disjoint_sdrs (A : ι → Finset α)
    (hsize : ∀ i, #(A i) = k) (hdeg : ∀ x, #{i | x ∈ A i} ≤ k) :
    ∃ f : ι → Fin k → α, (∀ j, Injective fun i => f i j) ∧
      ∀ i, Injective (f i) ∧ univ.image (f i) = A i := by
  induction k generalizing A with
  | zero =>
    refine ⟨fun _ => Fin.elim0, fun j => Fin.elim0 j, fun i => ?_⟩
    exact ⟨isEmptyElim, by simp [card_eq_zero.mp (hsize i)]⟩
  | succ k ih =>
    obtain ⟨g, hg, hmem, hhit⟩ :=
      exists_sdr_covering_saturated A (Nat.succ_pos k) hsize hdeg
    let B (i : ι) := (A i).erase (g i)
    have hsize' (i : ι) : #(B i) = k := by
      simp only [B, card_erase_of_mem (hmem i), hsize, Nat.add_sub_cancel]
    have hdeg' (x : α) : #{i | x ∈ B i} ≤ k := by
      have hsub : ({i | x ∈ B i} : Finset ι) ⊆ ({i | x ∈ A i} : Finset ι) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_filter.mp hi).2).2⟩
      rcases (hdeg x).eq_or_lt with he | hlt
      · obtain ⟨i, rfl⟩ := hhit x he
        have hstrict : ({j | g i ∈ B j} : Finset ι) ⊂
            ({j | g i ∈ A j} : Finset ι) := by
          refine (ssubset_iff_of_subset hsub).mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hmem i⟩, ?_⟩
          simp [B]
        exact Nat.le_of_lt_succ ((card_lt_card hstrict).trans_eq he)
      · exact Nat.le_of_lt_succ ((card_le_card hsub).trans_lt hlt)
    obtain ⟨f, hcol, hrow⟩ := ih B hsize' hdeg'
    refine ⟨fun i => Fin.cons (g i) (f i), ?_, fun i => ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hg
      | succ j => simpa only [Fin.cons_succ] using hcol j
    have hrest (j : Fin k) : f i j ∈ (A i).erase (g i) := by
      rw [← show univ.image (f i) = (A i).erase (g i) from (hrow i).2]
      exact mem_image_of_mem _ (mem_univ _)
    have hi : Injective (Fin.cons (g i) (f i) : Fin (k + 1) → α) := by
      refine Fin.cons_injective_of_injective ?_ (hrow i).1
      exact fun ⟨j, hj⟩ => (mem_erase.mp (hrest j)).1 hj
    refine ⟨hi, eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_⟩
    · intro j _
      cases j using Fin.cases with
      | zero => exact hmem i
      | succ j => simpa only [Fin.cons_succ] using (mem_erase.mp (hrest j)).2
    · rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, hsize]

end chapter30

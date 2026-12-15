/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Completing Latin squares

Row labels, column labels and symbols are three copies of the same finite type.
The values of the array outside its filled cells play no role.

* `IsRectangle.extend` and `IsRectangle.complete` prove Ryser's extension lemma.
* `IsPartial.complete_of_few_symbols` proves Lindner's lemma by conjugation and Hall.
* `smetaniuk` proves the Evans conjecture by induction and alternating exchanges.
* `exists_noncompletable` gives the sharpness example for every order at least two.

The order of exchanges is chosen dynamically instead of first permuting the square
into triangular form. Reachability in the alternating path specifies the rows to
swap simultaneously. The proof establishes existence and uses classical choice.
-/

@[expose] public section

namespace chapter36

open Finset Function

universe u

variable {α : Type u} {s : Finset α} {f : α → α → α}

/-- A Latin rectangle with completed rows indexed by `s`. -/
structure IsRectangle (s : Finset α) (f : α → α → α) : Prop where
  row : ∀ i ∈ s, Injective (f i)
  col : ∀ j, Set.InjOn (fun i ↦ f i j) s

/-- A Latin square has every row filled. Finiteness makes each injection a permutation. -/
def IsLatin [Fintype α] (f : α → α → α) : Prop := IsRectangle univ f

variable [Fintype α] [DecidableEq α]

/-- Every symbol is missing from exactly as many columns as there are empty rows. -/
lemma IsRectangle.count_missing (h : IsRectangle s f) (x : α) :
    #{j | x ∉ s.image (fun i ↦ f i j)} = Fintype.card α - #s := by
  let g (i : α) := if hi : i ∈ s then
      ((Finite.injective_iff_surjective.mp (h.row i hi)) x).choose else x
  have hg (i : α) (hi : i ∈ s) : f i (g i) = x := by
    simp only [g, dite_eq_left hi]
    exact ((Finite.injective_iff_surjective.mp (h.row i hi)) x).choose_spec
  have hinj : Set.InjOn g s := by
    intro i hi k hk he
    apply h.col (g k) hi hk
    change f i (g k) = f k (g k)
    rw [← he, hg i hi, he, hg k hk]
  have heq : {j ∈ (univ : Finset α) | x ∉ s.image (fun i ↦ f i j)} = (s.image g)ᶜ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_image, not_iff_not]
    exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨i, hi, h.row i hi ((hg i hi).trans he.symm)⟩,
      fun ⟨i, hi, he⟩ ↦ ⟨i, hi, he ▸ hg i hi⟩⟩
  rw [heq, card_compl, card_image_of_injOn hinj]

/-- Hall's condition follows by counting incidences with missing symbols twice. -/
theorem IsRectangle.exists_row (h : IsRectangle s f) (hs : #s < Fintype.card α) :
    ∃ g : α → α, Injective g ∧ ∀ j, g j ∉ s.image (fun i ↦ f i j) := by
  let A (j : α) := (s.image (fun i ↦ f i j))ᶜ
  suffices ∃ g : α → α, Injective g ∧ ∀ j, g j ∈ A j by simpa [A] using this
  apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro t
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hs)
  apply card_mul_le_card_mul (fun j x ↦ x ∈ A j)
  · intro j hj
    have heq : (t.biUnion A).bipartiteAbove (fun j x ↦ x ∈ A j) j = A j := by
      ext x
      rw [mem_bipartiteAbove]
      exact and_iff_right_of_imp fun hx ↦ mem_biUnion.mpr ⟨j, hj, hx⟩
    rw [heq]
    unfold A
    rw [card_compl, card_image_of_injOn (h.col j)]
  · intro x _
    rw [← h.count_missing x]
    exact card_le_card fun j hj ↦ mem_filter.mpr
      ⟨mem_univ _, mem_compl.mp (mem_filter.mp hj).2⟩

omit [Fintype α] in
/-- Insert one prescribed row that avoids all the symbols already used in its columns. -/
lemma IsRectangle.insert_row {i : α} (h : IsRectangle s f) (hi : i ∉ s)
    {g : α → α} (hg : Injective g) (ha : ∀ j, g j ∉ s.image (fun k ↦ f k j)) :
    IsRectangle (insert i s) (update f i g) := by
  constructor
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simpa using hg
    · rw [update_of_ne (show k ≠ i by rintro rfl; contradiction)]
      exact h.row k hk
  · intro j
    have hold (k : α) (hk : k ∈ s) : update f i g k = f k :=
      update_of_ne (by rintro rfl; contradiction) _ _
    rw [coe_insert, Set.injOn_insert (show i ∉ (s : Set α) from hi)]
    constructor
    · intro k hk l hl he
      simp only [hold k hk, hold l hl] at he
      exact h.col j hk hl he
    · rintro ⟨k, hk, he⟩
      simp only [hold k hk, update_self] at he
      exact ha j (mem_image.mpr ⟨k, hk, he⟩)

/-- **Lemma 1 (Ryser)**. Extend a Latin rectangle by a row, preserving all old rows. -/
theorem IsRectangle.extend (h : IsRectangle s f) {i : α} (hi : i ∉ s) :
    ∃ g, IsRectangle (insert i s) g ∧ ∀ k ∈ s, g k = f k := by
  obtain ⟨g, hg, ha⟩ := h.exists_row (card_lt_univ_of_notMem hi)
  exact ⟨_, h.insert_row hi hg ha, fun k hk ↦ update_of_ne (by rintro rfl; contradiction) _ _⟩

/-- Fill the remaining rows of a Latin rectangle by successive extensions. -/
theorem IsRectangle.complete (h : IsRectangle s f) :
    ∃ g, IsLatin g ∧ ∀ k ∈ s, g k = f k := by
  suffices ∀ t : Finset α, ∃ g, IsRectangle (t ∪ s) g ∧ ∀ k ∈ s, g k = f k by
    simpa [IsLatin, union_eq_left.mpr (subset_univ s)] using this univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa using h, fun _ _ ↦ rfl⟩
  | @insert i t _ ih =>
    obtain ⟨g, hg, he⟩ := ih
    rw [insert_union]
    by_cases hi : i ∈ t ∪ s
    · rw [insert_eq_of_mem hi]
      exact ⟨g, hg, he⟩
    obtain ⟨g', hg', he'⟩ := hg.extend hi
    exact ⟨g', hg', fun k hk ↦ (he' k (mem_union_right t hk)).trans (he k hk)⟩

/-! ## A Hall argument with preassigned cells

If Hall fails, there is a rectangle of columns and symbols of side lengths `a` and `b`
whose sum exceeds the number of unfilled cells in the current row. The completed rows
can block at most `min a b` pairs each. The remaining rows cannot cover the excess.
-/

private lemma excess_bound {a b k e m : ℕ} (h : 2 * k + e < m) (ha : a ≤ m)
    (hb : b ≤ m) (hab : m < a + b) : k * min a b + e < a * b := by
  suffices ∀ x y : ℕ, x ≤ y → y ≤ m → m < x + y → k * x + e < x * y by
    rcases le_total a b with hl | hl
    · rw [min_eq_left hl]
      exact this a b hl hb hab
    · rw [min_eq_right hl, Nat.mul_comm a]
      exact this b a hl ha (by omega)
  intro x y hxy hy hsum
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ y by omega)
  nlinarith [Nat.zero_le (u * v)]

omit [Fintype α] in
private lemma blocked_pairs (h : IsRectangle s f) (S T : Finset α)
    (W : Finset (α × α)) (hc : ∀ j ∈ S, ∀ x ∈ T, (j, x) ∈ W ∨
      x ∈ s.image (fun i ↦ f i j)) :
    #S * #T ≤ #s * min #S #T + #W := by
  let G (i : α) := (S ×ˢ T).filter fun z ↦ f i z.1 = z.2
  have hG (i : α) (hi : i ∈ s) : #(G i) ≤ min #S #T := by
    apply le_min
    · apply card_le_card_of_injOn Prod.fst
      · exact fun _ hz ↦ (mem_product.mp (mem_filter.mp hz).1).1
      · intro x hx y hy he
        exact Prod.ext he <| (mem_filter.mp hx).2.symm.trans <|
          (congrArg (f i) he).trans (mem_filter.mp hy).2
    · apply card_le_card_of_injOn Prod.snd
      · exact fun _ hz ↦ (mem_product.mp (mem_filter.mp hz).1).2
      · intro x hx y hy he
        exact Prod.ext (h.row i hi <| (mem_filter.mp hx).2.trans <|
          he.trans (mem_filter.mp hy).2.symm) he
  have hsub : S ×ˢ T ⊆ s.biUnion G ∪ W := by
    rintro ⟨j, x⟩ hz
    obtain ⟨hj, hx⟩ := mem_product.mp hz
    rcases hc j hj x hx with hw | hu
    · exact mem_union_right _ hw
    · obtain ⟨i, hi, he⟩ := mem_image.mp hu
      exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hz, he⟩⟩)
  rw [← card_product]
  exact (card_le_card hsub).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_right (card_biUnion_le_card_mul s G _ hG) _

omit [Fintype α] in
private lemma match_avoiding (h : IsRectangle s f) (I J : Finset α)
    (W : Finset (α × α)) (heq : #I = #J) (hb : 2 * #s + #W < #J) :
    ∃ g : I → α, Injective g ∧ ∀ j : I, g j ∈ J ∧ (j.val, g j) ∉ W ∧
      g j ∉ s.image (fun i ↦ f i j) := by
  let A (j : I) := {x ∈ J | (j.val, x) ∉ W ∧ x ∉ s.image (fun i ↦ f i j)}
  suffices ∃ g : I → α, Injective g ∧ ∀ j, g j ∈ A j by
    simpa only [A, mem_filter] using this
  apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro t
  by_contra! hfail
  let S := t.image (fun j ↦ j.val)
  let T := J \ t.biUnion A
  have hS : #S = #t := card_image_of_injective t Subtype.val_injective
  have hT : #T = #J - #(t.biUnion A) := card_sdiff_of_subset
    (biUnion_subset.mpr fun j _ ↦ filter_subset _ _)
  have ht : #t ≤ #I := by simpa using card_le_univ t
  apply Nat.not_lt_of_ge (blocked_pairs h S T W ?_) (excess_bound hb (by omega)
    (by omega) (by omega))
  intro j hj x hx
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
  obtain ⟨hx, hnot⟩ := mem_sdiff.mp hx
  by_contra! hn
  exact hnot (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hx, hn⟩⟩)

private lemma extend_partial_row (h : IsRectangle s f) (D : Finset α)
    (p : α → α) (hp : Set.InjOn p D) (W : Finset (α × α))
    (hfree : ∀ j ∈ D, (j, p j) ∉ W ∧ p j ∉ s.image (fun i ↦ f i j))
    (hb : 2 * #s + #W + #D < Fintype.card α) :
    ∃ g : α → α, Injective g ∧ (∀ j ∈ D, g j = p j) ∧
      (∀ j, (j, g j) ∉ W) ∧ ∀ j, g j ∉ s.image (fun i ↦ f i j) := by
  obtain ⟨q, hq, ha⟩ := match_avoiding h Dᶜ (D.image p)ᶜ W
    (by rw [card_compl, card_compl, card_image_of_injOn hp])
    (by rw [card_compl, card_image_of_injOn hp]; omega)
  let g (j : α) := if hj : j ∈ D then p j else q ⟨j, mem_compl.mpr hj⟩
  have hg (j : α) (hj : j ∈ D) : g j = p j := by simp [g, hj]
  have hnot (j : α) (hj : j ∉ D) : g j ∉ D.image p := by
    simpa only [g, dite_eq_right hj] using
      mem_compl.mp (ha ⟨j, mem_compl.mpr hj⟩).1
  have hf (j : α) : (j, g j) ∉ W ∧ g j ∉ s.image (fun i ↦ f i j) := by
    by_cases hj : j ∈ D
    · rw [hg j hj]
      exact hfree j hj
    · simpa only [g, dite_eq_right hj] using (ha ⟨j, mem_compl.mpr hj⟩).2
  refine ⟨g, ?_, hg, fun j ↦ (hf j).1, fun j ↦ (hf j).2⟩
  intro i j he
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
  · rw [hg i hi, hg j hj] at he
    exact hp hi hj he
  · exact (hnot j hj (mem_image.mpr ⟨i, hi, (hg i hi).symm.trans he⟩)).elim
  · exact (hnot i hi (mem_image.mpr ⟨j, hj, (hg j hj).symm.trans he.symm⟩)).elim
  · simp only [g, dite_eq_right hi, dite_eq_right hj] at he
    exact congrArg Subtype.val (hq he)

/-- A partial Latin square. Row `i` has prescribed cells at the columns in `D i`. -/
structure IsPartial (D : α → Finset α) (p : α → α → α) : Prop where
  row : ∀ i, Set.InjOn (p i) (D i)
  col : ∀ i k j, j ∈ D i → j ∈ D k → p i j = p k j → i = k

variable {D : α → Finset α} {p : α → α → α}

/-- The invariant for filling nonempty rows in order of decreasing size.
When only singleton rows are left, use the bound on their number instead. -/
private theorem fill_rows (hp : IsPartial D p) (t : Finset α)
    (h : IsRectangle s f) (hd : Disjoint t s)
    (ha : ∀ i ∈ t, ∀ j ∈ D i, p i j ∉ s.image (fun k ↦ f k j))
    (hr : 2 * (#s + #t) ≤ Fintype.card α)
    (hb : t.Nonempty → 2 * #s + ∑ i ∈ t, #(D i) < Fintype.card α) :
    ∃ g, IsLatin g ∧ (∀ k ∈ s, g k = f k) ∧ ∀ i ∈ t, ∀ j ∈ D i, g i j = p i j := by
  induction t using Finset.strongInductionOn generalizing s f with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨i, hi, hmax⟩ := t.exists_max_image (fun k ↦ #(D k)) ht
      have his : i ∉ s := disjoint_left.mp hd hi
      let W := (t.erase i).biUnion fun k ↦ (D k).image fun j ↦ (j, p k j)
      have hW : #W ≤ ∑ k ∈ t.erase i, #(D k) :=
        card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
      have hfree (j : α) (hj : j ∈ D i) :
          (j, p i j) ∉ W ∧ p i j ∉ s.image (fun k ↦ f k j) := by
        refine ⟨?_, ha i hi j hj⟩
        intro hw
        obtain ⟨k, hk, hk'⟩ := mem_biUnion.mp hw
        obtain ⟨l, hl, he⟩ := mem_image.mp hk'
        obtain ⟨rfl, he⟩ := Prod.mk.inj he
        exact (mem_erase.mp hk).1 (hp.col k i l hl hj he)
      have hsum := t.sum_erase_add (fun k ↦ #(D k)) hi
      specialize hb ht
      obtain ⟨q, hq, he, hw, hx⟩ := extend_partial_row h (D i) (p i) (hp.row i) W hfree
        (by omega)
      have hrest (k : α) (hk : k ∈ t.erase i) (j : α) (hj : j ∈ D k) :
          p k j ∉ (insert i s).image (fun l ↦ update f i q l j) := by
        intro hm
        obtain ⟨l, hl, hh⟩ := mem_image.mp hm
        rcases mem_insert.mp hl with rfl | hl
        · rw [update_self] at hh
          apply hw j
          rw [hh]
          exact mem_biUnion.mpr ⟨k, hk, mem_image.mpr ⟨j, hj, rfl⟩⟩
        · rw [update_of_ne (show l ≠ i by rintro rfl; contradiction)] at hh
          exact ha k (mem_erase.mp hk).2 j hj (mem_image.mpr ⟨l, hl, hh⟩)
      have hd' : Disjoint (t.erase i) (insert i s) := by
        rw [disjoint_left]
        intro k hk hk'
        exact (mem_insert.mp hk').elim (mem_erase.mp hk).1
          (disjoint_left.mp hd (mem_erase.mp hk).2)
      have hs' := card_insert_of_notMem his
      have ht' := card_erase_add_one hi
      have hb' (hn : (t.erase i).Nonempty) :
          2 * #(insert i s) + ∑ k ∈ t.erase i, #(D k) < Fintype.card α := by
        by_cases hlarge : 2 ≤ #(D i)
        · omega
        have hsmall : (∑ k ∈ t.erase i, #(D k)) ≤ #(t.erase i) := by
          calc
            _ ≤ ∑ _ ∈ t.erase i, 1 := sum_le_sum fun k hk ↦
              (hmax k (mem_erase.mp hk).2).trans (by omega)
            _ = _ := by simp
        have := card_pos.mpr hn
        omega
      obtain ⟨g, hg, hg', hg''⟩ := ih _ (erase_ssubset hi) (h.insert_row his hq hx)
        hd' hrest (by omega) hb'
      refine ⟨g, hg, ?_, ?_⟩
      · intro k hk
        rw [hg' k (mem_insert_of_mem hk), update_of_ne (show k ≠ i by rintro rfl; contradiction)]
      · intro k hk j hj
        by_cases heq : k = i
        · subst k
          rw [hg' i (mem_insert_self _ _), update_self]
          exact he j hj
        · exact hg'' k (mem_erase.mpr ⟨heq, hk⟩) j hj
    · obtain ⟨g, hg, he⟩ := h.complete
      exact ⟨g, hg, he, fun i hi ↦ (ht ⟨i, hi⟩).elim⟩

/-- **Lemma 2 (Lindner), row formulation**. If fewer than `n` cells are prescribed in
at most `n / 2` rows, the partial square extends to a Latin square of the same order. -/
theorem IsPartial.complete_of_few_rows (hp : IsPartial D p)
    (hc : ∑ i, #(D i) < Fintype.card α)
    (hr : #{i | (D i).Nonempty} ≤ Fintype.card α / 2) :
    ∃ g, IsLatin g ∧ ∀ i j, j ∈ D i → g i j = p i j := by
  let t := univ.filter fun i ↦ (D i).Nonempty
  have h : IsRectangle ∅ p := ⟨by simp, by simp⟩
  have ht : (∑ i ∈ t, #(D i)) ≤ ∑ i, #(D i) :=
    sum_le_sum_of_subset (subset_univ _)
  change #t ≤ _ at hr
  obtain ⟨g, hg, _, he⟩ := fill_rows hp t h (by simp) (by simp) (by simp; omega)
    (by intro; rw [card_empty]; omega)
  exact ⟨g, hg, fun i j hj ↦ he i (mem_filter.mpr ⟨mem_univ _, j, hj⟩) j hj⟩

/-! ## Conjugation of the line array -/

/-- The set of prescribed cell positions. -/
def cells (D : α → Finset α) : Finset (α × α) := {z | z.2 ∈ D z.1}

@[simp] lemma mem_cells {i j : α} : (i, j) ∈ cells D ↔ j ∈ D i := by simp [cells]

lemma card_cells (D : α → Finset α) : #(cells D) = ∑ i, #(D i) := by
  rw [← card_sigma]
  apply card_bij' (fun z _ ↦ ⟨z.1, z.2⟩) (fun z _ ↦ (z.1, z.2))
  · simp [cells]
  · simp
  · simp
  · simp

/-- Which columns contain the symbol `x`? -/
def symbolCols (D : α → Finset α) (p : α → α → α) (x : α) : Finset α :=
  {j | ∃ i, j ∈ D i ∧ p i j = x}

/-- Exchange the row and symbol coordinates. -/
noncomputable def conjugate (D : α → Finset α) (p : α → α → α) (x j : α) : α :=
  if h : ∃ i, j ∈ D i ∧ p i j = x then h.choose else j

lemma conjugate_spec {x j : α} (hj : j ∈ symbolCols D p x) :
    j ∈ D (conjugate D p x j) ∧ p (conjugate D p x j) j = x := by
  have he := (mem_filter.mp hj).2
  rw [conjugate, dite_eq_left he]
  exact he.choose_spec

lemma IsPartial.conjugate_eq (hp : IsPartial D p) {i j : α} (hj : j ∈ D i) :
    j ∈ symbolCols D p (p i j) ∧ conjugate D p (p i j) j = i := by
  have hm : j ∈ symbolCols D p (p i j) := mem_filter.mpr ⟨mem_univ _, i, hj, rfl⟩
  obtain ⟨h₁, h₂⟩ := conjugate_spec hm
  exact ⟨hm, hp.col _ _ _ h₁ hj h₂⟩

theorem IsPartial.conjugate (hp : IsPartial D p) :
    IsPartial (symbolCols D p) (chapter36.conjugate D p) := by
  constructor
  · intro x j hj k hk he
    obtain ⟨hj', hj''⟩ := conjugate_spec hj
    obtain ⟨hk', hk''⟩ := conjugate_spec hk
    rw [he] at hj' hj''
    exact hp.row _ hj' hk' (hj''.trans hk''.symm)
  · intro x y j hx hy he
    have hh := (conjugate_spec hx).2
    rw [he] at hh
    exact hh.symm.trans (conjugate_spec hy).2

theorem IsPartial.card_conjugate (hp : IsPartial D p) :
    ∑ x, #(symbolCols D p x) = ∑ i, #(D i) := by
  rw [← card_cells, ← card_cells]
  apply card_bij' (fun z _ ↦ (chapter36.conjugate D p z.1 z.2, z.2))
    (fun z _ ↦ (p z.1 z.2, z.2))
  · rintro ⟨x, j⟩ hz
    exact mem_cells.mpr (conjugate_spec (mem_cells.mp hz)).1
  · rintro ⟨i, j⟩ hz
    exact mem_cells.mpr (hp.conjugate_eq (mem_cells.mp hz)).1
  · rintro ⟨x, j⟩ hz
    exact Prod.ext (conjugate_spec (mem_cells.mp hz)).2 rfl
  · rintro ⟨i, j⟩ hz
    exact Prod.ext (hp.conjugate_eq (mem_cells.mp hz)).2 rfl

/-- A completion of the conjugate gives a completion of the original partial square. -/
theorem IsPartial.of_conjugate_completion (hp : IsPartial D p) {q : α → α → α}
    (hq : IsLatin q) (he : ∀ x j, j ∈ symbolCols D p x → q x j = chapter36.conjugate D p x j) :
    ∃ g, IsLatin g ∧ ∀ i j, j ∈ D i → g i j = p i j := by
  have hinj (j : α) : Injective (fun x ↦ q x j) :=
    fun _ _ h ↦ hq.col j (mem_univ _) (mem_univ _) h
  have hs (i j : α) : ∃ x, q x j = i := Finite.injective_iff_surjective.mp (hinj j) i
  choose g hg using hs
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro i _ j k hj
    apply hq.row (g i k) (mem_univ _)
    rw [← hj, hg, hj, hg]
  · intro j i _ k _ hi
    exact (hg i j).symm.trans ((congrArg (fun x ↦ q x j) hi).trans (hg k j))
  · intro i j hj
    obtain ⟨hm, hc⟩ := hp.conjugate_eq hj
    apply hinj j
    exact (hg i j).trans ((he _ _ hm).trans hc).symm

/-- Completion is invariant under exchanging the row and symbol coordinates. -/
theorem IsPartial.conjugate_completion_iff (hp : IsPartial D p) :
    (∃ q, IsLatin q ∧ ∀ x j, j ∈ symbolCols D p x → q x j = chapter36.conjugate D p x j) ↔
      ∃ g, IsLatin g ∧ ∀ i j, j ∈ D i → g i j = p i j := by
  constructor
  · rintro ⟨q, hq, he⟩
    exact hp.of_conjugate_completion hq he
  · rintro ⟨g, hg, he⟩
    apply hp.conjugate.of_conjugate_completion hg
    intro i j hj
    obtain ⟨hj', h₁⟩ := conjugate_spec hj
    obtain ⟨hj'', h₂⟩ := conjugate_spec hj'
    conv_lhs => rw [← h₁]
    exact (he _ _ hj'').trans h₂

/-- Transposition preserves the line array condition. Together with the row-symbol
exchange this generates all permutations of the three coordinates. -/
theorem IsPartial.transpose (hp : IsPartial D p) :
    IsPartial (fun j ↦ {i | j ∈ D i}) (fun j i ↦ p i j) := by
  constructor
  · intro j i hi k hk he
    exact hp.col i k j (mem_filter.mp hi).2 (mem_filter.mp hk).2 he
  · intro j l i hj hl he
    exact hp.row i (mem_filter.mp hj).2 (mem_filter.mp hl).2 he

omit [DecidableEq α] in
lemma IsLatin.transpose (h : IsLatin f) : IsLatin (fun j i ↦ f i j) :=
  ⟨fun j _ _ _ he ↦ h.col j (mem_univ _) (mem_univ _) he,
    fun i _ _ _ _ he ↦ h.row i (mem_univ _) he⟩

/-- Transposition preserves completability in both directions. -/
theorem transpose_completion_iff :
    (∃ q, IsLatin q ∧ ∀ j i, i ∈ (univ.filter fun k ↦ j ∈ D k) → q j i = p i j) ↔
      ∃ g, IsLatin g ∧ ∀ i j, j ∈ D i → g i j = p i j := by
  constructor
  · rintro ⟨q, hq, he⟩
    exact ⟨_, hq.transpose, fun i j hj ↦ he j i (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨_, hg.transpose, fun j i hi ↦ he i j (mem_filter.mp hi).2⟩

/-- **Lemma 2 (Lindner)**. At most half the symbols occur among the prescribed cells. -/
theorem IsPartial.complete_of_few_symbols (hp : IsPartial D p)
    (hc : ∑ i, #(D i) < Fintype.card α)
    (hs : #{x | (symbolCols D p x).Nonempty} ≤ Fintype.card α / 2) :
    ∃ g, IsLatin g ∧ ∀ i j, j ∈ D i → g i j = p i j := by
  obtain ⟨_, hq, he⟩ := hp.conjugate.complete_of_few_rows
    (by rw [hp.card_conjugate]; exact hc) hs
  exact hp.of_conjugate_completion hq he

/-! ## The exchange in Smetaniuk's proof

For a fixed column and the spare column, follow the alternating path starting
at the row about to be filled. Swapping both entries on the entire reachable
set at once avoids a separate termination argument.
-/

section Exchange

variable {L B : Finset α} {v a : α}

/-- In rows `L`, all columns except `v` are already injective. Rows outside `s`
in `L` have the new symbol `a` in column `v` as a temporary entry.
The columns in `B` have not yet been used for an exchange. -/
private structure Stage (L s B : Finset α) (v a : α) (f : α → α → α) : Prop where
  sub : s ⊆ L
  spare : v ∉ B
  row : ∀ i ∈ L, Injective (f i)
  col : ∀ j, j ≠ v → Set.InjOn (fun i ↦ f i j) L
  last : Set.InjOn (fun i ↦ f i v) s
  fresh : ∀ i ∈ L, f i v = a ↔ i ∉ s
  unused : ∀ j ∈ B, ∀ i ∈ L, f i j ≠ a

private inductive Reach (s : Finset α) (f : α → α → α) (r j v : α) : α → Prop
  | start : Reach s f r j v r
  | step {i k : α} : Reach s f r j v i → k ∈ s → f i j = f k v → Reach s f r j v k

omit [Fintype α] [DecidableEq α] in
private lemma Reach.mem {r j k : α} [DecidableEq α] (h : Reach s f r j v k) :
    k ∈ insert r s := by
  cases h with
  | start => exact mem_insert_self _ _
  | step _ hk _ => exact mem_insert_of_mem hk

omit [Fintype α] in
private theorem Stage.exchange (H : Stage L s B v a f) {r j : α}
    (hr : r ∈ L) (hrs : r ∉ s) (hj : j ∈ B) :
    ∃ g, Stage L (insert r s) (B.erase j) v a g ∧ g r j = a ∧
      ∀ i k, (i ∉ insert r s ∨ (k ≠ v ∧ k ≠ j)) → g i k = f i k := by
  classical
  have hjv : j ≠ v := by rintro rfl; exact H.spare hj
  have hsub : insert r s ⊆ L := insert_subset hr H.sub
  have hrv : f r v = a := (H.fresh r hr).mpr hrs
  have hv : Set.InjOn (fun i ↦ f i v) (↑(insert r s) : Set α) := by
    rw [coe_insert, Set.injOn_insert (show r ∉ (s : Set α) from hrs)]
    refine ⟨H.last, ?_⟩
    rintro ⟨i, hi, h⟩
    exact (H.fresh i (H.sub hi)).mp (h.trans hrv) hi
  let R := Reach s f r j v
  have forward (i k : α) (hi : R i) (hk : k ∈ insert r s)
      (he : f i j = f k v) : R k := by
    rcases mem_insert.mp hk with rfl | hk
    · exact .start
    · exact .step hi hk he
  have backward (i k : α) (hi : R i) (hk : k ∈ L) (he : f i v = f k j) : R k := by
    cases hi with
    | start => exact (H.unused j hj k hk (he.symm.trans hrv)).elim
    | @step l _ hl _ he' =>
      have hlk : l = k := H.col j hjv (hsub hl.mem) hk (he'.trans he)
      exact hlk ▸ hl
  let g (i : α) := if R i then f i ∘ Equiv.swap j v else f i
  have g₁ (i : α) (hi : R i) : g i j = f i v := by simp [g, hi]
  have g₂ (i : α) (hi : R i) : g i v = f i j := by simp [g, hi]
  have g₃ (i : α) (hi : ¬R i) : g i = f i := by simp [g, hi]
  have other (i k : α) (hk : k ≠ v ∧ k ≠ j) : g i k = f i k := by
    simp [g, Equiv.swap_apply_of_ne_of_ne hk.2 hk.1, ite_apply]
  refine ⟨g, ⟨hsub, fun hn ↦ H.spare (mem_erase.mp hn).2, ?_, ?_, ?_, ?_, ?_⟩,
    (g₁ r .start).trans hrv, ?_⟩
  · intro i hi
    by_cases h : R i
    · simp only [g, ite_eq_left h]
      exact (H.row i hi).comp (Equiv.swap j v).injective
    · rw [g₃ i h]
      exact H.row i hi
  · intro l hl i hi k hk he
    change g i l = g k l at he
    by_cases h : l = j
    · subst l
      by_cases h₁ : R i <;> by_cases h₂ : R k
      · rw [g₁ i h₁, g₁ k h₂] at he
        exact hv h₁.mem h₂.mem he
      · rw [g₁ i h₁, g₃ k h₂] at he
        exact (h₂ (backward i k h₁ hk he)).elim
      · rw [g₃ i h₁, g₁ k h₂] at he
        exact (h₁ (backward k i h₂ hi he.symm)).elim
      · rw [g₃ i h₁, g₃ k h₂] at he
        exact H.col j hjv hi hk he
    · rw [other i l ⟨hl, h⟩, other k l ⟨hl, h⟩] at he
      exact H.col l hl hi hk he
  · intro i hi k hk he
    change g i v = g k v at he
    by_cases h₁ : R i <;> by_cases h₂ : R k
    · rw [g₂ i h₁, g₂ k h₂] at he
      exact H.col j hjv (hsub hi) (hsub hk) he
    · rw [g₂ i h₁, g₃ k h₂] at he
      exact (h₂ (forward i k h₁ hk he)).elim
    · rw [g₃ i h₁, g₂ k h₂] at he
      exact (h₁ (forward k i h₂ hi he.symm)).elim
    · rw [g₃ i h₁, g₃ k h₂] at he
      exact hv hi hk he
  · intro i hi
    by_cases h : R i
    · rw [g₂ i h]
      exact iff_of_false (H.unused j hj i hi) (not_not.mpr h.mem)
    · have hne : i ≠ r := by rintro rfl; exact h .start
      rw [g₃ i h, H.fresh i hi, mem_insert, or_iff_right hne]
  · intro k hk i hi
    obtain ⟨hkj, hkb⟩ := mem_erase.mp hk
    have hkv : k ≠ v := by rintro rfl; exact H.spare hkb
    rw [other i k ⟨hkv, hkj⟩]
    exact H.unused k hkb i hi
  · intro i k ha
    rcases ha with hn | hk
    · rw [g₃ i (fun h ↦ hn h.mem)]
    · exact other i k hk

/-! ### Choosing the order of exchanges

Instead of explicitly permuting the square into triangular form, choose the next
row and column as needed. `R` consists of unprocessed rows, `B` of available
columns, and `P` of prescribed cells still in those columns. The position
`(r,c)` of the new symbol is handled separately.
-/

variable {R : Finset α} {P : Finset (α × α)} {r c : α}

private structure Plan (R B : Finset α) (P : Finset (α × α)) (r c : α) : Prop where
  inside : ∀ z ∈ P, z.1 ∈ R ∧ z.2 ∈ B
  avoid : (r, c) ∉ P
  small : R.Nonempty → #P < #R
  enough : #R ≤ #B + 1
  pivot : r ∈ R → c ∈ B ∧ #B = #R

omit [Fintype α] in
private lemma Plan.next (H : Plan R B P r c) (hn : r ∈ R ∨ 1 < #R) :
    ∃ i ∈ R, ∃ j ∈ B, ∃ B' ⊆ B.erase j,
      (∀ z ∈ P, z.1 ≠ i) ∧ (i = r → j = c) ∧
        Plan (R.erase i) B' (P.filter fun z ↦ z.2 ∈ B') r c := by
  have hR : R.Nonempty := hn.elim (fun h ↦ ⟨r, h⟩) (fun h ↦ card_pos.mp (by omega))
  have hs := H.small hR
  have hB := H.enough
  have hready : ∃ i ∈ R, ∀ z ∈ P, z.1 ≠ i := by
    obtain ⟨i, hi, hnot⟩ := exists_mem_notMem_of_card_lt_card
      (show #(P.image Prod.fst) < #R from lt_of_le_of_lt card_image_le hs)
    exact ⟨i, hi, fun z hz he ↦ hnot (mem_image.mpr ⟨z, hz, he⟩)⟩
  have restrict (i : α) (B' : Finset α) (h : ∀ z ∈ P, z.1 ≠ i) :
      ∀ z ∈ P.filter (fun z ↦ z.2 ∈ B'), z.1 ∈ R.erase i ∧ z.2 ∈ B' := by
    intro z hz
    obtain ⟨hz, hk⟩ := mem_filter.mp hz
    exact ⟨mem_erase.mpr ⟨h z hz, (H.inside z hz).1⟩, hk⟩
  have drop (B' : Finset α) (h : ∀ z ∈ P, z.2 ∈ B' → False) :
      #(P.filter fun z ↦ z.2 ∈ B') = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun z hz ↦ h z (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have decrease {z : α × α} (hz : z ∈ P) (B' : Finset α) (h : z.2 ∉ B') :
      #(P.filter fun w ↦ w.2 ∈ B') < #P := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨z, hz, fun hw ↦ h (mem_filter.mp hw).2⟩
  by_cases hp : r ∈ R ∧ ∀ z ∈ P, z.1 ≠ r
  · obtain ⟨hr, hfree⟩ := hp
    obtain ⟨hc, he⟩ := H.pivot hr
    have hr' := card_erase_add_one hr
    have hc' := card_erase_add_one hc
    obtain ⟨B', hsub, hsize, hsmall⟩ : ∃ B' ⊆ B.erase c, #(R.erase r) ≤ #B' + 1 ∧
        ((R.erase r).Nonempty → #(P.filter fun z ↦ z.2 ∈ B') < #(R.erase r)) := by
      by_cases hw : P.Nonempty
      · obtain ⟨z, hz⟩ := hw
        let B' := (B.erase c).erase z.2
        have hle : #(B.erase c) ≤ #B' + 1 := by
          unfold B'
          by_cases h : z.2 ∈ B.erase c
          · rw [card_erase_of_mem h]; omega
          · rw [erase_eq_of_notMem h]; omega
        have := decrease hz B' (notMem_erase _ _)
        exact ⟨B', erase_subset _ _, by omega, by intro; omega⟩
      · refine ⟨B.erase c, Subset.rfl, by omega, fun h ↦ ?_⟩
        rw [drop _ (fun z hz _ ↦ hw ⟨z, hz⟩)]
        exact card_pos.mpr h
    exact ⟨r, hr, c, hc, B', hsub, hfree, fun _ ↦ rfl, restrict r B' hfree,
      fun h ↦ H.avoid (mem_filter.mp h).1, hsmall, hsize,
      fun h ↦ (notMem_erase _ _ h).elim⟩
  obtain ⟨i, hi, hfree⟩ := hready
  have hir : i ≠ r := by rintro rfl; exact hp ⟨hi, hfree⟩
  have hi' := card_erase_add_one hi
  obtain ⟨j, hj, hjc, hdec⟩ : ∃ j ∈ B, (r ∈ R → j ≠ c) ∧
      ((R.erase i).Nonempty → #(P.filter fun z ↦ z.2 ∈ B.erase j) < #(R.erase i)) := by
    by_cases hr : r ∈ R
    · have hnot : ¬∀ z ∈ P, z.1 ≠ r := fun h ↦ hp ⟨hr, h⟩
      push Not at hnot
      obtain ⟨⟨k, l⟩, hz, he⟩ := hnot
      change k = r at he
      subst k
      have := decrease hz (B.erase l) (notMem_erase _ _)
      exact ⟨l, (H.inside _ hz).2, fun _ he ↦ H.avoid (he ▸ hz), by intro; omega⟩
    · by_cases hw : P.Nonempty
      · obtain ⟨z, hz⟩ := hw
        have := decrease hz (B.erase z.2) (notMem_erase _ _)
        exact ⟨z.2, (H.inside _ hz).2, fun h ↦ (hr h).elim, by intro; omega⟩
      · have hr₂ := hn.resolve_left hr
        obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #B by omega)
        refine ⟨j, hj, fun h ↦ (hr h).elim, fun h ↦ ?_⟩
        rw [drop _ (fun z hz _ ↦ hw ⟨z, hz⟩)]
        exact card_pos.mpr h
  have hj' := card_erase_add_one hj
  refine ⟨i, hi, j, hj, B.erase j, Subset.rfl, hfree, fun h ↦ (hir h).elim,
    restrict i _ hfree, fun h ↦ H.avoid (mem_filter.mp h).1, hdec, by omega, ?_⟩
  intro hr
  have hr' := (mem_erase.mp hr).2
  obtain ⟨hc, he⟩ := H.pivot hr'
  exact ⟨mem_erase.mpr ⟨(hjc hr').symm, hc⟩, by omega⟩

omit [Fintype α] in
private theorem perform_exchanges (hR : R ⊆ L) (H : Stage L (L \ R) B v a f)
    (Q : Plan R B P r c) :
    ∃ g, IsRectangle L g ∧ (r ∈ R → g r c = a) ∧
      ∀ i k, k ≠ v → (k ∉ B ∨ (i, k) ∈ P) → g i k = f i k := by
  induction R using Finset.strongInductionOn generalizing B P f with
  | _ R ih =>
    by_cases hn : r ∈ R ∨ 1 < #R
    · obtain ⟨i, hi, j, hj, B', hsub, hfree, hp, Q'⟩ := Q.next hn
      have hli := hR hi
      have hi' : i ∉ L \ R := fun h ↦ (mem_sdiff.mp h).2 hi
      obtain ⟨g, hg, ha, he⟩ := H.exchange hli hi' hj
      have heq : L \ R.erase i = insert i (L \ R) := by
        ext k
        simp only [mem_sdiff, mem_erase, mem_insert]
        by_cases h : k = i
        · subst k; simp [hli]
        · simp [h]
      have hstage : Stage L (L \ R.erase i) B' v a g := by
        rw [heq]
        exact ⟨hg.sub, fun h ↦ hg.spare (hsub h), hg.row, hg.col, hg.last, hg.fresh,
          fun k hk ↦ hg.unused k (hsub hk)⟩
      obtain ⟨g', hg', ha', he'⟩ := ih _ (erase_ssubset hi)
        (Subset.trans (erase_subset _ _) hR) hstage Q'
      refine ⟨g', hg', ?_, ?_⟩
      · intro hr
        by_cases h : i = r
        · subst i
          have h' := hp rfl
          subst j
          have hcv : c ≠ v := by rintro rfl; exact H.spare hj
          exact (he' r c hcv (.inl fun h ↦ notMem_erase _ _ (hsub h))).trans ha
        · exact ha' (mem_erase.mpr ⟨Ne.symm h, hr⟩)
      · intro l k hkv hk
        have hkeep : k ∉ B' ∨ (l, k) ∈ P.filter (fun z ↦ z.2 ∈ B') := by
          by_cases h : k ∈ B'
          · exact .inr (mem_filter.mpr ⟨hk.resolve_left (not_not.mpr (mem_erase.mp
              (hsub h)).2), h⟩)
          · exact .inl h
        rw [he' l k hkv hkeep]
        apply he
        by_cases hkj : k = j
        · subst k
          have hz := hk.resolve_left (not_not.mpr hj)
          have hl : l ∈ R := (Q.inside _ hz).1
          exact .inl fun h ↦ (mem_insert.mp h).elim (hfree _ hz)
            (fun h' ↦ (mem_sdiff.mp h').2 hl)
        · exact .inr ⟨hkv, hkj⟩
    · refine ⟨f, ⟨H.row, ?_⟩, fun h ↦ (hn (.inl h)).elim, fun _ _ _ _ ↦ rfl⟩
      intro j
      by_cases hj : j = v
      · subst j
        intro i hi k hk he
        change f i v = f k v at he
        have hiff (l : α) (hl : l ∈ L) : f l v = a ↔ l ∈ R := by
          rw [H.fresh l hl, mem_sdiff]
          simp [hl]
        by_cases h : i ∈ R
        · have hk' := (hiff k hk).mp (he.symm.trans ((hiff i hi).mpr h))
          exact card_le_one.mp (le_of_not_gt (fun h ↦ hn (.inr h))) i h k hk'
        · have hk' : k ∉ R := fun h' ↦ h ((hiff i hi).mp (he.trans ((hiff k hk).mpr h')))
          exact H.last (mem_sdiff.mpr ⟨hi, h⟩) (mem_sdiff.mpr ⟨hk, hk'⟩) he
      · exact H.col j hj

end Exchange

/-! ## Induction on the order of the square -/

private def Completion (β : Type u) [Fintype β] : Prop :=
  ∀ {D : β → Finset β} {p : β → β → β}, IsPartial D p →
    (∑ i, #(D i)) < Fintype.card β →
    ∃ g, IsLatin g ∧ ∀ i j, j ∈ D i → g i j = p i j

/-- Drop an unused row, an unused column, and the distinguished symbol.
The equivalences identify the three remaining alphabets of size `n - 1`. -/
private theorem smaller_square (hp : IsPartial D p) (b v a : α) (P : Finset (α × α))
    (hP : ∀ z ∈ P, z.1 ≠ b ∧ z.2 ≠ v ∧ z.2 ∈ D z.1 ∧ p z.1 z.2 ≠ a)
    (hcard : #P < Fintype.card α - 1) (ih : Completion ↥(univ.erase b)) :
    ∃ f, Stage (univ.erase b) ∅ (univ.erase v) v a f ∧
      ∀ z ∈ P, f z.1 z.2 = p z.1 z.2 := by
  let L := univ.erase b
  let B := univ.erase v
  let A := univ.erase a
  let C : L ≃ B := Fintype.equivOfCardEq (by
    simp [L, B])
  let E : L ≃ A := Fintype.equivOfCardEq (by
    simp [L, A])
  let D' (i : L) := (univ : Finset L).filter fun j ↦ (i.val, (C j).val) ∈ P
  let p' (i j : L) : L := if h : p i.val (C j).val ∈ A then E.symm ⟨_, h⟩ else i
  have spec (i j : L) (hj : j ∈ D' i) :
      (C j).val ∈ D i.val ∧ (E (p' i j)).val = p i.val (C j).val := by
    obtain ⟨_, _, h₁, h₂⟩ := hP _ (mem_filter.mp hj).2
    have hm : p i.val (C j).val ∈ A := mem_erase.mpr ⟨h₂, mem_univ _⟩
    exact ⟨h₁, by simp only [p', dite_eq_left hm, Equiv.apply_symm_apply]⟩
  have hp' : IsPartial D' p' := by
    constructor
    · intro i j hj k hk he
      apply C.injective
      apply Subtype.ext
      apply hp.row i.val (spec i j hj).1 (spec i k hk).1
      rw [← (spec i j hj).2, ← (spec i k hk).2, he]
    · intro i k j hj hk he
      apply Subtype.ext
      apply hp.col _ _ _ (spec i j hj).1 (spec k j hk).1
      rw [← (spec i j hj).2, ← (spec k j hk).2, he]
  have hc' : (∑ i, #(D' i)) < Fintype.card L := by
    rw [← card_cells, Fintype.card_coe]
    have hL : #L = Fintype.card α - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]
    rw [hL]
    apply lt_of_le_of_lt _ hcard
    apply card_le_card_of_injOn (fun z : L × L ↦ (z.1.val, (C z.2).val))
    · rintro ⟨i, j⟩ hz
      exact (mem_filter.mp (mem_cells.mp hz)).2
    · intro x _ y _ he
      have hh := Prod.mk.inj he
      exact Prod.ext (Subtype.ext hh.1) (C.injective (Subtype.ext hh.2))
  obtain ⟨q, hq, he⟩ := ih hp' hc'
  let f (i j : α) := if hi : i ∈ L then
      if hj : j ∈ B then (E (q ⟨i, hi⟩ (C.symm ⟨j, hj⟩))).val else a
    else a
  have hf (i j : α) (hi : i ∈ L) (hj : j ∈ B) :
      f i j = (E (q ⟨i, hi⟩ (C.symm ⟨j, hj⟩))).val := by
    simp only [f, dite_eq_left hi, dite_eq_left hj]
  have hv (i : α) : f i v = a := by simp [f, B]
  have hne (i j : α) (hi : i ∈ L) (hj : j ∈ B) : f i j ≠ a := by
    rw [hf i j hi hj]
    exact (mem_erase.mp (E (q ⟨i, hi⟩ (C.symm ⟨j, hj⟩))).property).1
  refine ⟨f, ⟨empty_subset _, notMem_erase _ _, ?_, ?_, by simp, ?_,
    fun j hj i hi ↦ hne i j hi hj⟩, ?_⟩
  · intro i hi j k hh
    by_cases hj : j = v
    · subst j
      by_contra hn
      exact hne i k hi (mem_erase.mpr ⟨Ne.symm hn, mem_univ _⟩) (hh.symm.trans (hv i))
    have hj' : j ∈ B := mem_erase.mpr ⟨hj, mem_univ _⟩
    by_cases hk : k = v
    · subst k
      exact (hne i j hi hj' (hh.trans (hv i))).elim
    have hk' : k ∈ B := mem_erase.mpr ⟨hk, mem_univ _⟩
    rw [hf i j hi hj', hf i k hi hk'] at hh
    exact congrArg Subtype.val (C.symm.injective
      (hq.row ⟨i, hi⟩ (mem_univ _) (E.injective (Subtype.ext hh))))
  · intro j hj i hi k hk hh
    have hj' : j ∈ B := mem_erase.mpr ⟨hj, mem_univ _⟩
    change f i j = f k j at hh
    rw [hf i j hi hj', hf k j hk hj'] at hh
    exact congrArg Subtype.val (hq.col (C.symm ⟨j, hj'⟩)
      (mem_univ _) (mem_univ _) (E.injective (Subtype.ext hh)))
  · intro i _
    simp [hv]
  · rintro ⟨i, j⟩ hz
    obtain ⟨hi, hj, _⟩ := hP _ hz
    have hi' : i ∈ L := mem_erase.mpr ⟨hi, mem_univ _⟩
    have hj' : j ∈ B := mem_erase.mpr ⟨hj, mem_univ _⟩
    have hm : C.symm ⟨j, hj'⟩ ∈ D' ⟨i, hi'⟩ := by
      apply mem_filter.mpr
      exact ⟨mem_univ _, by simpa only [Equiv.apply_symm_apply] using hz⟩
    change f i j = p i j
    rw [hf i j hi' hj', he _ _ hm]
    simpa only [Equiv.apply_symm_apply] using (spec _ _ hm).2

private theorem IsPartial.exists_singleton (hp : IsPartial D p)
    (hc : ∑ i, #(D i) < Fintype.card α)
    (hs : Fintype.card α / 2 < #{x | (symbolCols D p x).Nonempty}) :
    ∃ a r c, c ∈ D r ∧ p r c = a ∧
      ∀ i j, j ∈ D i → p i j = a → i = r ∧ j = c := by
  let t := univ.filter fun x ↦ (symbolCols D p x).Nonempty
  have hex : ∃ a, #(symbolCols D p a) = 1 := by
    by_contra! h
    have hbound : #t * 2 ≤ ∑ x, #(symbolCols D p x) := by
      calc
        _ = ∑ _ ∈ t, 2 := by simp
        _ ≤ ∑ x ∈ t, #(symbolCols D p x) := by
          apply sum_le_sum
          intro x hx
          have hpos := card_pos.mpr (mem_filter.mp hx).2
          specialize h x
          omega
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    rw [hp.card_conjugate] at hbound
    change _ < #t at hs
    omega
  obtain ⟨a, ha⟩ := hex
  obtain ⟨c, he⟩ := card_eq_one.mp ha
  have hm : c ∈ symbolCols D p a := by rw [he]; exact mem_singleton_self _
  obtain ⟨h₁, h₂⟩ := conjugate_spec hm
  refine ⟨a, _, c, h₁, h₂, ?_⟩
  intro i j hj hij
  have hjc : j ∈ symbolCols D p a := mem_filter.mpr ⟨mem_univ _, i, hj, hij⟩
  rw [he, mem_singleton] at hjc
  subst j
  exact ⟨hp.col _ _ _ hj h₁ (hij.trans h₂.symm), rfl⟩

private theorem completion_by_card (n : ℕ) :
    ∀ (α : Type u) [Fintype α] [DecidableEq α], Fintype.card α = n → Completion α := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α _ _ hn D p hp hc
    by_cases hs : #{x | (symbolCols D p x).Nonempty} ≤ Fintype.card α / 2
    · exact hp.complete_of_few_symbols hc hs
    obtain ⟨a, r, c, hrc, ha, huniq⟩ := hp.exists_singleton hc (lt_of_not_ge hs)
    have hsize : #(cells D) < #(univ : Finset α) := by
      rw [card_cells, card_univ]
      exact hc
    obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_image_le (f := Prod.fst)) hsize)
    obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_image_le (f := Prod.snd)) hsize)
    have hrow (z : α × α) (hz : z ∈ cells D) : z.1 ≠ b :=
      fun h ↦ hb (mem_image.mpr ⟨z, hz, h⟩)
    have hcol (z : α × α) (hz : z ∈ cells D) : z.2 ≠ v :=
      fun h ↦ hv (mem_image.mpr ⟨z, hz, h⟩)
    let L := univ.erase b
    let B := univ.erase v
    let P := (cells D).erase (r, c)
    have hm : (r, c) ∈ cells D := mem_cells.mpr hrc
    have hL : #L = Fintype.card α - 1 := by simp [L]
    have hB : #B = Fintype.card α - 1 := by simp [B]
    have hP (z : α × α) (hz : z ∈ P) :
        z.1 ≠ b ∧ z.2 ≠ v ∧ z.2 ∈ D z.1 ∧ p z.1 z.2 ≠ a := by
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      have hj : z.2 ∈ D z.1 := mem_cells.mp hz
      refine ⟨hrow z hz, hcol z hz, hj, fun he ↦ hne ?_⟩
      exact Prod.ext (huniq _ _ hj he).1 (huniq _ _ hj he).2
    have hcard : #P < Fintype.card α - 1 := by
      have h := card_erase_add_one hm
      rw [card_cells] at h
      unfold P
      omega
    have hlt : Fintype.card L < n := by rw [Fintype.card_coe, hL]; omega
    obtain ⟨f, H, he⟩ := smaller_square hp b v a P hP hcard (ih _ hlt L rfl)
    have hr : r ∈ L := mem_erase.mpr ⟨hrow _ hm, mem_univ _⟩
    have hj : c ∈ B := mem_erase.mpr ⟨hcol _ hm, mem_univ _⟩
    have Q : Plan L B P r c := by
      refine ⟨?_, notMem_erase _ _, by intro; omega, by omega, fun _ ↦ ⟨hj, by omega⟩⟩
      intro z hz
      exact ⟨mem_erase.mpr ⟨(hP z hz).1, mem_univ _⟩,
        mem_erase.mpr ⟨(hP z hz).2.1, mem_univ _⟩⟩
    have H' : Stage L (L \ L) B v a f := by rw [sdiff_self]; exact H
    obtain ⟨g, hg, hg₁, hg₂⟩ := perform_exchanges Subset.rfl H' Q
    obtain ⟨g', hg', hkeep⟩ := hg.complete
    refine ⟨g', hg', ?_⟩
    intro i j hj
    have hij := mem_cells.mpr hj
    rw [hkeep i (mem_erase.mpr ⟨hrow _ hij, mem_univ _⟩)]
    by_cases h : (i, j) = (r, c)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact (hg₁ hr).trans ha.symm
    · have hz : (i, j) ∈ P := mem_erase.mpr ⟨h, hij⟩
      exact (hg₂ i j (hcol _ hij) (.inr hz)).trans (he _ hz)

/-- **Smetaniuk's theorem (the Evans conjecture)**.
Any partial Latin square of order `n` with fewer than `n` prescribed cells extends to
a Latin square of the same order, preserving every prescribed entry. -/
theorem IsPartial.complete (hp : IsPartial D p) (hc : ∑ i, #(D i) < Fintype.card α) :
    ∃ g, IsLatin g ∧ ∀ i j, j ∈ D i → g i j = p i j :=
  completion_by_card _ α rfl hp hc

/-- The non-strict formulation also covers the empty alphabet, where natural
subtraction gives `0 - 1 = 0`. -/
theorem smetaniuk (hp : IsPartial D p) (hc : ∑ i, #(D i) ≤ Fintype.card α - 1) :
    ∃ g, IsLatin g ∧ ∀ i j, j ∈ D i → g i j = p i j := by
  by_cases hn : Fintype.card α = 0
  · have := Fintype.card_eq_zero_iff.mp hn
    exact ⟨p, ⟨fun i ↦ isEmptyElim i, fun j ↦ isEmptyElim j⟩, fun _ _ _ ↦ rfl⟩
  exact hp.complete (by omega)

/-! ## Examples and sharpness -/

/-- When only one row is blank, the missing symbol in each column is forced. -/
theorem IsRectangle.unique_last_row {r : α} (h : IsRectangle (univ.erase r) f) :
    ∃! g, IsLatin g ∧ ∀ i ∈ univ.erase r, g i = f i := by
  obtain ⟨g, hg, he⟩ := h.complete
  refine ⟨g, ⟨hg, he⟩, ?_⟩
  rintro q ⟨hq, hq'⟩
  have hold (i : α) (hi : i ≠ r) : q i = g i := by
    have hm := mem_erase.mpr ⟨hi, mem_univ i⟩
    exact (hq' i hm).trans (he i hm).symm
  funext i j
  by_cases hi : i = r
  · subst i
    have hinj : Injective (fun k ↦ g k j) :=
      fun _ _ h ↦ hg.col j (mem_univ _) (mem_univ _) h
    obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.mp hinj (q r j)
    change g k j = q r j at hk
    by_cases hkr : k = r
    · exact hkr ▸ hk.symm
    rw [← hold k hkr] at hk
    exact (hkr (hq.col j (mem_univ _) (mem_univ _) hk)).elim
  · rw [hold i hi]

/-- Rotate a prescribed first row cyclically to fill the rest of the square. -/
theorem cyclic_completion {n : ℕ} [NeZero n] {q : Fin n → Fin n} (hq : Injective q) :
    IsLatin (fun i j ↦ q (i + j)) ∧ ∀ j, q (0 + j) = q j := by
  exact ⟨⟨fun _ _ _ _ h ↦ add_left_cancel (hq h),
    fun _ _ _ _ _ h ↦ add_right_cancel (hq h)⟩, fun _ ↦ by rw [zero_add]⟩

/-- The bound is best possible for every order at least two. Fill all but column `b`
of row `b` with the column names, then put `b` in column `b` of another row. -/
theorem exists_noncompletable (hn : 2 ≤ Fintype.card α) :
    ∃ (D : α → Finset α) (p : α → α → α),
      IsPartial D p ∧ (∑ i, #(D i)) = Fintype.card α ∧
        ¬∃ g, IsLatin g ∧ ∀ i j, j ∈ D i → g i j = p i j := by
  have := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨b, c, hbc⟩ := exists_pair_ne α
  let D (i : α) := if i = b then univ.erase b else if i = c then {b} else ∅
  have hD (i j : α) : j ∈ D i ↔ (i = b ∧ j ≠ b) ∨ (i = c ∧ j = b) := by
    by_cases hi : i = b
    · subst i; simp [D, hbc]
    · by_cases hi' : i = c
      · subst i; simp [D, hbc.symm]
      · simp [D, hi, hi']
  refine ⟨D, fun _ j ↦ j, ⟨fun _ _ _ _ _ h ↦ h, ?_⟩, ?_, ?_⟩
  · intro i k j hi hk _
    rcases (hD _ _).mp hi with ⟨rfl, hj⟩ | ⟨rfl, rfl⟩
    · simpa [hD, hj, eq_comm] using hk
    · simpa [hD, eq_comm] using hk
  · have hsize (i : α) : #(D i) =
        (if i = b then Fintype.card α - 1 else 0) + (if i = c then 1 else 0) := by
      by_cases hi : i = b
      · subst i; simp [D, hbc]
      · by_cases hi' : i = c
        · subst i; simp [D, hbc.symm]
        · simp [D, hi, hi']
    simp_rw [hsize]
    rw [sum_add_distrib]
    simp
    omega
  · rintro ⟨g, hg, he⟩
    have hne : g b b ≠ b := by
      intro hh
      have hh' := he c b ((hD c b).mpr (.inr ⟨rfl, rfl⟩))
      exact hbc (hg.col b (mem_univ _) (mem_univ _) (hh.trans hh'.symm))
    have hh := he b (g b b) ((hD _ _).mpr (.inl ⟨rfl, hne⟩))
    exact hne (hg.row b (mem_univ _) hh)

end chapter36

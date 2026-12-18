/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalBook.Chapter_30

/-!
# Uniqueness in the Erdős–Ko–Rado theorem

Chapter 30, p. 215. Equality in Katona's bound forces equality on every circle.
Exchanging two consecutive labels changes at most two arcs. This propagates a
preference for one label over another to all possible choices of the other labels.
-/

public section

open Finset Fintype Nat

namespace chapter30

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} {A : Finset (Finset X)}

private lemma exact_circle (hk : 0 < k) (hn : 2 * k < card X)
    (hi : (A : Set (Finset X)).Intersecting) (hs : (A : Set (Finset X)).Sized k)
    (he : #A = (card X - 1).choose (k - 1)) (f : Numbering X) :
    #{i | arcSet k f i ∈ A} = k := by
  let : NeZero (card X) := ⟨by omega⟩
  let w (g : Numbering X) := #{i | arcSet k g i ∈ A}
  have hw (g : Numbering X) (_ : g ∈ (univ : Finset (Numbering X))) : w g ≤ k := by
    refine katona_arc_lemma hn.le _ ?_
    intro i hi' j hj
    obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp
      (hi (mem_filter.mp hi').2 (mem_filter.mp hj).2)
    simp only [arcSet, mem_inter, mem_filter, mem_univ, true_and] at hx
    exact ⟨g x, mem_inter.mpr hx⟩
  apply (sum_eq_sum_iff_of_le hw).mp _ f (mem_univ f)
  have hc (i : Fin (card X)) :
      #{g : Numbering X | arcSet k g i ∈ A} = #A * (k ! * (card X - k)!) := by
    rw [card_eq_sum_card_fiberwise (f := fun g => arcSet k g i) (t := A)
      (by intro g hg; exact (mem_filter.mp hg).2)]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun B hB => ?_
    rw [← card_arcSet_eq i (hs hB)]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hB
  change (∑ g : Numbering X, #{i | arcSet k g i ∈ A}) = _
  simp only [Finset.card_filter]
  rw [sum_comm]
  simp_rw [← Finset.card_filter, hc]
  simp only [sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, he]
  rw [mul_left_comm, choose_pred_mul_eq hk (by omega)]
  simp [mul_comm]

private lemma arrange (hn : 2 * (k + 1) < card X)
    {C D : Finset X} {a b : X} (hc : #C = k) (hd : #D = k)
    (ha : a ∉ C ∪ D) (hb : b ∉ C ∪ D) (hab : a ≠ b) (hcd : Disjoint C D) :
    ∃ f : Numbering X, (f a).val = k ∧ (f b).val = k + 1 ∧
      (∀ x ∈ C, (f x).val < k) ∧ (∀ x ∈ D, k + 1 < (f x).val ∧ (f x).val < 2 * (k + 1)) ∧
      ∀ x ∉ insert a (insert b (C ∪ D)), 2 * (k + 1) ≤ (f x).val := by
  let R := (insert a (insert b (C ∪ D)))ᶜ
  have hr : #R = card X - 2 * (k + 1) := by
    dsimp only [R]
    rw [card_compl, card_insert_of_notMem (by simp [hab, ha]),
      card_insert_of_notMem hb, card_union_of_disjoint hcd, hc, hd]
    omega
  let c := Fintype.equivFinOfCardEq (show Fintype.card C = k by simp [hc])
  let d := Fintype.equivFinOfCardEq (show Fintype.card D = k by simp [hd])
  let e := Fintype.equivFinOfCardEq (show Fintype.card R = card X - 2 * (k + 1) by simp [hr])
  let pos (x : X) : ℕ :=
    if h : x ∈ C then (c ⟨x, h⟩).val else if ha : x = a then k else if hb : x = b then k + 1
    else if hD : x ∈ D then (d ⟨x, hD⟩).val + (k + 2)
    else (e ⟨x, by simp [R]; tauto⟩).val + 2 * (k + 1)
  have hpos (x : X) : pos x < card X := by
    dsimp [pos]
    split_ifs <;> omega
  let p (x : X) : Fin (card X) := ⟨pos x, hpos x⟩
  have hinj : Function.Injective p := by
    intro x y he
    have hh : pos x = pos y := congrArg Fin.val he
    dsimp only [pos] at hh
    split_ifs at hh <;> first | omega | exact Subtype.mk.inj (c.injective (Fin.ext hh)) |
      exact Subtype.mk.inj (d.injective (Fin.ext (Nat.add_right_cancel hh))) |
      exact Subtype.mk.inj (e.injective (Fin.ext (Nat.add_right_cancel hh))) | assumption |
      solve_by_elim [Eq.trans, Eq.symm]
  let f : Numbering X := Equiv.ofBijective p
    ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hinj, by simp⟩)
  have hf (x : X) : (f x).val = pos x := rfl
  simp only [not_or, mem_union] at ha hb
  refine ⟨f, by simp [hf, pos, ha.1], by simp [hf, pos, hb.1, hab.symm], ?_, ?_, ?_⟩
  · intro x hx
    rw [hf]
    simp [pos, hx]
  · intro x hx
    have hx' := disjoint_right.mp hcd hx
    have hxa : x ≠ a := by rintro rfl; exact ha.2 hx
    have hxb : x ≠ b := by rintro rfl; exact hb.2 hx
    simp [hf, pos, hx', hxa, hxb, hx]
    omega
  · intro x hx
    simp only [mem_insert, mem_union, not_or] at hx
    simp [hf, pos, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

omit [Fintype X] in
private lemma propagate {W : Finset X} {P : Finset X → Prop}
    (hstep : ∀ C ⊆ W, #C = k → P C → ∀ a ∈ C, ∀ b ∈ W, b ∉ C → P (insert b (C.erase a)))
    {C D : Finset X} (hc : C ⊆ W) (hd : D ⊆ W) (hc' : #C = k) (hd' : #D = k)
    (hpc : P C) : P D := by
  induction hn : #(C \ D) using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h : C ⊆ D
    · rwa [← eq_of_subset_of_card_le h (by omega)]
    obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp h
    obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp
      (show ¬D ⊆ C from fun h' => h (eq_of_subset_of_card_le h' (by omega)).symm.subset)
    let E := insert b (C.erase a)
    have hlt : #(E \ D) < n := by
      rw [← hn]
      apply card_lt_card
      refine ⟨?_, fun ht => ?_⟩
      · intro x hx
        simp only [E, mem_sdiff, mem_insert, mem_erase] at hx ⊢
        grind
      · have := ht (mem_sdiff.mpr ⟨ha, ha'⟩)
        simp [E, show a ≠ b by rintro rfl; contradiction] at this
    have hcE : #E = k := by
      dsimp only [E]
      rw [card_insert_of_notMem (by simp [hb']), card_erase_of_mem ha]
      have := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    exact ih _ hlt (insert_subset (hd hb) ((erase_subset _ _).trans hc)) hcE
      (hstep C hc hc' hpc a ha b (hd hb) hb') rfl

private lemma exists_flip (hn : 2 * (k + 1) < card X)
    (hi : (A : Set (Finset X)).Intersecting) (hs : (A : Set (Finset X)).Sized (k + 1))
    (he : #A = (card X - 1).choose k) :
    ∃ C ∈ A, ∃ a ∈ C, ∃ b ∉ C, insert b (C.erase a) ∉ A := by
  obtain ⟨C, hC⟩ := Finset.card_pos.mp (show 0 < #A by rw [he]; exact Nat.choose_pos (by omega))
  have hc : #C = k + 1 := hs hC
  obtain ⟨D, hd, hd'⟩ := exists_subset_card_eq (show k + 1 ≤ #Cᶜ by rw [card_compl]; omega)
  by_contra! h
  have hD : D ∈ A := propagate (P := fun B => B ∈ A)
    (fun B _ _ hB a ha b _ hb => h B hB a ha b hb) (subset_univ C) (subset_univ D) hc hd' hC
  exact hi hD hC (disjoint_left.mpr fun _ hx => mem_compl.mp (hd hx))

set_option maxHeartbeats 800000 in
private lemma transfer (hn : 2 * (k + 1) < card X)
    (hi : (A : Set (Finset X)).Intersecting) (hs : (A : Set (Finset X)).Sized (k + 1))
    (he : #A = (card X - 1).choose k)
    {C D : Finset X} {a b : X} (hc : #C = k) (hd : #D = k)
    (ha : a ∉ C ∪ D) (hb : b ∉ C ∪ D) (hab : a ≠ b) (hcd : Disjoint C D)
    (hC : insert a C ∈ A ∧ insert b C ∉ A) : insert a D ∈ A ∧ insert b D ∉ A := by
  let : NeZero (card X) := ⟨by omega⟩
  obtain ⟨f, fa, fb, fc, fd, fr⟩ := arrange hn hc hd ha hb hab hcd
  let g := (Equiv.swap a b).trans f
  let z : Fin (card X) := ⟨0, by omega⟩
  let p : Fin (card X) := ⟨k + 1, by omega⟩
  have heq (i : Fin (card X)) (hz : i ≠ z) (hp : i ≠ p) :
      arcSet (k + 1) f i = arcSet (k + 1) g i := by
    have hz' : i.val ≠ 0 := fun h => hz (Fin.ext h)
    have hp' : i.val ≠ k + 1 := fun h => hp (Fin.ext h)
    ext x
    simp only [arcSet, mem_filter, mem_univ, true_and, mem_arc, g, Equiv.trans_apply]
    by_cases h : x = a
    · rw [h, Equiv.swap_apply_left]
      omega
    by_cases h' : x = b
    · rw [h', Equiv.swap_apply_right]
      omega
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  simp only [mem_union, not_or] at ha hb
  have hfp (x : X) :
      (x ∈ arcSet (k + 1) f z ↔ x ∈ insert a C) ∧
      (x ∈ arcSet (k + 1) f p ↔ x ∈ insert b D) := by
    simp only [arcSet, mem_filter, mem_univ, true_and, mem_arc, z, p, mem_insert]
    by_cases h : x = a
    · subst x
      simp [ha.1, ha.2, hab, fa]
      omega
    by_cases h' : x = b
    · subst x
      simp [hb.1, hb.2, hab.symm, fb]
    simp only [h, h', false_or]
    by_cases h₁ : x ∈ C
    · have := fc x h₁
      simp [h₁, disjoint_left.mp hcd h₁]
      constructor <;> omega
    by_cases h₂ : x ∈ D
    · have := fd x h₂
      simp [h₁, h₂]
      constructor <;> omega
    have := fr x (by simp [h, h', h₁, h₂])
    simp [h₁, h₂]
    constructor <;> omega
  have fz := Finset.ext fun x => (hfp x).1
  have fp := Finset.ext fun x => (hfp x).2
  have gzp : arcSet (k + 1) g z = insert b C ∧ arcSet (k + 1) g p = insert a D := by
    have hmem (x : X) (i : Fin (card X)) :
        x ∈ arcSet (k + 1) g i ↔ Equiv.swap a b x ∈ arcSet (k + 1) f i := by
      simp only [arcSet, mem_filter, mem_univ, true_and]
      rfl
    constructor <;> ext x <;> simp only [hmem, fz, fp, mem_insert] <;> by_cases h : x = a
    all_goals try solve | subst x; simp [ha, hb, hab, hab.symm]
    all_goals by_cases h' : x = b
    all_goals try solve | subst x; simp [ha, hb, hab, hab.symm]
    all_goals simp [Equiv.swap_apply_of_ne_of_ne h h', h, h']
  let w (e : Numbering X) (i : Fin (card X)) := if arcSet (k + 1) e i ∈ A then 1 else 0
  have hh (e : Numbering X) :
      w e z + (w e p + ∑ i ∈ (univ.erase z).erase p, w e i) = k + 1 := by
    rw [add_sum_erase _ _ (show p ∈ univ.erase z by simp [z, p]), add_sum_erase _ _ (mem_univ z)]
    exact (card_filter _ _).symm.trans (exact_circle (by omega) hn hi hs he e)
  have heq' : ∑ i ∈ (univ.erase z).erase p, w f i = ∑ i ∈ (univ.erase z).erase p, w g i := by
    refine sum_congr rfl fun i hi' => ?_
    simp only [mem_erase] at hi'
    simp only [w, heq i hi'.2.1 hi'.1]
  have h := (hh f).trans (hh g).symm
  rw [heq', ← add_assoc, ← add_assoc] at h
  have h' := Nat.add_right_cancel h
  simp only [w, fz, fp, gzp.1, gzp.2, hC.1, hC.2, ite_true, ite_false] at h'
  split_ifs at h' <;> first | omega | exact ⟨by assumption, by assumption⟩

/-- For more than twice as many points as the set size, every extremal
intersecting family is a complete star. -/
theorem erdos_ko_rado_unique (hk : 0 < k) (hn : 2 * k < card X)
    (hi : (A : Set (Finset X)).Intersecting) (hs : (A : Set (Finset X)).Sized k)
    (he : #A = (card X - 1).choose (k - 1)) : ∃ a : X, A = kStar k a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨B, hB, a, ha, b, hb, hB'⟩ := exists_flip hn hi hs he
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  let W := (insert a {b} : Finset X)ᶜ
  let P (C : Finset X) := insert a C ∈ A ∧ insert b C ∉ A
  have aux {C : Finset X} : C ⊆ W ↔ a ∉ C ∧ b ∉ C := by
    simp only [W, subset_iff, mem_compl, mem_insert, mem_singleton]
    grind
  have tr {C D : Finset X} (hc : C ⊆ W) (hd : D ⊆ W) (hc' : #C = k) (hd' : #D = k)
      (hcd : Disjoint C D) (h : P C) : P D :=
    transfer hn hi hs he hc' hd' (by simp [(aux.mp hc).1, (aux.mp hd).1])
      (by simp [(aux.mp hc).2, (aux.mp hd).2]) hab hcd h
  have avoid (C : Finset X) (hc : #C ≤ k + 1) :
      ∃ D ⊆ W, #D = k ∧ Disjoint D C := by
    obtain ⟨D, hd, hd'⟩ := exists_subset_card_eq
      (show k ≤ #(insert a (insert b C))ᶜ by
        rw [card_compl]
        have := card_insert_le b C
        have := card_insert_le a (insert b C)
        omega)
    simp only [subset_iff, mem_compl, mem_insert, not_or] at hd
    exact ⟨D, aux.mpr ⟨fun h => (hd h).1 rfl, fun h => (hd h).2.1 rfl⟩, hd',
      disjoint_left.mpr fun _ h => (hd h).2.2⟩
  have allP (D : Finset X) (hd : D ⊆ W) (hd' : #D = k) : P D := by
    have hc : B.erase a ⊆ W := aux.mpr (by simp [hb])
    have hc' : #(B.erase a) = k := by rw [card_erase_of_mem ha, hs hB]; rfl
    have hp : P (B.erase a) := ⟨by rwa [insert_erase ha], hB'⟩
    refine propagate ?_ hc hd hc' hd' hp
    intro C hc hc' hp i hci j hj hj'
    obtain ⟨E, hw, he', hdj⟩ := avoid (insert j C) (by rw [card_insert_of_notMem hj', hc'])
    have hdC := hdj.mono_right (subset_insert j C)
    apply tr hw (insert_subset hj ((erase_subset _ _).trans hc)) he'
    · rw [card_insert_of_notMem (by simp [hj']), card_erase_of_mem hci]
      have := Finset.card_pos.mpr ⟨i, hci⟩
      omega
    · exact hdj.mono_right (insert_subset_insert j (erase_subset _ _))
    exact tr hc hw hc' he' hdC.symm hp
  refine ⟨a, eq_of_subset_of_card_le ?_ (by rw [card_kStar hk, he])⟩
  intro C hc
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hs hc⟩, ?_⟩
  by_contra haC
  obtain ⟨E, hw, he', hdj⟩ := avoid C (hs hc).le
  exact hi (allP E hw he').1 hc (disjoint_insert_left.mpr ⟨haC, hdj⟩)

end chapter30

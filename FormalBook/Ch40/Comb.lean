/-
Copyright 2026 AItoBit. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AItoBit
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharpness example for the art gallery theorem

The tips of the teeth are five units apart on the horizontal axis. At height
`y` between zero and one each tooth has half-width `y`. Between heights one
and two the teeth merge into a single trapezoid. The two outer slopes continue
straight to the top, so the bottom gaps and the top give one horizontal wall
per tooth in addition to its two sloping walls.
-/

@[expose] public section

namespace chapter40

open Finset

variable {m : ℕ}

/-- The horizontal coordinate of tooth `i`. -/
def center (i : Fin m) : ℝ := 5 * i.val

/-- The distance between the first and last tips for a nonempty comb. -/
def span (m : ℕ) : ℝ := 5 * ((m : ℝ) - 1)

/-- The closed comb with `m` teeth. -/
def comb (m : ℕ) : Set (ℝ × ℝ) :=
  {z | -z.2 ≤ z.1 ∧ z.1 ≤ span m + z.2 ∧ z.2 ≤ 2 ∧
    (1 ≤ z.2 ∨ ∃ i : Fin m, |z.1 - center i| ≤ z.2)}

private lemma center_bounds (i : Fin m) : 0 ≤ center i ∧ center i ≤ span m := by
  have h : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  unfold center span
  exact ⟨by positivity, by linarith⟩

private lemma center_gap {i j : Fin m} (h : i < j) : center i + 5 ≤ center j := by
  have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
  unfold center
  linarith

private lemma same_center {x : ℝ} {i j : Fin m}
    (hi : |x - center i| ≤ 2) (hj : |x - center j| ≤ 2) : i = j := by
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp hj
  rcases lt_trichotomy i j with h | h | h
  · linarith [center_gap h]
  · exact h
  · linarith [center_gap h]

lemma tip_mem_comb (i : Fin m) : (center i, 0) ∈ comb m := by
  obtain ⟨h₁, h₂⟩ := center_bounds i
  exact ⟨by simpa, by simpa, by norm_num, .inr ⟨i, by simp⟩⟩

/-- A guard seeing a tip lies in the extension of its triangle. Take a point
sufficiently close to that tip along the sight line to exclude all other teeth. -/
theorem visible_tip {g : ℝ × ℝ} {i : Fin m}
    (h : segment ℝ g (center i, 0) ⊆ comb m) : |g.1 - center i| ≤ g.2 := by
  have hy : g.2 ≤ 2 := (h (left_mem_segment ℝ _ _)).2.2.1
  let d := |g.1 - center i|
  have hd : 0 ≤ d := abs_nonneg _
  let t := 1 / (d + 3)
  have ht : 0 < t := by unfold t; positivity
  have he : t * (d + 3) = 1 := one_div_mul_cancel (by linarith : d + 3 ≠ 0)
  have ht' : 3 * t ≤ 1 := by nlinarith [mul_nonneg ht.le hd]
  have hz := h (show t • g + (1 - t) • (center i, (0 : ℝ)) ∈
      segment ℝ g (center i, 0) from ⟨t, 1 - t, ht.le, by linarith, by ring, rfl⟩)
  have hx : |t * g.1 + (1 - t) * center i - center i| = t * d := by
    rw [show t * g.1 + (1 - t) * center i - center i = t * (g.1 - center i) by ring,
      abs_mul, abs_of_pos ht]
  have hy' : t * g.2 < 1 := by nlinarith
  have hs := hz.2.2.2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero] at hs
  obtain ⟨j, hj⟩ := hs.resolve_left hy'.not_ge
  have hji := same_center (i := i) (j := j) (x := t * g.1 + (1 - t) * center i)
    (by rw [hx]; nlinarith) (by linarith)
  subst j
  rw [hx] at hj
  exact (mul_le_mul_iff_right₀ ht).mp hj

/-- Two distinct tips cannot be watched from one point. -/
theorem visible_tips_eq {g : ℝ × ℝ} {i j : Fin m}
    (hi : segment ℝ g (center i, 0) ⊆ comb m)
    (hj : segment ℝ g (center j, 0) ⊆ comb m) : i = j := by
  have hy : g.2 ≤ 2 := (hi (left_mem_segment ℝ _ _)).2.2.1
  exact same_center ((visible_tip hi).trans hy) ((visible_tip hj).trans hy)

/-- The lower bound allows arbitrary guard locations, including the boundary. -/
theorem comb_lower_bound (G : Finset (ℝ × ℝ))
    (h : ∀ z ∈ comb m, ∃ g ∈ G, segment ℝ g z ⊆ comb m) : m ≤ #G := by
  choose g hg hs using fun i : Fin m ↦ h (center i, 0) (tip_mem_comb i)
  have hinj : Function.Injective g := by
    intro i j he
    exact visible_tips_eq (hs i) (by rw [he]; exact hs j)
  simpa using Fintype.card_le_of_injective (fun i ↦ (⟨g i, hg i⟩ : G))
    (fun _ _ he ↦ hinj (congrArg Subtype.val he))

/-- Each guard stands on the line where its tooth joins the central hall. -/
def post (i : Fin m) : ℝ × ℝ := (center i, 1)

private lemma post_sees {z : ℝ × ℝ} (hz : z ∈ comb m) (i : Fin m)
    (h : 1 ≤ z.2 ∨ |z.1 - center i| ≤ z.2) : segment ℝ (post i) z ⊆ comb m := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨hx, hx', hy, _⟩ := hz
  obtain ⟨hc, hc'⟩ := center_bounds i
  simp only [comb, Set.mem_ofPred_eq, post, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [congrArg (fun t ↦ t * span m) hab]
  · nlinarith
  · rcases h with h | h
    · exact .inl (by nlinarith)
    · refine .inr ⟨i, ?_⟩
      obtain ⟨hl, hr⟩ := abs_le.mp h
      rw [abs_le]
      have h' : a * center i + b * center i = center i := by rw [← add_mul, hab, one_mul]
      constructor <;> nlinarith

/-- The lower bound is attained for every positive number of teeth. -/
theorem comb_upper_bound (hm : 0 < m) :
    ∃ G : Finset (ℝ × ℝ), #G = m ∧ ∀ z ∈ comb m, ∃ g ∈ G, segment ℝ g z ⊆ comb m := by
  classical
  have hi : Function.Injective (post : Fin m → ℝ × ℝ) := by
    intro i j he
    have hc : center i = center j := congrArg Prod.fst he
    exact same_center (x := center i) (by simp) (by simp [hc])
  refine ⟨univ.image post, by rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin], ?_⟩
  intro z hz
  obtain ⟨i, h⟩ : ∃ i : Fin m, 1 ≤ z.2 ∨ |z.1 - center i| ≤ z.2 := by
    rcases hz.2.2.2 with h | ⟨i, h⟩
    · exact ⟨⟨0, hm⟩, .inl h⟩
    · exact ⟨i, .inr h⟩
  exact ⟨post i, mem_image_of_mem _ (mem_univ _), post_sees hz i h⟩

/-! ## The walls of the comb -/

namespace Comb

private lemma first_center (hm : 0 < m) : center (⟨0, hm⟩ : Fin m) = 0 := by
  simp [center]

private lemma last_center {i : Fin m} (h : i.val + 1 = m) : center i = span m := by
  have he : (i.val : ℝ) + 1 = m := by exact_mod_cast h
  unfold center span
  linarith

private lemma next_center (i : Fin m) (hi : i.val + 1 < m) :
    center (⟨i.val + 1, hi⟩ : Fin m) = center i + 5 := by
  simp [center]
  ring

/-- Left and right slopes stop at the spine, except for the outermost two. -/
def left (i : Fin m) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ (if i.val = 0 then 2 else 1) ∧ z.1 = center i - z.2}

/-- The right slope of a tooth, extended for the rightmost tooth. -/
def right (i : Fin m) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ (if i.val + 1 = m then 2 else 1) ∧ z.1 = center i + z.2}

/-- The horizontal wall after a tooth, with the top assigned to the last tooth. -/
def horizontal (i : Fin m) : Set (ℝ × ℝ) :=
  if i.val + 1 = m then {z | z.2 = 2 ∧ -2 ≤ z.1 ∧ z.1 ≤ span m + 2}
  else {z | z.2 = 1 ∧ center i + 1 ≤ z.1 ∧ z.1 ≤ center i + 4}

private lemma closed_comb (m : ℕ) : IsClosed (comb m) := by
  simp only [comb, Set.ofPred_and, Set.ofPred_or, Set.ofPred_exists]
  exact (isClosed_le continuous_snd.neg continuous_fst).inter
    ((isClosed_le continuous_fst (continuous_const.add continuous_snd)).inter
      ((isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).union
          (isClosed_iUnion_of_finite fun _ ↦
            isClosed_le (continuous_fst.sub continuous_const).abs continuous_snd))))

private lemma strict_interior {z : ℝ × ℝ} (hl : -z.2 < z.1)
    (hr : z.1 < span m + z.2) (ht : z.2 < 2)
    (hy : 1 < z.2 ∨ ∃ i : Fin m, |z.1 - center i| < z.2) : z ∈ interior (comb m) := by
  let U : Set (ℝ × ℝ) := {w | -w.2 < w.1 ∧ w.1 < span m + w.2 ∧ w.2 < 2 ∧
    (1 < w.2 ∨ ∃ i : Fin m, |w.1 - center i| < w.2)}
  have hs : U ⊆ comb m := by
    rintro w ⟨hl, hr, ht, hy⟩
    exact ⟨hl.le, hr.le, ht.le, hy.imp le_of_lt (fun ⟨i, h⟩ ↦ ⟨i, h.le⟩)⟩
  apply interior_maximal hs _ (show z ∈ U from ⟨hl, hr, ht, hy⟩)
  simp only [U, Set.ofPred_and, Set.ofPred_or, Set.ofPred_exists]
  exact (isOpen_lt continuous_snd.neg continuous_fst).inter
    ((isOpen_lt continuous_fst (continuous_const.add continuous_snd)).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).union
          (isOpen_iUnion fun _ ↦
            isOpen_lt (continuous_fst.sub continuous_const).abs continuous_snd))))

private lemma gap_wall (hm : 0 < m) {z : ℝ × ℝ} (hy : z.2 = 1)
    (hl : -z.2 < z.1) (hr : z.1 < span m + z.2)
    (hn : ∀ i : Fin m, 1 ≤ |z.1 - center i|) : ∃ i : Fin m, z ∈ horizontal i := by
  let t := univ.filter fun i : Fin m ↦ center i + 1 ≤ z.1
  let b : Fin m := ⟨0, hm⟩
  have h₀ : center b = 0 := first_center hm
  have hb : b ∈ t := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases le_abs.mp (hn b) with h | h <;> linarith
  obtain ⟨i, hi, hmax⟩ := t.exists_max_image Fin.val ⟨b, hb⟩
  have hx := (mem_filter.mp hi).2
  have hi' : i.val + 1 ≠ m := by
    intro he
    linarith [last_center he]
  let j : Fin m := ⟨i.val + 1, by omega⟩
  have hj : center j = center i + 5 := next_center i _
  have hx' : z.1 < center j + 1 := by
    by_contra! h
    exact Nat.not_succ_le_self i.val (hmax j (mem_filter.mpr ⟨mem_univ _, h⟩))
  refine ⟨i, ?_⟩
  rw [horizontal, ite_eq_right hi']
  refine ⟨hy, hx, ?_⟩
  rcases le_abs.mp (hn j) with h | h <;> linarith

private lemma frontier_wall (hm : 0 < m) {z : ℝ × ℝ} (hz : z ∈ frontier (comb m)) :
    ∃ i : Fin m, z ∈ left i ∨ z ∈ right i ∨ z ∈ horizontal i := by
  rw [(closed_comb m).frontier_eq] at hz
  obtain ⟨⟨hl, hr, ht, hy⟩, hout⟩ := hz
  have h₀ : 0 ≤ z.2 := by
    rcases hy with h | ⟨i, h⟩
    · linarith
    · exact (abs_nonneg _).trans h
  let k : Fin m := ⟨m - 1, by omega⟩
  have hk : k.val + 1 = m := by simp [k]; omega
  rcases hl.eq_or_lt with he | hl
  · refine ⟨⟨0, hm⟩, .inl ⟨h₀, by simpa, ?_⟩⟩
    rw [first_center hm, zero_sub, he]
  rcases hr.eq_or_lt with he | hr
  · exact ⟨k, .inr (.inl ⟨h₀, by simpa [hk], by rw [last_center hk, he]⟩)⟩
  rcases ht.eq_or_lt with he | ht
  · refine ⟨k, .inr (.inr ?_)⟩
    rw [horizontal, ite_eq_left hk]
    exact ⟨he, by linarith, by linarith⟩
  have hys : z.2 ≤ 1 := le_of_not_gt fun h ↦ hout (strict_interior hl hr ht (.inl h))
  have hn (i : Fin m) : z.2 ≤ |z.1 - center i| :=
    le_of_not_gt fun h ↦ hout (strict_interior hl hr ht (.inr ⟨i, h⟩))
  rcases hy with hy | ⟨i, hi⟩
  · obtain ⟨i, hi⟩ := gap_wall hm (le_antisymm hys hy) hl hr (fun i ↦ hy.trans (hn i))
    exact ⟨i, .inr (.inr hi)⟩
  · have he := hi.antisymm (hn i)
    rcases le_total (z.1 - center i) 0 with h | h
    · rw [abs_of_nonpos h] at he
      exact ⟨i, .inl ⟨h₀, by split <;> linarith, by linarith⟩⟩
    · rw [abs_of_nonneg h] at he
      exact ⟨i, .inr (.inl ⟨h₀, by split <;> linarith, by linarith⟩)⟩

private lemma boundary {z : ℝ × ℝ} (hz : z ∈ comb m)
    (hout : (∀ δ : ℝ, 0 < δ → (z.1, z.2 - δ) ∉ comb m) ∨
      ∀ δ : ℝ, 0 < δ → (z.1, z.2 + δ) ∉ comb m) : z ∈ frontier (comb m) := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hz, Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  rcases hout with h | h
  · refine ⟨_, h (ε / 2) (by linarith), ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp
    rw [max_lt_iff, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  · refine ⟨_, h (ε / 2) (by linarith), ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp
    rw [max_lt_iff, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith

private lemma lower_boundary {z : ℝ × ℝ} (hz : z ∈ comb m)
    (hy : z.2 ≤ 1) (h : ∀ i : Fin m, z.2 ≤ |z.1 - center i|) :
    z ∈ frontier (comb m) := by
  apply boundary hz
  left
  intro δ hδ hm
  rcases hm.2.2.2 with he | ⟨i, hi⟩
  · change 1 ≤ z.2 - δ at he
    linarith
  · change |z.1 - center i| ≤ z.2 - δ at hi
    linarith [h i]

private lemma slant_near {z : ℝ × ℝ} (i : Fin m) (h : z ∈ left i ∨ z ∈ right i) :
    |z.1 - center i| = z.2 := by
  rcases h with ⟨hy, _, hx⟩ | ⟨hy, _, hx⟩
  · rw [hx, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hy]
  · rw [hx, add_sub_cancel_left, abs_of_nonneg hy]

private lemma slope_frontier (i : Fin m) {z : ℝ × ℝ} (h : z ∈ left i ∨ z ∈ right i) :
    z ∈ frontier (comb m) := by
  obtain ⟨hl, hr⟩ := center_bounds i
  have he := slant_near i h
  have htop : z.2 ≤ 2 := by
    rcases h with ⟨_, hy, _⟩ | ⟨_, hy, _⟩ <;> split at hy <;> linarith
  have hz : z ∈ comb m := by
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp he.le
    exact ⟨by linarith, by linarith, htop, .inr ⟨i, he.le⟩⟩
  by_cases hy : z.2 ≤ 1
  · apply lower_boundary hz hy
    intro j
    by_contra! hlt
    have hij := same_center (i := i) (j := j) (x := z.1) (by linarith) (by linarith)
    subst j
    linarith
  apply boundary hz
  left
  intro δ hd hm
  rcases h with ⟨_, h₁, hx⟩ | ⟨_, h₁, hx⟩
  · split at h₁
    · next hi =>
        have hc : center i = 0 := by simp [center, hi]
        have := hm.1
        dsimp at this
        linarith
    · contradiction
  · split at h₁
    · next hi =>
        have := hm.2.1
        dsimp at this
        linarith [last_center hi]
    · contradiction

private lemma horizontal_frontier (i : Fin m) {z : ℝ × ℝ} (h : z ∈ horizontal i) :
    z ∈ frontier (comb m) := by
  unfold horizontal at h
  split at h
  · obtain ⟨hy, hl, hr⟩ := h
    apply boundary (show z ∈ comb m from
      ⟨by linarith, by linarith, hy.le, .inl (by linarith)⟩)
    right
    intro δ hδ hm
    have := hm.2.2.1
    dsimp at this
    linarith
  · next hi =>
      obtain ⟨hy, hl, hr⟩ := h
      have hnext : i.val + 1 < m := by omega
      have h₁ := (center_bounds i).1
      have h₂ := (center_bounds (⟨i.val + 1, hnext⟩ : Fin m)).2
      rw [next_center i hnext] at h₂
      apply lower_boundary (show z ∈ comb m from
        ⟨by linarith, by linarith, by linarith, .inl hy.ge⟩) hy.le
      intro k
      rcases lt_trichotomy i k with h | h | h
      · exact le_abs.mpr (.inr (by linarith [center_gap h]))
      · subst k
        exact le_abs.mpr (.inl (by linarith))
      · exact le_abs.mpr (.inl (by linarith [center_gap h]))

/-- Two slants and one horizontal wall per tooth. -/
abbrev Index (m : ℕ) := Fin m ⊕ Fin m ⊕ Fin m

/-- The family of walls. -/
def wall : Index m → Set (ℝ × ℝ)
  | .inl i => left i
  | .inr (.inl i) => right i
  | .inr (.inr i) => horizontal i

/-- The listed segments cover exactly the topological boundary of the comb. -/
theorem frontier_eq (hm : 0 < m) : frontier (comb m) = ⋃ i : Index m, wall i := by
  ext z
  rw [Set.mem_iUnion]
  constructor
  · intro hz
    obtain ⟨i, h | h | h⟩ := frontier_wall hm hz
    · exact ⟨.inl i, h⟩
    · exact ⟨.inr (.inl i), h⟩
    · exact ⟨.inr (.inr i), h⟩
  · rintro ⟨i | (i | i), h⟩
    · exact slope_frontier i (.inl h)
    · exact slope_frontier i (.inr h)
    · exact horizontal_frontier i h

private lemma slope_segment (x k h : ℝ) (hh : 0 < h) :
    ∃ a b : ℝ × ℝ, a ≠ b ∧
      {z : ℝ × ℝ | 0 ≤ z.2 ∧ z.2 ≤ h ∧ z.1 = x + k * z.2} = segment ℝ a b := by
  refine ⟨(x, 0), (x + k * h, h), fun he ↦ hh.ne (congrArg Prod.snd he), ?_⟩
  ext z
  constructor
  · rintro ⟨hy, hy', hx⟩
    let t := z.2 / h
    have ht : 0 ≤ t := div_nonneg hy hh.le
    have ht' : t ≤ 1 := (div_le_one hh).mpr hy'
    have hty : t * h = z.2 := div_mul_cancel₀ _ hh.ne'
    refine ⟨1 - t, t, sub_nonneg.mpr ht', ht, by ring, ?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_zero, zero_add]
    · rw [hx, ← hty]
      ring
    · exact hty
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_zero, zero_add]
    refine ⟨mul_nonneg hb hh.le, by nlinarith, ?_⟩
    rw [show a = 1 - b by linarith]
    ring

private lemma flat_segment (x w y : ℝ) (hw : x < w) :
    ∃ a b : ℝ × ℝ, a ≠ b ∧
      {z : ℝ × ℝ | z.2 = y ∧ x ≤ z.1 ∧ z.1 ≤ w} = segment ℝ a b := by
  refine ⟨(x, y), (w, y), fun he ↦ hw.ne (congrArg Prod.fst he), ?_⟩
  ext z
  constructor
  · rintro ⟨hy, hx, hx'⟩
    let t := (z.1 - x) / (w - x)
    have hw' := sub_pos.mpr hw
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hw'.le
    have ht' : t ≤ 1 := (div_le_one hw').mpr (by linarith)
    have htx : t * (w - x) = z.1 - x := div_mul_cancel₀ _ hw'.ne'
    refine ⟨1 - t, t, sub_nonneg.mpr ht', ht, by ring, ?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    rw [show a = 1 - b by linarith]
    refine ⟨by ring, by nlinarith, ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) (sub_nonneg.mpr hw.le)]

/-- All walls are nondegenerate straight line segments. -/
theorem wall_segment (j : Index m) : ∃ a b, a ≠ b ∧ wall j = segment ℝ a b := by
  rcases j with i | (i | i)
  · simpa only [wall, left, neg_one_mul, sub_eq_add_neg] using
      slope_segment (center i) (-1) (if i.val = 0 then 2 else 1) (by split <;> norm_num)
  · simpa only [wall, right, one_mul] using
      slope_segment (center i) 1 (if i.val + 1 = m then 2 else 1) (by split <;> norm_num)
  · rw [wall, horizontal]
    split
    · obtain ⟨hl, hr⟩ := center_bounds i
      exact flat_segment _ _ _ (by linarith)
    · exact flat_segment _ _ _ (by linarith)

private lemma not_horizontal (x : ℝ) (i : Fin m) :
    (x, (1 : ℝ) / 2) ∉ horizontal i := by
  simp only [horizontal]
  split <;> norm_num

private lemma unique_slant (i : Fin m) (x : ℝ) (hx : |x - center i| ≤ 2)
    (j : Fin m) (hj : (x, (1 : ℝ) / 2) ∈ left j ∨ (x, (1 : ℝ) / 2) ∈ right j) :
    i = j := by
  have he : |x - center j| = 1 / 2 := slant_near _ hj
  exact same_center hx (by linarith)

private lemma top_exclusive (j : Index m) (hj : ((0 : ℝ), (2 : ℝ)) ∈ wall j) :
    ∃ k : Fin m, k.val + 1 = m ∧ j = .inr (.inr k) := by
  rcases j with k | (k | k)
  · simp only [wall, left, Set.mem_ofPred_eq] at hj
    obtain ⟨_, hh, he⟩ := hj
    split at hh
    · next hk => simp [center, hk] at he
    · norm_num at hh
  · simp only [wall, right, Set.mem_ofPred_eq] at hj
    linarith [hj.2.2, (center_bounds k).1]
  · refine ⟨k, ?_, rfl⟩
    by_contra hn
    norm_num [wall, horizontal, hn] at hj

private lemma gap_exclusive (i : Fin m) (j : Index m)
    (hj : (center i + 2, (1 : ℝ)) ∈ wall j) : .inr (.inr i) = j := by
  have hslant (k : Fin m) (h : (center i + 2, (1 : ℝ)) ∈ left k ∨
      (center i + 2, (1 : ℝ)) ∈ right k) : False := by
    have he : |center i + 2 - center k| = 1 := slant_near _ h
    have hik := same_center (x := center i + 2) (i := i) (j := k)
      (by rw [add_sub_cancel_left]; norm_num) (by linarith)
    subst k
    rw [add_sub_cancel_left] at he
    norm_num at he
  rcases j with k | (k | k)
  · exact (hslant k (.inl hj)).elim
  · exact (hslant k (.inr hj)).elim
  · rw [wall, horizontal] at hj
    split at hj
    · norm_num at hj
    · simp only [Set.mem_ofPred_eq] at hj
      rcases lt_trichotomy i k with h | h | h
      · linarith [center_gap h, hj.2.1]
      · rw [h]
      · linarith [center_gap h, hj.2.2]

/-- Every wall has a point on no other wall. In particular no segment can be
removed from this boundary description. -/
theorem exclusive (i : Index m) :
    ∃ z ∈ wall i, ∀ j : Index m, z ∈ wall j → i = j := by
  rcases i with i | (i | i)
  · let x := center i - 1 / 2
    have hx : |x - center i| ≤ 2 := by unfold x; rw [abs_le]; constructor <;> linarith
    refine ⟨(x, 1 / 2), ⟨by norm_num, by dsimp; split <;> norm_num, rfl⟩, ?_⟩
    rintro (j | (j | j)) hj
    · rw [unique_slant i x hx j (.inl hj)]
    · have he := unique_slant i x hx j (.inr hj)
      subst j
      have hh : center i - 1 / 2 = center i + 1 / 2 := hj.2.2
      linarith
    · exact (not_horizontal x j hj).elim
  · let x := center i + 1 / 2
    have hx : |x - center i| ≤ 2 := by unfold x; rw [abs_le]; constructor <;> linarith
    refine ⟨(x, 1 / 2), ⟨by norm_num, by dsimp; split <;> norm_num, rfl⟩, ?_⟩
    rintro (j | (j | j)) hj
    · have he := unique_slant i x hx j (.inl hj)
      subst j
      have hh : center i + 1 / 2 = center i - 1 / 2 := hj.2.2
      linarith
    · rw [unique_slant i x hx j (.inr hj)]
    · exact (not_horizontal x j hj).elim
  · by_cases hi : i.val + 1 = m
    · refine ⟨(0, 2), ?_, ?_⟩
      · obtain ⟨hl, hr⟩ := center_bounds i
        rw [wall, horizontal, ite_eq_left hi]
        exact ⟨rfl, by norm_num, by dsimp; linarith⟩
      · intro j hj
        obtain ⟨k, hk, rfl⟩ := top_exclusive j hj
        rw [Fin.ext (show i.val = k.val by omega)]
    · refine ⟨(center i + 2, 1), ?_, gap_exclusive i⟩
      rw [wall, horizontal, ite_eq_right hi]
      exact ⟨rfl, by dsimp; linarith, by dsimp; linarith⟩

theorem wall_injective : Function.Injective (wall : Index m → Set (ℝ × ℝ)) := by
  intro i j he
  obtain ⟨z, hz, hu⟩ := exclusive i
  exact hu j (he ▸ hz)

/-- An exact, irredundant cover of the boundary by `3m` distinct walls. -/
theorem walls (hm : 0 < m) :
    ∃ W : Finset (Set (ℝ × ℝ)), #W = 3 * m ∧
      (∀ w ∈ W, ∃ a b, a ≠ b ∧ w = segment ℝ a b) ∧
      frontier (comb m) = ⋃₀ (W : Set (Set (ℝ × ℝ))) := by
  classical
  refine ⟨univ.image (wall : Index m → Set (ℝ × ℝ)), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ wall_injective, card_univ]
    simp only [Index, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact wall_segment i
  · rw [frontier_eq hm, coe_image, coe_univ, Set.image_univ, Set.sUnion_range]

/-! ### No other segment cover uses fewer walls -/

open Filter Topology

private lemma closed_wall (i : Index m) : IsClosed (wall i) := by
  rcases i with i | (i | i)
  · simp only [wall, left, Set.ofPred_and]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_eq continuous_fst (continuous_const.sub continuous_snd)))
  · simp only [wall, right, Set.ofPred_and]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_eq continuous_fst (continuous_const.add continuous_snd)))
  · rw [wall, horizontal]
    split <;> simp only [Set.ofPred_and] <;>
      exact (isClosed_eq continuous_snd continuous_const).inter
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_le continuous_fst continuous_const))

private def coord : Index m → ℝ × ℝ → ℝ
  | .inl _, z => z.1 + z.2
  | .inr (.inl _), z => z.1 - z.2
  | .inr (.inr _), z => z.2

private lemma coord_constant {i : Index m} {z w : ℝ × ℝ} (hz : z ∈ wall i)
    (hw : w ∈ wall i) : coord i z = coord i w := by
  rcases i with i | (i | i)
  · change z.1 + z.2 = w.1 + w.2
    rw [hz.2.2, hw.2.2, sub_add_cancel, sub_add_cancel]
  · change z.1 - z.2 = w.1 - w.2
    rw [hz.2.2, hw.2.2, add_sub_cancel_right, add_sub_cancel_right]
  · change z.2 = w.2
    simp only [wall, horizontal] at hz hw
    split at hz <;> rename_i hh <;> simp [hh] at hw <;> exact hz.1.trans hw.1.symm

private lemma along (hm : 0 < m) {i : Index m} {z w : ℝ × ℝ} (hz : z ∈ wall i)
    (hu : ∀ j : Index m, z ∈ wall j → i = j) (hs : segment ℝ z w ⊆ frontier (comb m)) :
    coord i z = coord i w := by
  let U := (⋃ j : {k : Index m // i ≠ k}, wall j.val)ᶜ
  have ho : IsOpen U := (isClosed_iUnion_of_finite
    fun j : {k : Index m // i ≠ k} ↦ closed_wall j.val).isOpen_compl
  have hU : z ∈ U := by
    intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    exact j.property (hu _ hj)
  let f (t : ℝ) := (1 - t) • z + t • w
  have hc : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 z) := by
    simpa [f] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, hft, ht₀, ht₁⟩ := (Filter.Eventually.and
    (ht.eventually (eventually_mem_set.mpr (ho.mem_nhds hU)))
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))).exists
  have hf := hs (show f t ∈ segment ℝ z w from
    ⟨1 - t, t, sub_nonneg.mpr ht₁.le, ht₀.le, by ring, rfl⟩)
  rw [frontier_eq hm] at hf
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hf
  have he : i = j := by
    by_contra hn
    exact hft (Set.mem_iUnion.mpr ⟨⟨j, hn⟩, hj⟩)
  subst j
  have hh := coord_constant hz hj
  apply mul_left_cancel₀ ht₀.ne'
  rcases i with i | (i | i) <;>
    simp only [coord, f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hh ⊢ <;> linarith

private lemma gap_interior {i j : Fin m} {z w : ℝ × ℝ} (hij : i < j)
    (hz : z ∈ horizontal i) (hw : w ∈ horizontal j) (he : z.2 = w.2)
    (hs : segment ℝ z w ⊆ frontier (comb m)) : False := by
  have hi : i.val + 1 ≠ m := by rw [Fin.lt_def] at hij; omega
  rw [horizontal, ite_eq_right hi] at hz
  obtain ⟨hy, _, hx⟩ := hz
  rw [horizontal] at hw
  split at hw
  · have hh : w.2 = 2 := hw.1
    linarith
  obtain ⟨hy', hx', _⟩ := hw
  have h₁ : z.1 < center j := by linarith [center_gap hij]
  have h₂ : center j < w.1 := by linarith
  have hlt : 0 < w.1 - z.1 := by linarith
  let t := (center j - z.1) / (w.1 - z.1)
  have ht : 0 ≤ t := div_nonneg (by linarith) hlt.le
  have ht' : t ≤ 1 := (div_le_one hlt).mpr (by linarith)
  have htx : t * (w.1 - z.1) = center j - z.1 := div_mul_cancel₀ _ hlt.ne'
  have hmem : (center j, (1 : ℝ)) ∈ segment ℝ z w := by
    refine ⟨1 - t, t, sub_nonneg.mpr ht', ht, by ring, ?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, hy, hy'] <;> linarith
  obtain ⟨hl, hr⟩ := center_bounds j
  have hint : (center j, (1 : ℝ)) ∈ interior (comb m) :=
    strict_interior (by dsimp; linarith) (by dsimp; linarith) (by norm_num)
      (.inr ⟨j, by simp⟩)
  exact Set.disjoint_left.mp disjoint_interior_frontier hint (hs hmem)

private lemma one_wall (hm : 0 < m) {i j : Index m} {z w : ℝ × ℝ}
    (hz : z ∈ wall i) (hu : ∀ k : Index m, z ∈ wall k → i = k)
    (hw : w ∈ wall j) (hv : ∀ k : Index m, w ∈ wall k → j = k)
    (hs : segment ℝ z w ⊆ frontier (comb m)) : i = j := by
  have hs' : segment ℝ w z ⊆ frontier (comb m) := by rw [segment_symm]; exact hs
  have h₁ := along hm hz hu hs
  have h₂ := along hm hw hv hs'
  have he (h : z = w) : i = j := hu j (h.symm ▸ hw)
  have hc {a b : Fin m} (h : center a = center b) : a = b :=
    same_center (x := center a) (by simp) (by simp [h])
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> simp only [coord] at h₁ h₂
  · have h : center i = center j := by
      rw [hz.2.2, hw.2.2] at h₁
      linarith
    rw [hc h]
  · exact he (Prod.ext (by linarith) (by linarith))
  · exact he (Prod.ext (by linarith) (by linarith))
  · exact he (Prod.ext (by linarith) (by linarith))
  · have h : center i = center j := by
      rw [hz.2.2, hw.2.2] at h₁
      linarith
    rw [hc h]
  · exact he (Prod.ext (by linarith) (by linarith))
  · exact he (Prod.ext (by linarith) (by linarith))
  · exact he (Prod.ext (by linarith) (by linarith))
  · rcases lt_trichotomy i j with h | h | h
    · exact (gap_interior h hz hw h₁ hs).elim
    · rw [h]
    · exact (gap_interior h hw hz h₂ hs').elim

/-- Even allowing any convex subsets of the boundary, every cover needs at least
`3m` pieces. In particular a shorter list of wall segments cannot suffice. -/
theorem minimum_walls (hm : 0 < m) (W : Finset (Set (ℝ × ℝ)))
    (hc : ∀ w ∈ W, Convex ℝ w) (hf : frontier (comb m) = ⋃₀ (W : Set (Set (ℝ × ℝ)))) :
    3 * m ≤ #W := by
  choose z hz hu using (exclusive (m := m))
  have hmem (i : Index m) : ∃ w ∈ W, z i ∈ w := by
    have h : z i ∈ frontier (comb m) := by
      rw [frontier_eq hm]
      exact Set.mem_iUnion.mpr ⟨i, hz i⟩
    rw [hf] at h
    exact Set.mem_sUnion.mp h
  choose g hg hw using hmem
  have hinj : Function.Injective g := by
    intro i j he
    apply one_wall hm (hz i) (hu i) (hz j) (hu j)
    apply Set.Subset.trans ((hc (g j) (hg j)).segment_subset (he ▸ hw i) (hw j))
    rw [hf]
    exact Set.subset_sUnion_of_mem (hg j)
  have h := Fintype.card_le_of_injective (fun i ↦ (⟨g i, hg i⟩ : W))
    (fun _ _ he ↦ hinj (congrArg Subtype.val he))
  simp only [Index, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
  omega

end Comb

end chapter40

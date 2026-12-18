/-
Copyright 2026 FormalBook contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AItoBit
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# The Voigt–Gutner example

The double octahedron on pp. 279–280 has two poles, a shared horizontal edge
and a triangle in each half. Sixteen copies share the same two poles. We verify
the vertex count, ordinary chromatic number and obstruction to list coloring
with four choices. This module does not formalize the planar drawing.
-/

namespace chapter39.DoubleOctahedron

/-- Each pair of pole colors selects one copy. -/
abbrev CopyIndex := Fin 4 × Fin 4

/-- The two poles are shared. Each copy contributes eight other vertices,
numbered left, right, upper triangle (left, right, center), lower triangle. -/
abbrev Vertex := Bool ⊕ (CopyIndex × Fin 8)

theorem vertex_count : Fintype.card Vertex = 130 := by
  simp [Vertex, CopyIndex]

/-- Edges within one copy, each listed once. -/
def internal : Fin 8 → List (Fin 8) :=
  ![[1, 2, 4, 5, 7], [3, 4, 6, 7], [3, 4], [4], [], [6, 7], [7], []]

/-- The upper pole is `false` and the lower pole is `true`. -/
def neighbors (b : Bool) : List (Fin 8) :=
  if b then [0, 1, 5, 6] else [0, 1, 2, 3]

/-- A single orientation of each edge of the graph. -/
def arc : Vertex → Vertex → Prop
  | .inl b, .inr (_, i) => i ∈ neighbors b
  | .inr (s, i), .inr (t, j) => s = t ∧ j ∈ internal i
  | _, _ => False

/-- The two poles and both central vertices have the third color. -/
def color : Vertex → Fin 3
  | .inl _ => 2
  | .inr (_, i) => ![0, 1, 1, 0, 2, 1, 0, 2] i

lemma arc_ne {u v : Vertex} (h : arc u v) : color u ≠ color v := by
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 0, 2, 1, 0, 2]
  have h₁ : ∀ b i, i ∈ neighbors b → (2 : Fin 3) ≠ c i := by decide
  have h₂ : ∀ i j, j ∈ internal i → c i ≠ c j := by decide
  rcases u with b | ⟨s, i⟩ <;> rcases v with d | ⟨t, j⟩
  · exact False.elim h
  · exact h₁ b j h
  · exact False.elim h
  · exact h₂ i j h.2

/-- The 130-vertex graph obtained by identifying corresponding poles. -/
def graph : SimpleGraph Vertex where
  Adj u v := arc u v ∨ arc v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ arc_ne (h.elim id id) rfl⟩

theorem three_colorable : ∃ c : Vertex → Fin 3, ∀ u v, graph.Adj u v → c u ≠ c v :=
  ⟨color, fun _ _ h ↦ h.elim arc_ne (fun h' ↦ (arc_ne h').symm)⟩

/-- A copy's horizontal edge together with the top pole forms a triangle. -/
theorem not_two_colorable (c : Vertex → Fin 2) :
    ¬ ∀ u v, graph.Adj u v → c u ≠ c v := by
  intro h
  let x : Vertex := .inl false
  let y : Vertex := .inr ((0, 0), 0)
  let z : Vertex := .inr ((0, 0), 1)
  have hxy := h x y (.inl (by change 0 ∈ neighbors false; decide))
  have hxz := h x z (.inl (by change 1 ∈ neighbors false; decide))
  have hyz := h y z (.inl ⟨rfl, by decide⟩)
  omega

/-- Interior lists for the copy indexed by pole colors `a` and `b`. -/
def inside (a b : ℕ) : Fin 8 → Finset ℕ :=
  ![{a, b, 1, 2}, {a, b, 1, 2}, {a, 1, 3, 4}, {a, 2, 3, 4}, {1, 2, 3, 4},
    {b, 2, 3, 4}, {b, 1, 3, 4}, {1, 2, 3, 4}]

/-- The list assignment from the figure. -/
def lists : Vertex → Finset ℕ
  | .inl false => {5, 6, 7, 8}
  | .inl true => {9, 10, 11, 12}
  | .inr ((i, j), k) => inside (5 + i.val) (9 + j.val) k

theorem lists_card (v : Vertex) : (lists v).card = 4 := by
  rcases v with (_ | _) | ⟨⟨i, j⟩, k⟩
  · decide
  · decide
  · have h : ∀ i j : Fin 4, ∀ k, (inside (5 + i.val) (9 + j.val) k).card = 4 := by decide
    exact h i j k

/-- When the endpoints of the horizontal edge have colors 1 and 2, the
corresponding triangle has just colors 3 and 4 available. -/
private lemma forced_triangle {a x y z : ℕ}
    (hx : x ∈ ({a, 1, 3, 4} : Finset ℕ)) (hy : y ∈ ({a, 2, 3, 4} : Finset ℕ))
    (hz : z ∈ ({1, 2, 3, 4} : Finset ℕ))
    (hax : a ≠ x) (hay : a ≠ y) (hx₁ : 1 ≠ x) (hy₂ : 2 ≠ y)
    (hz₁ : 1 ≠ z) (hz₂ : 2 ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  omega

/-- Either orientation of the colors of the horizontal edge blocks one of the
two triangles, provided the two poles have their designated colors. -/
theorem copy_obstruction (a b : ℕ) (f : Fin 8 → ℕ)
    (hf : ∀ i, f i ∈ inside a b i)
    (hu : ∀ i ∈ neighbors false, a ≠ f i)
    (hd : ∀ i ∈ neighbors true, b ≠ f i)
    (he : ∀ i, ∀ j ∈ internal i, f i ≠ f j) : False := by
  have ends (i) (hi : f i ∈ ({a, b, 1, 2} : Finset ℕ))
      (hiu : i ∈ neighbors false) (hid : i ∈ neighbors true) :
      f i = 1 ∨ f i = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact (hi.resolve_left (hu i hiu).symm).resolve_left (hd i hid).symm
  have hl := ends 0 (hf 0) (by decide) (by decide)
  have hr := ends 1 (hf 1) (by decide) (by decide)
  have hlr := he 0 1 (by decide)
  rcases hl with h | h
  · have h' : f 1 = 2 := by omega
    exact forced_triangle (hf 2) (hf 3) (hf 4)
      (hu 2 (by decide)) (hu 3 (by decide))
      (h ▸ he 0 2 (by decide)) (h' ▸ he 1 3 (by decide))
      (h ▸ he 0 4 (by decide)) (h' ▸ he 1 4 (by decide))
      (he 2 3 (by decide)) (he 2 4 (by decide)) (he 3 4 (by decide))
  · have h' : f 1 = 1 := by omega
    exact forced_triangle (hf 6) (hf 5) (hf 7)
      (hd 6 (by decide)) (hd 5 (by decide))
      (h' ▸ he 1 6 (by decide)) (h ▸ he 0 5 (by decide))
      (h' ▸ he 1 7 (by decide)) (h ▸ he 0 7 (by decide))
      (he 5 6 (by decide)).symm (he 6 7 (by decide)) (he 5 7 (by decide))

/-- The colors chosen at the two shared poles select a copy where no extension
is possible. Thus these lists of size four admit no proper coloring. -/
theorem no_list_coloring :
    ¬ ∃ c : Vertex → ℕ, (∀ v, c v ∈ lists v) ∧ ∀ u v, graph.Adj u v → c u ≠ c v := by
  rintro ⟨c, hc, hp⟩
  have h₁ := hc (.inl false)
  have h₂ := hc (.inl true)
  simp only [lists, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  let i : Fin 4 := ⟨c (.inl false) - 5, by omega⟩
  let j : Fin 4 := ⟨c (.inl true) - 9, by omega⟩
  have hu : 5 + i.val = c (.inl false) := by dsimp [i]; omega
  have hd : 9 + j.val = c (.inl true) := by dsimp [j]; omega
  let v : Fin 8 → Vertex := fun k ↦ .inr ((i, j), k)
  refine copy_obstruction (5 + i.val) (9 + j.val) (c ∘ v) (fun k ↦ hc (v k)) ?_ ?_ ?_
  · intro k hk
    rw [hu]
    exact hp (.inl false) (v k) (.inl hk)
  · intro k hk
    rw [hd]
    exact hp (.inl true) (v k) (.inl hk)
  · intro k l hl
    exact hp (v k) (v l) (.inl ⟨rfl, hl⟩)

/-- For the converse bound, color both poles first, then the horizontal edge.
Each triangle can be filled independently, avoiding at most four colors. -/
theorem five_choices {C : Type*} (L : Vertex → Finset C) (hL : ∀ v, 5 ≤ (L v).card) :
    ∃ c : Vertex → C, (∀ v, c v ∈ L v) ∧ ∀ u v, graph.Adj u v → c u ≠ c v := by
  classical
  have pick (v : Vertex) (a b c d : C) :
      ∃ x ∈ L v, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ d ≠ x := by
    have h : ({a, b, c, d} : Finset C).card ≤ 4 := by
      have ha := Finset.card_insert_le a ({b, c, d} : Finset C)
      have hb := Finset.card_insert_le b ({c, d} : Finset C)
      have hc := Finset.card_insert_le c ({d} : Finset C)
      rw [Finset.card_singleton] at hc
      omega
    obtain ⟨x, hx, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt h (lt_of_lt_of_le (by decide) (hL v)))
    exact ⟨x, hx, by simpa [eq_comm] using hn⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hL (.inl false)))
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hL (.inl true)))
  have copy (s : CopyIndex) : ∃ f : Fin 8 → C, (∀ i, f i ∈ L (.inr (s, i))) ∧
      (∀ i ∈ neighbors false, a ≠ f i) ∧ (∀ i ∈ neighbors true, b ≠ f i) ∧
      ∀ i, ∀ j ∈ internal i, f i ≠ f j := by
    obtain ⟨x, hx, hax, hbx, -, -⟩ := pick (.inr (s, 0)) a b b b
    obtain ⟨y, hy, hay, hby, hxy, -⟩ := pick (.inr (s, 1)) a b x x
    obtain ⟨p, hp, hap, hxp, -, -⟩ := pick (.inr (s, 2)) a x x x
    obtain ⟨q, hq, haq, hyq, hpq, -⟩ := pick (.inr (s, 3)) a y p p
    obtain ⟨r, hr, hxr, hyr, hpr, hqr⟩ := pick (.inr (s, 4)) x y p q
    obtain ⟨u, hu, hbu, hxu, -, -⟩ := pick (.inr (s, 5)) b x x x
    obtain ⟨v, hv, hbv, hyv, huv, -⟩ := pick (.inr (s, 6)) b y u u
    obtain ⟨w, hw, hxw, hyw, huw, hvw⟩ := pick (.inr (s, 7)) x y u v
    refine ⟨![x,y,p,q,r,u,v,w], ?_, ?_, ?_, ?_⟩
    · simp [Fin.forall_fin_succ, hx, hy, hp, hq, hr, hu, hv, hw]
    · simp [neighbors, hax, hay, hap, haq]
    · simp [neighbors, hbx, hby, hbu, hbv]
    · simp [Fin.forall_fin_succ, internal, hxy, hxp, hxr, hxu, hxw, hyq, hyr, hyv, hyw,
        hpq, hpr, hqr, huv, huw, hvw]
  choose f hf ht hd hi using copy
  let c : Vertex → C
    | .inl false => a
    | .inl true => b
    | .inr (s, i) => f s i
  have proper (u v : Vertex) (h : arc u v) : c u ≠ c v := by
    rcases v with d | ⟨t, j⟩
    · cases u <;> exact False.elim h
    rcases u with (_ | _) | ⟨s, i⟩
    · exact ht t j h
    · exact hd t j h
    · obtain ⟨rfl, hj⟩ := h
      exact hi s i j hj
  refine ⟨c, ?_, fun u v h ↦ h.elim (proper u v) (fun h' ↦ (proper v u h').symm)⟩
  rintro ((_ | _) | ⟨s, i⟩)
  · exact ha
  · exact hb
  · exact hf s i

end chapter39.DoubleOctahedron

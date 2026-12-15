-- run-1158-1215 (pnp/2026-12-15-1159, Celestia): closure dominance for rectangle weights. Created with AI assistance.
-- Need (quoted row): pnp row 3dcbb253357e asks `∀ X, g X ≤ 3000` over every row set `X` with
-- `g X := ∑ j ∈ c X, ∑ i ∈ X, w i j` and `c X := univ.filter fun j => ∀ i ∈ X, ok i j`, while its
-- siblings 293bdf6b8921 / e68c66da621d / 908ae072d23d bound only closed sets
-- `(∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v)`. This file proves the two forms agree for any nonnegative weight:
-- the bound over all sets holds iff it holds over closed sets. It proves no row by itself.
import Mathlib

namespace AG25Closure
open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable (ok : α → β → Prop) [∀ i j, Decidable (ok i j)]

/-- Columns on which every row of `X` is `ok` (the row's `c X` / `cols X`). -/
def cols (X : Finset α) : Finset β := univ.filter fun j => ∀ i ∈ X, ok i j

/-- All rows `ok` on every column of `cols X`. -/
def closure (X : Finset α) : Finset α := univ.filter fun i => ∀ j ∈ cols ok X, ok i j

/-- The rectangle weight of the row: `∑ j ∈ c X, ∑ i ∈ X, w i j`. -/
def g (w : α → β → ℕ) (X : Finset α) : ℕ := ∑ j ∈ cols ok X, ∑ i ∈ X, w i j

theorem subset_closure (X : Finset α) : X ⊆ closure ok X := by
  intro i hi
  simp only [closure, cols, mem_filter, mem_univ, true_and]
  intro j hj
  exact hj i hi

theorem cols_antitone {X Y : Finset α} (h : X ⊆ Y) : cols ok Y ⊆ cols ok X := by
  intro j hj
  simp only [cols, mem_filter, mem_univ, true_and] at hj ⊢
  exact fun i hi => hj i (h hi)

theorem cols_closure (X : Finset α) : cols ok (closure ok X) = cols ok X := by
  apply Subset.antisymm (cols_antitone ok (subset_closure ok X))
  intro j hj
  simp only [cols, closure, mem_filter, mem_univ, true_and] at hj ⊢
  intro i hi
  exact hi j hj

theorem closure_closure (X : Finset α) : closure ok (closure ok X) = closure ok X := by
  show univ.filter (fun i => ∀ j ∈ cols ok (closure ok X), ok i j) = closure ok X
  rw [cols_closure]
  rfl

/-- The row's "closed" condition is exactly `closure v = v`. -/
theorem closed_iff (v : Finset α) :
    (∀ i, (∀ j ∈ cols ok v, ok i j) → i ∈ v) ↔ closure ok v = v := by
  constructor
  · intro h
    apply Subset.antisymm _ (subset_closure ok v)
    intro i hi
    simp only [closure, mem_filter, mem_univ, true_and] at hi
    exact h i hi
  · intro h i hi
    rw [← h]
    simp only [closure, mem_filter, mem_univ, true_and]
    exact hi

theorem g_le_closure (w : α → β → ℕ) (X : Finset α) : g ok w X ≤ g ok w (closure ok X) := by
  unfold g
  rw [cols_closure]
  apply sum_le_sum
  intro j _
  exact sum_le_sum_of_subset (subset_closure ok X)

/-- Closure dominance: a bound on the rectangle weight over every row set holds iff it holds over closed sets. -/
theorem forall_iff_closed (w : α → β → ℕ) (B : ℕ) :
    (∀ X : Finset α, g ok w X ≤ B) ↔
      (∀ v : Finset α, (∀ i, (∀ j ∈ cols ok v, ok i j) → i ∈ v) → g ok w v ≤ B) := by
  constructor
  · exact fun h v _ => h v
  · intro h X
    have hc : (∀ i, (∀ j ∈ cols ok (closure ok X), ok i j) → i ∈ closure ok X) :=
      (closed_iff ok _).2 (closure_closure ok X)
    exact le_trans (g_le_closure ok w X) (h _ hc)

end AG25Closure

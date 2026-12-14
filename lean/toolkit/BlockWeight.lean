import Mathlib

/-! BlockWeight: a nonnegative weight on a zero block is at most its weight on the maximal block
over the same row set, so the AG25 weighting rows' `∀ r` over ALL zero blocks needs checking only
over closed row sets (one maximal block each). Shape of pnp hunt row 6d9b700ec7fb (AG25 cover
family, piece 2 of 2, depth 1), whose conclusion is
`∀ r, (∀ i ∈ r.1, ∀ j ∈ r.2, z i j) → ∀ c ∈ Cs, 10 * (∑ i ∈ r.1, ∑ j ∈ r.2, w i j) + (∑ i, w i c) + 1 ≤ ∑ i, ∑ j, w i j`.
Council hunt/2026-12-14-1419, run-1417-1214, Celestia executor, no worker ask.
Created with AI assistance.

Need (quoted from the row's prior dead end, outside text, HENRY9300807): "760 maximal R each need
a bound over 360905 maximal zero blocks". That line already counts maximal blocks only; this file
is the step that makes that legitimate. It does NOT give the weights and does NOT prove the row.

English: for a row set `A`, `cols A` is every column zero on all of `A`, and `cl A` is every row
zero on all of `cols A`. A zero block `r` sits inside the block `(cl r.1, cols r.1)`, which is a
zero block and maximal in the row's own sense (its two maximality clauses). Weights are natural
numbers, so the sum over `r` is at most the sum over that maximal block. Hence a row-shaped bound
checked on maximal blocks `(cl A, cols A)` holds for every zero block.

DMP frame. COUNT: one weight per cell, one block per closed row set. WHY-LINKS: `r ⊆ (cl r.1,
cols r.1)` (closure), `w ≥ 0` (monotone sum), the bound is monotone in the block sum. TICKS:
`subset_cl`, `cols_cl`, `cl_idem`, `closed_zero`, `closed_maxRow`, `closed_maxCol`, `blockSum_le_closed`,
`bound_of_closed`. BREAK: with integer (signed) weights the monotone step fails; a bound that is
not monotone in the block sum (e.g. a lower bound) does not transfer. -/

namespace BlockWeight

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Columns zero on every row of `A`. -/
def cols (z : α → β → Prop) [∀ i j, Decidable (z i j)] (A : Finset α) : Finset β :=
  univ.filter (fun j => ∀ i ∈ A, z i j)

/-- Closure: every row zero on all columns of `cols A`. -/
def cl (z : α → β → Prop) [∀ i j, Decidable (z i j)] (A : Finset α) : Finset α :=
  univ.filter (fun i => ∀ j ∈ cols z A, z i j)

variable (z : α → β → Prop) [∀ i j, Decidable (z i j)]

theorem subset_cl (A : Finset α) : A ⊆ cl z A := by
  intro i hi
  simp only [cl, cols, mem_filter, mem_univ, true_and]
  exact fun j hj => hj i hi

theorem cols_cl (A : Finset α) : cols z (cl z A) = cols z A := by
  ext j
  simp only [cols, cl, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h i hi => h i (fun j' hj' => hj' i hi)
  · exact fun h i hi => hi j h

theorem cl_idem (A : Finset α) : cl z (cl z A) = cl z A := by
  rw [cl, cols_cl]
  rfl

/-- The block `(cl A, cols A)` is a zero block. -/
theorem closed_zero (A : Finset α) : ∀ i ∈ cl z A, ∀ j ∈ cols z A, z i j := by
  intro i hi j hj
  simp only [cl, mem_filter, mem_univ, true_and] at hi
  exact hi j hj

/-- Row maximality, the row's clause `∀ i, (∀ j ∈ R.2, z i j) → i ∈ R.1`. -/
theorem closed_maxRow (A : Finset α) : ∀ i, (∀ j ∈ cols z A, z i j) → i ∈ cl z A := by
  intro i h
  simpa [cl] using h

/-- Column maximality, the row's clause `∀ j, (∀ i ∈ R.1, z i j) → j ∈ R.2`. -/
theorem closed_maxCol (A : Finset α) : ∀ j, (∀ i ∈ cl z A, z i j) → j ∈ cols z A := by
  intro j h
  simp only [cols, mem_filter, mem_univ, true_and]
  exact fun i hi => h i (subset_cl z A hi)

/-- A zero block's columns lie in `cols` of its rows. -/
theorem cols_of_zero (r : Finset α × Finset β) (hr : ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) :
    r.2 ⊆ cols z r.1 := by
  intro j hj
  simp only [cols, mem_filter, mem_univ, true_and]
  exact fun i hi => hr i hi j hj

/-- Monotone step: a nonnegative weight on a zero block is at most its weight on the maximal
block `(cl r.1, cols r.1)`. -/
theorem blockSum_le_closed (w : α → β → ℕ) (r : Finset α × Finset β)
    (hr : ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) :
    (∑ i ∈ r.1, ∑ j ∈ r.2, w i j) ≤ ∑ i ∈ cl z r.1, ∑ j ∈ cols z r.1, w i j := by
  calc (∑ i ∈ r.1, ∑ j ∈ r.2, w i j)
      ≤ ∑ i ∈ r.1, ∑ j ∈ cols z r.1, w i j :=
        sum_le_sum fun i _ => sum_le_sum_of_subset (cols_of_zero z r hr)
    _ ≤ ∑ i ∈ cl z r.1, ∑ j ∈ cols z r.1, w i j :=
        sum_le_sum_of_subset (subset_cl z r.1)

/-- Row-shaped transfer: the bound of row 6d9b700ec7fb (any column set `Cs`, any factor `k`)
checked on the maximal blocks `(cl A, cols A)` of closed row sets `A` holds for every zero block. -/
theorem bound_of_closed (w : α → β → ℕ) (Cs : Finset β) (k : ℕ)
    (h : ∀ A : Finset α, cl z A = A → ∀ c ∈ Cs,
      k * (∑ i ∈ A, ∑ j ∈ cols z A, w i j) + (∑ i, w i c) + 1 ≤ ∑ i, ∑ j, w i j) :
    ∀ r : Finset α × Finset β, (∀ i ∈ r.1, ∀ j ∈ r.2, z i j) → ∀ c ∈ Cs,
      k * (∑ i ∈ r.1, ∑ j ∈ r.2, w i j) + (∑ i, w i c) + 1 ≤ ∑ i, ∑ j, w i j := by
  intro r hr c hc
  have key := h (cl z r.1) (cl_idem z r.1) c hc
  rw [cols_cl] at key
  have := blockSum_le_closed z w r hr
  have := Nat.mul_le_mul_left k this
  omega

end BlockWeight

#print axioms BlockWeight.bound_of_closed
#print axioms BlockWeight.closed_maxRow
#print axioms BlockWeight.closed_maxCol

import Mathlib

/-! RowSetCover: the closure step and the weighting bound in the exact shape of pnp hunt row
453216b3facb (AG25 block piece 2 of 2, depth 1), whose functions are
`f S = E.filter (fun x => x.1 ∈ S ∧ ∀ i ∈ S, b (i,x.2) = false)` and the conclusion
`∀ P : List (Finset _), P.length ≤ 10 → ∃ x ∈ E, x ∉ f S ∧ ∀ A ∈ P, x ∉ f A`.
Council hunt/2026-12-14-0649, run-0647-1214, Celestia executor, no worker ask.
Created with AI assistance.

Need (quoted from the row's prior dead end, outside text, mizuchin): "A cut would need a closure
lemma (f A ⊆ f (cl A)) plus a cheap pruning search". This file is the closure lemma and the
row-shaped weighting bound that uses it; it is NOT the pruning search and does NOT prove the row.

English: the columns compatible with a row set `S` are `cols S`; its closure `cl S` is every row
compatible with all of those columns. Then `S ⊆ cl S`, `cols (cl S) = cols S`, `cl` is idempotent,
and `f S ⊆ f (cl S)`. So in a weighting certificate for the row, only closed row sets (`cl A = A`)
have to be checked: a nonnegative weight on the cells outside `f S₀` that puts at most 1 on every
closed `f A`, with total above `k`, rules out every list of `k` row sets covering those cells.

DMP frame. COUNT: one weight per cell, one unit per row set in the list. WHY-LINKS: `f A` sits
inside `f (cl A)` (closure), and each closed `f` carries weight at most 1 (certificate); peel the
list one row set at a time. TICKS: `subset_cl`, `cols_cl`, `cl_idem`, `f_subset_f_cl`,
`weight_le_length`, `no_cover_of_closed_weight`. BREAK: without closure the check runs over all
2^25 row sets; with it, over the closed ones only (360907 on this table, box script [P]); with a
negative weight the peeling step fails. -/

namespace RowSetCover

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Columns compatible with every row of `S` (the row's `C`). -/
def cols (b : α × β → Bool) (S : Finset α) : Finset β :=
  univ.filter (fun j => ∀ i ∈ S, b (i, j) = false)

/-- Closure: every row compatible with all columns of `cols S`. -/
def cl (b : α × β → Bool) (S : Finset α) : Finset α :=
  univ.filter (fun i => ∀ j ∈ cols b S, b (i, j) = false)

/-- The row's `f`, verbatim. -/
def fr (b : α × β → Bool) (E : Finset (α × β)) (S : Finset α) : Finset (α × β) :=
  E.filter (fun x => x.1 ∈ S ∧ ∀ i ∈ S, b (i, x.2) = false)

theorem subset_cl (b : α × β → Bool) (S : Finset α) : S ⊆ cl b S := by
  intro i hi
  simp only [cl, cols, mem_filter, mem_univ, true_and]
  intro j hj
  exact hj i hi

theorem cols_cl (b : α × β → Bool) (S : Finset α) : cols b (cl b S) = cols b S := by
  ext j
  constructor
  · intro h
    simp only [cols, mem_filter, mem_univ, true_and] at h ⊢
    exact fun i hi => h i (subset_cl b S hi)
  · intro h
    simp only [cols, mem_filter, mem_univ, true_and]
    intro i hi
    simp only [cl, mem_filter, mem_univ, true_and] at hi
    exact hi j h

theorem cl_idem (b : α × β → Bool) (S : Finset α) : cl b (cl b S) = cl b S := by
  rw [cl, cols_cl]
  rfl

/-- The closure lemma named by the row's dead end: `f A ⊆ f (cl A)`. -/
theorem f_subset_f_cl (b : α × β → Bool) (E : Finset (α × β)) (A : Finset α) :
    fr b E A ⊆ fr b E (cl b A) := by
  intro x hx
  simp only [fr, mem_filter] at hx ⊢
  obtain ⟨hxE, hx1, hx2⟩ := hx
  have hc : x.2 ∈ cols b A := by simpa [cols] using hx2
  refine ⟨hxE, subset_cl b A hx1, ?_⟩
  intro i hi
  simp only [cl, mem_filter, mem_univ, true_and] at hi
  exact hi x.2 hc

/-- Peeling bound: if every closed `f A` carries weight at most 1 outside `f S₀`, any list of row
sets covering a set `req` of cells outside `f S₀` has length at least the weight of `req`. -/
theorem weight_le_length (b : α × β → Bool) (E : Finset (α × β)) (S₀ : Finset α)
    (w : α × β → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hrect : ∀ A : Finset α, cl b A = A →
      ∑ x ∈ (fr b E A).filter (fun x => x ∉ fr b E S₀), w x ≤ 1) :
    ∀ (P : List (Finset α)) (req : Finset (α × β)),
      req ⊆ E.filter (fun x => x ∉ fr b E S₀) →
      (∀ x ∈ req, ∃ A ∈ P, x ∈ fr b E A) → ∑ x ∈ req, w x ≤ P.length := by
  intro P
  induction P with
  | nil =>
    intro req _ hcov
    have : ∑ x ∈ req, w x = 0 :=
      Finset.sum_eq_zero (fun x hx => by obtain ⟨A, hA, _⟩ := hcov x hx; simp at hA)
    simp [this]
  | cons A P ih =>
    intro req hreq hcov
    rw [← sum_filter_add_sum_filter_not req (fun x => x ∈ fr b E A)]
    have h1 : ∑ x ∈ req.filter (fun x => x ∈ fr b E A), w x ≤ 1 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hw x))
        (hrect (cl b A) (cl_idem b A))
      intro x hx
      simp only [mem_filter] at hx ⊢
      have hx' := hreq hx.1
      simp only [mem_filter] at hx'
      exact ⟨f_subset_f_cl b E A hx.2, hx'.2⟩
    have h2 : ∑ x ∈ req.filter (fun x => x ∉ fr b E A), w x ≤ P.length := by
      apply ih
      · exact (filter_subset _ _).trans hreq
      · intro x hx
        simp only [mem_filter] at hx
        obtain ⟨B, hB, hxB⟩ := hcov x hx.1
        simp only [List.mem_cons] at hB
        rcases hB with rfl | hB
        · exact absurd hxB hx.2
        · exact ⟨B, hB, hxB⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Row-shaped form: a weight certificate checked on closed row sets only, with total above `k`,
gives the row's conclusion for that `S₀`. -/
theorem no_cover_of_closed_weight (b : α × β → Bool) (E : Finset (α × β)) (S₀ : Finset α)
    (w : α × β → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hrect : ∀ A : Finset α, cl b A = A →
      ∑ x ∈ (fr b E A).filter (fun x => x ∉ fr b E S₀), w x ≤ 1)
    (k : ℕ) (hk : (k : ℚ) < ∑ x ∈ E.filter (fun x => x ∉ fr b E S₀), w x) :
    ∀ P : List (Finset α), P.length ≤ k →
      ∃ x ∈ E, x ∉ fr b E S₀ ∧ ∀ A ∈ P, x ∉ fr b E A := by
  intro P hP
  by_contra hne
  push Not at hne
  have hcov : ∀ x ∈ E.filter (fun x => x ∉ fr b E S₀), ∃ A ∈ P, x ∈ fr b E A := by
    intro x hx
    simp only [mem_filter] at hx
    exact hne x hx.1 hx.2
  have := weight_le_length b E S₀ w hw hrect P _ (subset_refl _) hcov
  have hP' : (P.length : ℚ) ≤ k := by exact_mod_cast hP
  linarith

end RowSetCover

#print axioms RowSetCover.f_subset_f_cl
#print axioms RowSetCover.no_cover_of_closed_weight

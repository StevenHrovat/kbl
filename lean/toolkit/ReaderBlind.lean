import Mathlib

/-! ReaderBlind: a reader whose fit has rank `r c = 0` and pivot `p c = 0` at a colour `c` cannot tell
that colour's letters from the blank letters, so on the pnp matrix-reader rows with such a reader the
colour-`c` exclusion rests on the OTHER reader alone. Read from pnp row 5a60306c8ed8 (72p, layout 57,
`fit B ![0,1,1] ![0,1,0]`); row 81432ddf93af (90p, layout 104) has the same blind colour 0 in its second
reader (`fit B ![0,1,1] ![0,0,0]`). Council pnp/2026-12-14-0619, run-0618-1214, Celestia executor, no
worker ask. Created with AI assistance.

English: if a reader's colour-`c` update has no rank-one terms and its pivot is 0, its two colour-`c`
matrices equal its two blank matrices; so swapping a colour-`c` letter for the blank letter of the same
truth bit leaves that reader's run unchanged. On row 5a60306c8ed8, take any word whose false letters are
all colour 0, with no blank, length at most 3, and replace one `(some 0,false)` by the blank `(none,false)`:
the second reader's colour-0 output is the same nonzero number, so the first reader's colour-0 output on
the new word must be exactly 0.

DMP frame. COUNT: one colour, two truth bits, one swap. WHY-LINKS: `fit` with `r c = 0` empties both
sums (`k.val < 0` never holds), `p c = 0` empties the pivot sums, and `A (none,true) = A (none,false) + u v`
is the blank update itself (`fit_blind`); a fold sees a letter only through its matrix (`run_swap`); the row's
iff at the colour-0-passing word forces the second reader nonzero, the iff at the swapped word forces the
product zero (`row5a60_colour0_on_A`). TICKS: `fit_blind`, `run_swap`, `run_blind_swap`, `filter_none_nil`,
`row5a60_colour0_on_A`. BREAK: with `r c = 1` the colour is not blind (`blind_needs_rank_zero`: an explicit
fit with `r = ![1,1,1]` whose colour-0 false matrix differs from the blank one). This is a cut-shaped
reduction, not a proof of either row: the first reader's colour-0 system is still open. -/

namespace ReaderBlind

abbrev I := Fin 3
abbrev V := I → ℤ
abbrev M := I → I → ℤ
abbrev L := Option (Fin 3) × Bool

/-- The rows' `fit` (copied from the `let fit` of rows 5a60306c8ed8 and 81432ddf93af). -/
def fit (A : L → M) (r p : Fin 3 → ℕ) : Prop :=
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
      A (some c,true) i j = A (some c,false) i j +
        (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

/-- The rows' `run` (copied from their `let run`). -/
def run (A : L → M) (x : V) (w : List L) : V := w.foldl (fun t e i => ∑ j, A e i j * t j) x

/-- A reader with `r c = 0` and `p c = 0` is blind to colour `c`: both colour-`c` matrices are the blank ones. -/
theorem fit_blind {A : L → M} {r p : Fin 3 → ℕ} (hA : fit A r p) (c : Fin 3) (hr : r c = 0) (hp : p c = 0) :
    ∀ b, A (some c, b) = A (none, b) := by
  obtain ⟨u, v, hN, hc⟩ := hA
  obtain ⟨a, b, h, hab⟩ := hc c
  have hf : A (some c, false) = A (none, false) := by
    funext i j
    have := (hab i j).1
    simpa [hr] using this
  intro bb
  cases bb with
  | false => exact hf
  | true =>
    funext i j
    have h2 := (hab i j).2
    simp only [hr, hp, Nat.not_lt_zero, and_false, ite_false, Finset.sum_const_zero, add_zero] at h2
    rw [h2, hN i j, hf]

/-- A fold sees a letter only through its matrix. -/
theorem run_swap (A : L → M) (x : V) (l₁ l₂ : List L) (e e' : L) (he : A e = A e') :
    run A x (l₁ ++ e :: l₂) = run A x (l₁ ++ e' :: l₂) := by
  simp [run, List.foldl_append, List.foldl_cons, he]

/-- So a blind reader's run does not change when a colour-`c` letter becomes the blank of the same bit. -/
theorem run_blind_swap {A : L → M} {r p : Fin 3 → ℕ} (hA : fit A r p) (c : Fin 3) (hr : r c = 0)
    (hp : p c = 0) (x : V) (l₁ l₂ : List L) (b : Bool) :
    run A x (l₁ ++ (some c, b) :: l₂) = run A x (l₁ ++ (none, b) :: l₂) :=
  run_swap A x l₁ l₂ _ _ (fit_blind hA c hr hp b)

theorem filter_none_nil (l : List L) (hl : ∀ e ∈ l, e.1 ≠ none) :
    l.filter (fun e => e.1.isNone) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  simpa [Option.isNone_iff_eq_none] using hl e he

/-- Row 5a60306c8ed8 (statement's hypotheses as written, with `run`/`fit` above): reader `B` is blind to
colour 0, so on every colour-0-passing blank-free word of length ≤ 3, swapping one `(some 0,false)` for
the blank `(none,false)` forces reader `A`'s colour-0 output to 0. -/
theorem row5a60_colour0_on_A (A B : L → M)
    (hB : fit B ![0,1,1] ![0,1,0])
    (hrow : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
      (run A (fun _ => 1) w c * run B (fun _ => 1) w c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    (l₁ l₂ : List L)
    (h₁ : ∀ e ∈ l₁, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (h₂ : ∀ e ∈ l₂, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (hlen : l₁.length + l₂.length ≤ 2) :
    run A (fun _ => 1) (l₁ ++ (none, false) :: l₂) 0 = 0 ∧
    run B (fun _ => 1) (l₁ ++ (none, false) :: l₂) 0 ≠ 0 := by
  have hswap := run_blind_swap hB 0 (by decide) (by decide) (fun _ => 1) l₁ l₂ false
  have f1 := filter_none_nil l₁ (fun e he => (h₁ e he).1)
  have f2 := filter_none_nil l₂ (fun e he => (h₂ e he).1)
  -- the colour-0-passing word
  have hw := (hrow (l₁ ++ (some 0, false) :: l₂) (by simp [List.filter_append, f1, f2])
    (by simp; omega) 0).2 (by
      intro e he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with he | he | he
      · exact (h₁ e he).2
      · right; rw [he]
      · exact (h₂ e he).2)
  have hB0 : run B (fun _ => 1) (l₁ ++ (some 0, false) :: l₂) 0 ≠ 0 := fun h0 => hw (by rw [h0, mul_zero])
  rw [hswap] at hB0
  -- the swapped word fails colour 0
  have hfail : ¬ (∀ e ∈ l₁ ++ (none, false) :: l₂, e.2 = true ∨ e.1 = some 0) := by
    intro hall
    have := hall (none, false) (by simp)
    simp at this
  have hprod : run A (fun _ => 1) (l₁ ++ (none, false) :: l₂) 0 *
      run B (fun _ => 1) (l₁ ++ (none, false) :: l₂) 0 = 0 := by
    by_contra hne
    exact hfail ((hrow _ (by simp [List.filter_append, f1, f2]) (by simp; omega) 0).1 hne)
  exact ⟨(mul_eq_zero.1 hprod).resolve_right hB0, hB0⟩

/-- BREAK: with `r c = 1` the colour is not blind. -/
theorem blind_needs_rank_zero : ∃ A : L → M, fit A ![1,1,1] ![0,0,0] ∧ A (some 0, false) ≠ A (none, false) := by
  let E : M := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨fun e => if e.1 = none then 0 else E, ⟨0, 0, ?_, ?_⟩, ?_⟩
  · intro i j; simp
  · intro c
    refine ⟨fun _ i => if i = 0 then 1 else 0, fun _ j => if j = 0 then 1 else 0, 0, ?_⟩
    intro i j
    have hc : (![1,1,1] : Fin 3 → ℕ) c = 1 := by fin_cases c <;> rfl
    have hp : (![0,0,0] : Fin 3 → ℕ) c = 0 := by fin_cases c <;> rfl
    simp only [hc, hp, Fin.sum_univ_two, E]
    constructor
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
    · simp
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [E] at this

end ReaderBlind

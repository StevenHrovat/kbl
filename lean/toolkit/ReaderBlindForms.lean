import Mathlib

/-! ReaderBlindForms: ReaderBlind (README 2bx) carried to the matrix-reader rows that score with two
products per colour through fixed forms `P`, `Q`. Read from pnp rows 02ab99c786d0 (60p, layout 54,
`fit B ![0,1,1] ![0,1,1]`, exact through three, defective length-four words rejected) and 433d75130bbc
(90p, layout 5, `fit B ![0,1,1] ![0,1,0]`, exact through four). In both, the second reader has
`r 0 = 0` and `p 0 = 0`: blind at colour 0. Council pnp/2026-12-14-0711, run-0710-1214, Celestia
executor, no worker ask. Created with AI assistance.

English: if the second reader is blind at colour `c`, then swapping one `(some c,false)` for the blank
`(none,false)` in a colour-`c`-passing blank-free word leaves the second reader's run unchanged, so the
colour-`c` score of the swapped word is the SAME bilinear pairing with the SAME second vector, applied to
the first reader's new run; the row's iff makes it 0 while the original pairing is nonzero. Hence the first
reader alone must separate the two words: its runs differ, and the pairing functional fixed by the second
reader's run kills the swapped run but not the original one.

DMP frame. COUNT: one colour, one swap, one fixed functional. WHY-LINKS: `fit_blind` (r c = 0 empties the
rank sums, p c = 0 the pivot sums); a fold sees a letter only through its matrix (`run_swap`); the score is
`∑ k, out P c α k * out Q c β k`, so with `β` fixed it is a linear functional of `α` (`score_swap_B`). TICKS:
`fit_blind`, `run_swap`, `forms_blind_swap`, `row02ab_colour0`, `row433d_colour0`. BREAK: the conclusion
needs the blind reader to be the SECOND factor's only input; `forms_break` shows the swapped and original
words really are told apart by the row (one passes colour 0, the other does not), so no identity of runs
for BOTH readers can hold under the row's iff. A cut-shaped reduction, not a proof of either row; the
rows' truth is not settled here. -/

namespace ReaderBlindForms

abbrev I := Fin 3
abbrev V := I → ℤ
abbrev M := I → I → ℤ
abbrev L := Option (Fin 3) × Bool

/-- The rows' `fit` (copied from the `let fit` of rows 02ab99c786d0 and 433d75130bbc). -/
def fit (A : L → M) (r p : Fin 3 → ℕ) : Prop :=
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
      A (some c,true) i j = A (some c,false) i j +
        (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

/-- The rows' `run` (copied from their `let run`). -/
def run (A : L → M) (x : V) (w : List L) : V := w.foldl (fun t e i => ∑ j, A e i j * t j) x

/-- The rows' `out` (copied from their `let out`). -/
def out (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) : ℤ := ∑ i, P c k i * u i

/-- The rows' colour-`c` score: two products through the forms `P`, `Q`. -/
def score (A B : L → M) (x y : V) (P Q : I → Fin 2 → V) (w : List L) (c : I) : ℤ :=
  ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k

/-- The same pairing with the first run and the second run given separately. -/
def pair (P Q : I → Fin 2 → V) (c : I) (α β : V) : ℤ := ∑ k : Fin 2, out P c α k * out Q c β k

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

theorem run_swap (A : L → M) (x : V) (l₁ l₂ : List L) (e e' : L) (he : A e = A e') :
    run A x (l₁ ++ e :: l₂) = run A x (l₁ ++ e' :: l₂) := by
  simp [run, List.foldl_append, List.foldl_cons, he]

theorem filter_none_nil (l : List L) (hl : ∀ e ∈ l, e.1 ≠ none) :
    l.filter (fun e => e.1.isNone) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  simpa [Option.isNone_iff_eq_none] using hl e he

/-- General form: second reader blind at `c`, the row's iff through length `N`. On a colour-`c`-passing
blank-free word with one `(some c,false)` swapped for `(none,false)`, the second run is unchanged, the
fixed pairing kills the first reader's swapped run, does not kill its original run, and so the two
first-reader runs differ. -/
theorem forms_blind_swap (A B : L → M) (x y : V) (P Q : I → Fin 2 → V) {rB pB : Fin 3 → ℕ}
    (hB : fit B rB pB) (c : Fin 3) (hr : rB c = 0) (hp : pB c = 0) (N : ℕ)
    (hrow : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ N →
      (score A B x y P Q w c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    (l₁ l₂ : List L)
    (h₁ : ∀ e ∈ l₁, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some c))
    (h₂ : ∀ e ∈ l₂, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some c))
    (hlen : l₁.length + l₂.length + 1 ≤ N) :
    run B y (l₁ ++ (none, false) :: l₂) = run B y (l₁ ++ (some c, false) :: l₂) ∧
    pair P Q c (run A x (l₁ ++ (none, false) :: l₂)) (run B y (l₁ ++ (some c, false) :: l₂)) = 0 ∧
    pair P Q c (run A x (l₁ ++ (some c, false) :: l₂)) (run B y (l₁ ++ (some c, false) :: l₂)) ≠ 0 ∧
    run A x (l₁ ++ (none, false) :: l₂) ≠ run A x (l₁ ++ (some c, false) :: l₂) := by
  have hswap : run B y (l₁ ++ (none, false) :: l₂) = run B y (l₁ ++ (some c, false) :: l₂) :=
    run_swap B y l₁ l₂ _ _ (fit_blind hB c hr hp false).symm
  have f1 := filter_none_nil l₁ (fun e he => (h₁ e he).1)
  have f2 := filter_none_nil l₂ (fun e he => (h₂ e he).1)
  have hpass : score A B x y P Q (l₁ ++ (some c, false) :: l₂) c ≠ 0 :=
    (hrow _ (by simp [List.filter_append, f1, f2]) (by simp; omega)).2 (by
      intro e he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with he | he | he
      · exact (h₁ e he).2
      · right; rw [he]
      · exact (h₂ e he).2)
  have hfail : score A B x y P Q (l₁ ++ (none, false) :: l₂) c = 0 := by
    by_contra hne
    have hall := (hrow _ (by simp [List.filter_append, f1, f2]) (by simp; omega)).1 hne
    have := hall (none, false) (by simp)
    simp at this
  have hz : pair P Q c (run A x (l₁ ++ (none, false) :: l₂)) (run B y (l₁ ++ (some c, false) :: l₂)) = 0 := by
    rw [← hswap]; exact hfail
  have hnz : pair P Q c (run A x (l₁ ++ (some c, false) :: l₂)) (run B y (l₁ ++ (some c, false) :: l₂)) ≠ 0 :=
    hpass
  refine ⟨hswap, hz, hnz, ?_⟩
  intro heq
  rw [heq] at hz
  exact hnz hz

/-- Row 02ab99c786d0, its hypotheses as written (the length-four clause only weakens length 4, so the
iff holds through length three). -/
theorem row02ab_colour0 (A B : L → M) (x y : V) (P Q : I → Fin 2 → V)
    (hB : fit B ![0,1,1] ![0,1,1])
    (hrow : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 4 → ∀ c : Fin 3,
      ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some c) ∨
        (w.length = 4 ∧ (∀ e ∈ w, e.2 = true ∨ e.1 = some c)))
    (l₁ l₂ : List L)
    (h₁ : ∀ e ∈ l₁, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (h₂ : ∀ e ∈ l₂, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (hlen : l₁.length + l₂.length ≤ 2) :
    run A x (l₁ ++ (none, false) :: l₂) ≠ run A x (l₁ ++ (some 0, false) :: l₂) := by
  have h3 : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      (score A B x y P Q w 0 ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some 0) := by
    intro w hw hl
    rcases hrow w hw (by omega) 0 with h | ⟨h4, _⟩
    · exact h
    · omega
  exact (forms_blind_swap A B x y P Q hB 0 (by decide) (by decide) 3 h3 l₁ l₂ h₁ h₂ (by omega)).2.2.2

/-- Row 433d75130bbc, its hypotheses as written (exact through four): the swap works up to length four. -/
theorem row433d_colour0 (A B : L → M) (x y : V) (P Q : I → Fin 2 → V)
    (hB : fit B ![0,1,1] ![0,1,0])
    (hrow : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 4 → ∀ c : Fin 3,
      ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    (l₁ l₂ : List L)
    (h₁ : ∀ e ∈ l₁, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (h₂ : ∀ e ∈ l₂, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (hlen : l₁.length + l₂.length ≤ 3) :
    run A x (l₁ ++ (none, false) :: l₂) ≠ run A x (l₁ ++ (some 0, false) :: l₂) :=
  (forms_blind_swap A B x y P Q hB 0 (by decide) (by decide) 4 (fun w hw hl => hrow w hw hl 0)
    l₁ l₂ h₁ h₂ (by omega)).2.2.2

/-- BREAK: the swapped and original words are told apart by the row's clean test, so the iff cannot let
both readers' runs coincide on them: `(some 0,false)` passes colour 0, `(none,false)` does not. -/
theorem forms_break :
    (∀ e ∈ ([(some 0, false)] : List L), e.2 = true ∨ e.1 = some 0) ∧
    ¬ (∀ e ∈ ([(none, false)] : List L), e.2 = true ∨ e.1 = some 0) := by
  constructor
  · intro e he; simp at he; right; rw [he]
  · intro h; have := h (none, false) (by simp); simp at this

end ReaderBlindForms

import Mathlib

/-! ReaderBlindBilinear: ReaderBlind (README 2bx) carried to the matrix-reader rows that score through ONE
matrix `C c` per colour and run the second reader on the REVERSED word. Read from pnp row 69b2012352d7
(78p, Layout 10, "fixed width-three integer readers with a bilinear score per colour ... all lists through
length two and all triples with a blank in the middle? Reverse the right scan.", statement
`¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M), fit A ![2,1,1] ![1,1,0] ∧ fit B ![0,1,1] ![0,0,0] ∧ ∀ w, …`).
README 2cb noted the 2bz lemmas do not apply verbatim to this family (one matrix, reversed scan); this file
restates them for it. Council pnp/2026-12-14-0923, run-0921-1214, Celestia executor, no worker ask.
Created with AI assistance.

English: the second reader of row 69b2012352d7 has `r 0 = p 0 = 0`, so it is blind to colour 0, and that
stays true when it reads the word backwards. Take a blank-free word of length at most 2 whose letters are
all true or colour 0, with one `(some 0,false)` in it, and swap that letter for the blank `(none,false)`.
The second reader's reversed run is unchanged; call it `β`. The row's iff then says the colour-0 score of
the first reader's run against `β` is nonzero on the original word and exactly 0 on the swapped one. So
the colour-0 form `α ↦ ∑ i j, C 0 i j * α i * β j` must vanish on the first reader's swapped run and not on
its original run; in particular the first reader's two runs differ. The middle-blank triples of this row
give no such swap pair: their blank-free counterpart `[a, (some 0,false), c]` is not among the row's tested
words (`swap_partner_untested`).

DMP frame. COUNT: one colour, one swap, one reversed run, one bilinear form. WHY-LINKS: `fit` with
`r c = 0`, `p c = 0` gives `B (some c, b) = B (none, b)` (`fit_blind`, as in 2bx); reversing a word maps a
swap at one place to a swap at the mirrored place (`reverse_swap`), so a blind reader's reversed run is
unchanged (`run_rev_blind_swap`); the row's iff at the passing word forces the score nonzero, at the swapped
word forces it zero (`row69b2_colour0_on_A`). TICKS: `fit_blind`, `run_swap`, `reverse_swap`,
`run_rev_blind_swap`, `filter_none_nil`, `row69b2_colour0_on_A`, `row69b2_runs_differ`,
`swap_partner_untested`. BREAK: with `r 0 = 1` the second reader is not blind (`blind_needs_rank_zero`).
This is a cut-shaped reduction, not a proof of the row: the first reader's colour-0 system and the
coupling of the three colours are still open. -/

namespace ReaderBlindBilinear

abbrev I := Fin 3
abbrev V := I → ℤ
abbrev M := I → I → ℤ
abbrev L := Option (Fin 3) × Bool

/-- The row's `fit` (copied from the `let fit` of row 69b2012352d7). -/
def fit (A : L → M) (r p : Fin 3 → ℕ) : Prop :=
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
      A (some c,true) i j = A (some c,false) i j +
        (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

/-- The row's `run` (copied from its `let run`). -/
def run (A : L → M) (x : V) (w : List L) : V := w.foldl (fun t e i => ∑ j, A e i j * t j) x

/-- The row's colour-`c` score: one matrix `C c`, the second reader on the reversed word. -/
def score (A B : L → M) (x y : V) (C : Fin 3 → M) (w : List L) (c : Fin 3) : ℤ :=
  ∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j

/-- The row's tested words: at most one blank, and length ≤ 2 or a triple with the blank in the middle. -/
def tested (w : List L) : Prop :=
  (w.filter fun e => e.1.isNone).length ≤ 1 ∧ (w.length ≤ 2 ∨ ∃ (a c : L) (b : Bool), w = [a, (none, b), c])

/-- A reader with `r c = 0` and `p c = 0` is blind to colour `c` (as ReaderBlind.fit_blind, 2bx). -/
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

/-- Reversing maps a swap at one place to a swap at the mirrored place. -/
theorem reverse_swap (l₁ l₂ : List L) (e : L) :
    (l₁ ++ e :: l₂).reverse = l₂.reverse ++ e :: l₁.reverse := by
  simp

/-- So a blind reader's REVERSED run does not change when a colour-`c` letter becomes the blank of the
same bit. -/
theorem run_rev_blind_swap {B : L → M} {r p : Fin 3 → ℕ} (hB : fit B r p) (c : Fin 3) (hr : r c = 0)
    (hp : p c = 0) (y : V) (l₁ l₂ : List L) (b : Bool) :
    run B y (l₁ ++ (some c, b) :: l₂).reverse = run B y (l₁ ++ (none, b) :: l₂).reverse := by
  rw [reverse_swap, reverse_swap]
  exact run_swap B y _ _ _ _ (fit_blind hB c hr hp b)

theorem filter_none_nil (l : List L) (hl : ∀ e ∈ l, e.1 ≠ none) :
    l.filter (fun e => e.1.isNone) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  simpa [Option.isNone_iff_eq_none] using hl e he

/-- Row 69b2012352d7 (the row's iff as written, over `score`/`tested`): the second reader is blind to
colour 0, so on every colour-0-passing blank-free word of length ≤ 2 containing `(some 0,false)`, the
colour-0 form against the common reversed run `β` vanishes on the first reader's run of the swapped word
and not on its run of the original word. -/
theorem row69b2_colour0_on_A (A B : L → M) (x y : V) (C : Fin 3 → M)
    (hB : fit B ![0,1,1] ![0,0,0])
    (hrow : ∀ w : List L, tested w → ∀ c : Fin 3,
      (score A B x y C w c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    (l₁ l₂ : List L)
    (h₁ : ∀ e ∈ l₁, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (h₂ : ∀ e ∈ l₂, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (hlen : l₁.length + l₂.length ≤ 1) :
    (∑ i : I, ∑ j : I, C 0 i j * run A x (l₁ ++ (none, false) :: l₂) i *
        run B y (l₁ ++ (none, false) :: l₂).reverse j) = 0 ∧
    (∑ i : I, ∑ j : I, C 0 i j * run A x (l₁ ++ (some 0, false) :: l₂) i *
        run B y (l₁ ++ (none, false) :: l₂).reverse j) ≠ 0 := by
  have hswap := run_rev_blind_swap hB 0 (by decide) (by decide) y l₁ l₂ false
  have f1 := filter_none_nil l₁ (fun e he => (h₁ e he).1)
  have f2 := filter_none_nil l₂ (fun e he => (h₂ e he).1)
  have tpass : tested (l₁ ++ (some 0, false) :: l₂) :=
    ⟨by simp [List.filter_append, f1, f2], Or.inl (by simp; omega)⟩
  have tfail : tested (l₁ ++ (none, false) :: l₂) :=
    ⟨by simp [List.filter_append, f1, f2], Or.inl (by simp; omega)⟩
  have hw := (hrow _ tpass 0).2 (by
      intro e he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with he | he | he
      · exact (h₁ e he).2
      · right; rw [he]
      · exact (h₂ e he).2)
  have hfail : ¬ (∀ e ∈ l₁ ++ (none, false) :: l₂, e.2 = true ∨ e.1 = some 0) := by
    intro hall
    have := hall (none, false) (by simp)
    simp at this
  have h0 : score A B x y C (l₁ ++ (none, false) :: l₂) 0 = 0 := by
    by_contra hne
    exact hfail ((hrow _ tfail 0).1 hne)
  refine ⟨h0, ?_⟩
  have h1 : score A B x y C (l₁ ++ (some 0, false) :: l₂) 0 ≠ 0 := hw
  unfold score at h1
  rw [hswap] at h1
  exact h1

/-- Hence the first reader's runs of the two words differ. -/
theorem row69b2_runs_differ (A B : L → M) (x y : V) (C : Fin 3 → M)
    (hB : fit B ![0,1,1] ![0,0,0])
    (hrow : ∀ w : List L, tested w → ∀ c : Fin 3,
      (score A B x y C w c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    (l₁ l₂ : List L)
    (h₁ : ∀ e ∈ l₁, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (h₂ : ∀ e ∈ l₂, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0))
    (hlen : l₁.length + l₂.length ≤ 1) :
    run A x (l₁ ++ (some 0, false) :: l₂) ≠ run A x (l₁ ++ (none, false) :: l₂) := by
  intro heq
  obtain ⟨hz, hnz⟩ := row69b2_colour0_on_A A B x y C hB hrow l₁ l₂ h₁ h₂ hlen
  exact hnz (by rw [heq]; exact hz)

/-- The middle-blank triples give no swap pair: a blank-free triple is never a tested word. -/
theorem swap_partner_untested (a c : L) (d : Fin 3) (b : Bool) :
    ¬ tested [a, (some d, b), c] := by
  rintro ⟨_, hlen | ⟨a', c', b', h⟩⟩
  · simp at hlen
  · simp at h

/-- BREAK: with `r c = 1` the reader is not blind (the same witness as ReaderBlind's). -/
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

end ReaderBlindBilinear

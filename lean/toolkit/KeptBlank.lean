import Mathlib

/-! KeptBlank: on the matrix-reader layout rows that add "every triple with a blank that stays", a
zero first-reader blank matrix `A (none,false) = 0` discharges every such triple, so the row's full
clause is equivalent to its length-two clause. Read from pnp row 12500e6a6029 (og show 2026-12-14
12:5x CET, `prove open L2 t0 r1 72p`, owner lead-equal, lead-minted, a seat open; ASK quoted: "Layout
119. Left forward, right backward. Can one fitted pair of integer readers of widths two and four pass
all three colour tests through length two with at most one blank, and also on every triple with a blank
that stays? True deletes. Use fixed starts and one bilinear score per colour. Prove exclusion or give
data."), clause `∀ w, (blanks ≤ 1) → w.length ≤ 3 → (w.length ≤ 2 ∨ (none,false) ∈ w) → ∀ c, (score ≠ 0 ↔
∀ e ∈ w, e.2 = true ∨ e.1 = some c)`, with `run` copied from the row. Need line: the row's own feed,
quoted as data: "Test whether a kept blank alone blocks extending the short lists. It must force all
three scores to zero." Council pnp/2026-12-14-1252, run-1250-1214, Celestia executor, no worker ask.
Created with AI assistance.

English: a word that contains the kept blank `(none,false)` is never clean (that letter is neither
true nor coloured), so the row asks for score 0 on all of them. `run` is a fold of matrix steps, so
if the first reader's blank matrix is the zero matrix, every word containing that letter runs to the
zero vector and every bilinear score on it is 0, for every colour, every `C`, every second reader.
Hence, with `A (none,false) = 0`, the triple part costs nothing: the row clause holds iff the
length-two clause holds (`row_clause_iff_of_blank_zero`). Consequence [Lean]: a common fit of the
length-two problem with `A (none,false) = 0` is a common fit of the triple row, so a witness search for
the triple rows may fix that matrix to 0 (a smaller system), while an exclusion of the triple row must
in particular exclude the length-two problem with `A (none,false) = 0`.

DMP frame. COUNT: one zero letter, one fold, one bilinear score, one clause split (length ≤ 2 vs kept
blank). WHY-LINKS: `run_zero_vec` (the fold step is linear, so 0 stays 0), `run_eq_zero_of_mem`
(induction on the word; at the zero letter the vector becomes 0), `score_eq_zero_of_mem`,
`not_clean_of_kept_blank`, `row_clause_of_blank_zero`, `row_clause_iff_of_blank_zero`. TICKS: the six
lemmas. BREAK: the mirror choice `B (none,false) = 0` for the second reader also zeroes every kept-blank
word, but on rows whose second reader is blind to a colour (`r c = p c = 0`, README 2bx, e.g. Layout
119's `B` at colour 0) it forces `B (some 0,false) = B (none,false) = 0`, so the clean one-letter word
`[(some 0,false)]` would score 0 (`blind_zero_kills`): that route is closed on such rows; only the
first-reader route stays open. Truth of no row is settled here. -/

namespace KeptBlank

open Finset

/-- The row's fold, copied from pnp row 12500e6a6029, over any commutative semiring. -/
def run {R : Type*} [CommSemiring R] {L : Type*} (n : ℕ) (A : L → Fin n → Fin n → R)
    (x : Fin n → R) (w : List L) : Fin n → R :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

theorem run_zero_vec {R : Type*} [CommSemiring R] {L : Type*} (n : ℕ)
    (A : L → Fin n → Fin n → R) (w : List L) : run n A 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have h0 : (fun i => ∑ j, A e i j * (0 : Fin n → R) j) = 0 := by
      funext i; simp
    simp only [run, List.foldl_cons] at ih ⊢
    rw [h0]; exact ih

/-- A zero matrix letter anywhere in the word sends the run to the zero vector. -/
theorem run_eq_zero_of_mem {R : Type*} [CommSemiring R] {L : Type*} (n : ℕ)
    (A : L → Fin n → Fin n → R) (e0 : L) (h0 : A e0 = 0) :
    ∀ (w : List L) (x : Fin n → R), e0 ∈ w → run n A x w = 0 := by
  intro w
  induction w with
  | nil => intro x hm; simp at hm
  | cons e w ih =>
    intro x hm
    rcases List.mem_cons.mp hm with he | hw
    · subst he
      have hz : (fun i => ∑ j, A e0 i j * x j) = 0 := by
        funext i; simp [h0]
      simp only [run, List.foldl_cons]
      rw [hz]
      exact run_zero_vec n A w
    · simp only [run, List.foldl_cons]
      exact ih _ hw

theorem score_eq_zero_of_mem {R : Type*} [CommSemiring R] {L : Type*} (n m : ℕ)
    (A : L → Fin n → Fin n → R) (e0 : L) (h0 : A e0 = 0) (C : Fin n → Fin m → R)
    (x : Fin n → R) (β : Fin m → R) (w : List L) (hm : e0 ∈ w) :
    (∑ i : Fin n, ∑ j : Fin m, C i j * run n A x w i * β j) = 0 := by
  rw [run_eq_zero_of_mem n A e0 h0 w x hm]
  simp

/-- The row's letters. -/
abbrev L := Option (Fin 3) × Bool

/-- The kept blank is never clean, for any colour. -/
theorem not_clean_of_kept_blank (w : List L) (hm : ((none, false) : L) ∈ w) (c : Fin 3) :
    ¬ (∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro h
  rcases h _ hm with h1 | h1 <;> simp at h1

/-- The row's score for colour `c` (first reader forward, second on the reversed word). -/
def score (n m : ℕ) (A : L → Fin n → Fin n → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin n → ℤ)
    (y : Fin m → ℤ) (C : Fin 3 → Fin n → Fin m → ℤ) (c : Fin 3) (w : List L) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin m, C c i j * run n A x w i * run m B y w.reverse j

/-- The length-two clause of the row. -/
def Clause2 (n m : ℕ) (A : L → Fin n → Fin n → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin n → ℤ)
    (y : Fin m → ℤ) (C : Fin 3 → Fin n → Fin m → ℤ) : Prop :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    (score n m A B x y C c w ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

/-- The row's full clause (length two, plus every triple with the kept blank), as in 12500e6a6029. -/
def Clause3 (n m : ℕ) (A : L → Fin n → Fin n → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin n → ℤ)
    (y : Fin m → ℤ) (C : Fin 3 → Fin n → Fin m → ℤ) : Prop :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
    (w.length ≤ 2 ∨ ((none, false) : L) ∈ w) → ∀ c : Fin 3,
    (score n m A B x y C c w ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

theorem row_clause_of_blank_zero (n m : ℕ) (A : L → Fin n → Fin n → ℤ)
    (B : L → Fin m → Fin m → ℤ) (x : Fin n → ℤ) (y : Fin m → ℤ) (C : Fin 3 → Fin n → Fin m → ℤ)
    (hA : A (none, false) = 0) (h2 : Clause2 n m A B x y C) : Clause3 n m A B x y C := by
  intro w hb hl hw c
  by_cases hm : ((none, false) : L) ∈ w
  · have hs : score n m A B x y C c w = 0 :=
      score_eq_zero_of_mem n m A _ hA (C c) x _ w hm
    constructor
    · intro h; exact absurd hs h
    · intro h; exact absurd h (not_clean_of_kept_blank w hm c)
  · rcases hw with hw | hw
    · exact h2 w hb hw c
    · exact absurd hw hm

theorem clause2_of_clause3 (n m : ℕ) (A : L → Fin n → Fin n → ℤ)
    (B : L → Fin m → Fin m → ℤ) (x : Fin n → ℤ) (y : Fin m → ℤ) (C : Fin 3 → Fin n → Fin m → ℤ)
    (h3 : Clause3 n m A B x y C) : Clause2 n m A B x y C :=
  fun w hb hl c => h3 w hb (by omega) (Or.inl hl) c

/-- With a zero kept-blank matrix in the first reader, the triple row is the length-two row. -/
theorem row_clause_iff_of_blank_zero (n m : ℕ) (A : L → Fin n → Fin n → ℤ)
    (B : L → Fin m → Fin m → ℤ) (x : Fin n → ℤ) (y : Fin m → ℤ) (C : Fin 3 → Fin n → Fin m → ℤ)
    (hA : A (none, false) = 0) : Clause3 n m A B x y C ↔ Clause2 n m A B x y C :=
  ⟨clause2_of_clause3 n m A B x y C, row_clause_of_blank_zero n m A B x y C hA⟩

/-- BREAK of the mirror route: a zero second-reader letter kills a clean one-letter word, so on a
row whose second reader is blind to colour `c` (its `(some c,false)` matrix equals its kept-blank
matrix), `B (none,false) = 0` breaks the length-two clause. -/
theorem blind_zero_kills (n m : ℕ) (A : L → Fin n → Fin n → ℤ)
    (B : L → Fin m → Fin m → ℤ) (x : Fin n → ℤ) (y : Fin m → ℤ) (C : Fin 3 → Fin n → Fin m → ℤ)
    (c : Fin 3) (hblind : B (some c, false) = B (none, false)) (hB : B (none, false) = 0) :
    ¬ Clause2 n m A B x y C := by
  intro h2
  have hclean : ∀ e ∈ ([(some c, false)] : List L), e.2 = true ∨ e.1 = some c := by
    intro e he; simp at he; subst he; right; rfl
  have hne := (h2 [(some c, false)] (by simp) (by simp) c).mpr hclean
  apply hne
  unfold score
  have hz : run m B y ([(some c, false)] : List L).reverse = 0 :=
    run_eq_zero_of_mem m B (some c, false) (by rw [hblind, hB]) _ y (by simp)
  rw [hz]; simp

end KeptBlank

import Mathlib

/-! BadRestart: pnp row 749046375370 (lead-equal, lead-minted, `prove open L2 t0 r1 96p`, og show 2026-12-14
20:5x CET), "Layout 52 left forward right backward", scores through two products per colour, width three.
Need line, quoted (FEEDS): "Exclude this pattern or obtain one pair for the long clean test." Council
pnp/2026-12-14-2050, run-2049-1214, Celestia executor, no worker ask. Created with AI assistance.

English. In this row the zero clause `¬ ok → z = 0` carries NO length guard (only `ok → z ≠ 0` has
`w.length ≤ 3`). Prepending a card `e` restarts the row: the score of `e :: w` is the score of `w` from the left
start `A e *ᵥ x` and the right forms `Q c k ᵥ* B e` (`score_cons`); appending `e` restarts from the right start
`B e *ᵥ y` and the left forms `P c k ᵥ* A e` (`score_concat`). A non-blank card never adds a blank and never
repairs a wrong word, so the zero clause survives every non-blank restart, at every length (`zero_cons`,
`zero_concat`); a WRONG non-blank card (`(some c', false)`, `c' ≠ c`) restarts colour `c` to a score that is 0
on EVERY word with at most one blank (`wrong_prefix_zero`, `wrong_suffix_zero`); and a GOOD non-blank card restarts
the length-three nonzero clause to a length-two one (`good_cons_nonzero`). Necessary conditions only: no row is
settled here.

DMP frame. COUNT: one prepend and one append identity. WHY-LINKS: `List.foldl` (first card innermost on the
left), `List.reverse` (first card outermost on the right), `dotProduct_mulVec`. TICKS: the lemmas below.
BREAK: the blank `(none, _)` adds a blank, so the zero restart from a blank holds only on blank-free words
(`blank_prefix_zero`); the det conditions of `fit` are not used anywhere here. -/

namespace BadRestart

open Matrix

abbrev I := Fin 3
abbrev V := I → ℤ
abbrev M := Matrix I I ℤ
abbrev L := Option I × Bool

/-- The row's `run`, byte for byte. -/
def run (A : L → M) (x : V) (w : List L) : V := w.foldl (fun z e => (A e).mulVec z) x

/-- The row's `out`, byte for byte. -/
def out (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) : ℤ := ∑ i, P c k i * z i

/-- The row's score of colour `c` on the word `w`. -/
def score (A B : L → M) (x y : V) (P Q : I → Fin 2 → V) (c : I) (w : List L) : ℤ :=
  ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k

/-- The row's `ok`. -/
def ok (c : I) (w : List L) : Prop := ∀ e ∈ w, e.2 = true ∨ e.1 = some c

/-- The row's blank count. -/
def blanks (w : List L) : ℕ := (w.filter fun e => e.1.isNone).length

lemma run_cons (A : L → M) (x : V) (e : L) (w : List L) :
    run A x (e :: w) = run A ((A e).mulVec x) w := rfl

lemma run_concat (A : L → M) (x : V) (e : L) (w : List L) :
    run A x (w ++ [e]) = (A e).mulVec (run A x w) := by
  simp [run, List.foldl_append]

lemma out_mulVec (P : I → Fin 2 → V) (c : I) (N : M) (z : V) (k : Fin 2) :
    out P c (N.mulVec z) k = out (fun c k => vecMul (P c k) N) c z k := by
  show P c k ⬝ᵥ (N *ᵥ z) = vecMul (P c k) N ⬝ᵥ z
  exact dotProduct_mulVec _ _ _

/-- Prepending a card restarts the left start and the right forms. -/
theorem score_cons (A B : L → M) (x y : V) (P Q : I → Fin 2 → V) (c : I) (e : L) (w : List L) :
    score A B x y P Q c (e :: w) =
      score A B ((A e).mulVec x) y P (fun c k => vecMul (Q c k) (B e)) c w := by
  unfold score
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.reverse_cons, run_concat, out_mulVec, run_cons]

/-- Appending a card restarts the right start and the left forms. -/
theorem score_concat (A B : L → M) (x y : V) (P Q : I → Fin 2 → V) (c : I) (e : L) (w : List L) :
    score A B x y P Q c (w ++ [e]) =
      score A B x ((B e).mulVec y) (fun c k => vecMul (P c k) (A e)) Q c w := by
  unfold score
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [run_concat, out_mulVec, List.reverse_append]
  rfl

lemma blanks_cons_some (c' : I) (b : Bool) (w : List L) : blanks ((some c', b) :: w) = blanks w := by
  simp [blanks, List.filter_cons]

lemma blanks_concat_some (c' : I) (b : Bool) (w : List L) : blanks (w ++ [(some c', b)]) = blanks w := by
  simp [blanks, List.filter_append]

/-- The row's zero clause, at every length (as the row states it). -/
def Zero (A B : L → M) (x y : V) (P Q : I → Fin 2 → V) : Prop :=
  ∀ w : List L, blanks w ≤ 1 → ∀ c : I, ¬ ok c w → score A B x y P Q c w = 0

/-- The zero clause survives a restart by any non-blank card, prepended. -/
theorem zero_cons {A B : L → M} {x y : V} {P Q : I → Fin 2 → V} (h : Zero A B x y P Q) (c' : I) (b : Bool) :
    Zero A B ((A (some c', b)).mulVec x) y P (fun c k => vecMul (Q c k) (B (some c', b))) := by
  intro w hw c hok
  rw [← score_cons]
  refine h _ (by rw [blanks_cons_some]; exact hw) c ?_
  intro hall
  exact hok fun e he => hall e (List.mem_cons_of_mem _ he)

/-- The zero clause survives a restart by any non-blank card, appended. -/
theorem zero_concat {A B : L → M} {x y : V} {P Q : I → Fin 2 → V} (h : Zero A B x y P Q) (c' : I) (b : Bool) :
    Zero A B x ((B (some c', b)).mulVec y) (fun c k => vecMul (P c k) (A (some c', b))) Q := by
  intro w hw c hok
  rw [← score_concat]
  refine h _ (by rw [blanks_concat_some]; exact hw) c ?_
  intro hall
  exact hok fun e he => hall e (List.mem_append_left _ he)

/-- A wrong non-blank card in front kills colour `c` on every word with at most one blank. -/
theorem wrong_prefix_zero {A B : L → M} {x y : V} {P Q : I → Fin 2 → V} (h : Zero A B x y P Q)
    {c c' : I} (hc : c' ≠ c) (w : List L) (hw : blanks w ≤ 1) :
    score A B ((A (some c', false)).mulVec x) y P
      (fun c k => vecMul (Q c k) (B (some c', false))) c w = 0 := by
  rw [← score_cons]
  refine h _ (by rw [blanks_cons_some]; exact hw) c ?_
  intro hall
  rcases hall _ List.mem_cons_self with h1 | h1
  · exact Bool.false_ne_true h1
  · exact hc (Option.some_injective _ h1)

/-- A wrong non-blank card at the end kills colour `c` on every word with at most one blank. -/
theorem wrong_suffix_zero {A B : L → M} {x y : V} {P Q : I → Fin 2 → V} (h : Zero A B x y P Q)
    {c c' : I} (hc : c' ≠ c) (w : List L) (hw : blanks w ≤ 1) :
    score A B x ((B (some c', false)).mulVec y)
      (fun c k => vecMul (P c k) (A (some c', false))) Q c w = 0 := by
  rw [← score_concat]
  refine h _ (by rw [blanks_concat_some]; exact hw) c ?_
  intro hall
  rcases hall (some c', false) (List.mem_append_right _ (List.mem_singleton_self _)) with h1 | h1
  · exact Bool.false_ne_true h1
  · exact hc (Option.some_injective _ h1)

/-- The break: the kept blank in front kills every colour, but only on blank-free words. -/
theorem blank_prefix_zero {A B : L → M} {x y : V} {P Q : I → Fin 2 → V} (h : Zero A B x y P Q)
    (c : I) (w : List L) (hw : blanks w = 0) :
    score A B ((A (none, false)).mulVec x) y P
      (fun c k => vecMul (Q c k) (B (none, false))) c w = 0 := by
  rw [← score_cons]
  refine h _ (by simp [blanks] at hw ⊢; omega) c ?_
  intro hall
  rcases hall _ List.mem_cons_self with h1 | h1
  · exact Bool.false_ne_true h1
  · simp at h1

/-- A good non-blank card in front restarts the length-three nonzero clause to length two. -/
theorem good_cons_nonzero {A B : L → M} {x y : V} {P Q : I → Fin 2 → V} {c c' : I} {b : Bool}
    (hgood : b = true ∨ c' = c)
    (hnz : ∀ w : List L, blanks w ≤ 1 → w.length ≤ 3 → ok c w → score A B x y P Q c w ≠ 0)
    (w : List L) (hw : blanks w ≤ 1) (hl : w.length ≤ 2) (hok : ok c w) :
    score A B ((A (some c', b)).mulVec x) y P (fun c k => vecMul (Q c k) (B (some c', b))) c w ≠ 0 := by
  rw [← score_cons]
  refine hnz _ (by rw [blanks_cons_some]; exact hw) (by simp; omega) ?_
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · rcases hgood with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact hok e he

end BadRestart

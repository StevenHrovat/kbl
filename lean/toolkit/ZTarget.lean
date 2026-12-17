import Mathlib

/-!
# ZTarget: the rank-two target of row e030af47bb56 (lean/toolkit/README 2fv)

Created with AI assistance (hunt/2026-12-17-0059, council run-0059-1217, Celestia).

Row e030af47bb56 (piece 1 of 2, depth-2 cut, parent 795726b9095f) asks for a target
`T : I → Mat` passing `test`. Its hypotheses hand over `z c i j = ∑ k, P c k i * Q c k j`.
This file proves that `T := z` meets every conjunct of `test` that mentions `T`:
the determinant is zero (a sum of two rank-one 3×3 matrices), `wide (z c)` is the row's own
"not all second minors zero" hypothesis, and the bilinear sum `n` built from `z c` equals `s w c`.
What is left for the row is the nonflat part: `wide (A (D i))`, `wide (B (D i))` and
`(A (K i)).det = 0 ∨ (B (K i)).det = 0`. A tool, not a proof of the row.
-/

namespace ZTarget

/-- A sum of two rank-one 3×3 integer matrices has determinant zero. -/
theorem det_two_rank_one (P Q : Fin 2 → Fin 3 → ℤ) :
    (Matrix.of fun i j : Fin 3 => ∑ k : Fin 2, P k i * Q k j).det = 0 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_two]
  ring

/-- The row's `wide` is the negation of "all second minors zero", with the row's variable order. -/
theorem wide_iff_not_flat (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (∃ a b i j : Fin 3, M a i * M b j ≠ M a j * M b i) ↔
      ¬ (∀ i j a b : Fin 3, M i j * M a b = M i b * M a j) := by
  constructor
  · rintro ⟨a, b, i, j, h⟩ hall
    exact h (hall a i b j)
  · intro h
    by_contra hne
    push_neg at hne
    exact h (fun i j a b => hne i a j b)

/-- The bilinear sum built from `z` splits into the two products of `s`. -/
theorem n_eq_s (P Q : Fin 2 → Fin 3 → ℤ) (X Y : Fin 3 → ℤ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 2, P k i * Q k j) * X i * Y j) =
      ∑ k : Fin 2, (∑ i : Fin 3, P k i * X i) * (∑ j : Fin 3, Q k j * Y j) := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- Row shape: if the bilinear target sums of `z` equal `s` and `s` meets the pattern,
then so does `n`. Stated over an arbitrary pattern `ok` and reads `X w`, `Y w`. -/
theorem pattern_transfer {W : Type*} (legal : W → Prop) (len : W → ℕ) (ok : W → Fin 3 → Prop)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℤ) (X Y : W → Fin 3 → ℤ)
    (hs : ∀ w, legal w → (len w ≤ 3 → ∀ c,
        (∑ k : Fin 2, (∑ i, P c k i * X w i) * (∑ j, Q c k j * Y w j)) ≠ 0 ↔ ok w c) ∧
      (∀ c, ¬ ok w c → (∑ k : Fin 2, (∑ i, P c k i * X w i) * (∑ j, Q c k j * Y w j)) = 0)) :
    ∀ w, legal w → ∀ c,
      let n := ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 2, P c k i * Q c k j) * X w i * Y w j
      (¬ ok w c → n = 0) ∧ (len w ≤ 3 → ok w c → n ≠ 0) := by
  intro w hw c
  simp only
  rw [n_eq_s (P c) (Q c) (X w) (Y w)]
  refine ⟨(hs w hw).2 c, fun hl hok => ((hs w hw).1 hl c).2 hok⟩

end ZTarget

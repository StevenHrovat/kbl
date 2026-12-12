import Mathlib

/-!
# AG25-COVER-AREA54, depth-8 piece 147e42cf770d: the weight bound is implied

Created with AI assistance (council hunt/2026-12-12-1608, Entropy).
Break attempt on the pnp row 147e42cf770d (piece 1 of 3 of a certified cut, depth 8).
Its statement ends with three hypotheses on the candidate rows `c.1`:
`(∑ i ∈ c.1, 2^i.val : ℕ) < 4624`, `(0 : Fin 25) ∉ c.1` and `∀ i ∈ c.1, i.val < 11`.
This file proves that the third implies the first: every set of rows below 11 has
weight at most `2^11 - 1 = 2047 < 4624`. So the weight bound prunes nothing, and the
piece's whole content is the search over the twelve remaining rectangles.
-/

namespace KBL.AG25

/-- Any set of rows of `Fin 25` whose indices are all below `11` has weight below `2048`. -/
theorem weight_lt_of_lt_eleven (c : Finset (Fin 25)) (h : ∀ i ∈ c, i.val < 11) :
    (∑ i ∈ c, 2 ^ i.val : ℕ) < 2048 := by
  have hsub : c ⊆ Finset.univ.filter (fun i : Fin 25 => i.val < 11) := by
    intro i hi
    simp [h i hi]
  calc (∑ i ∈ c, 2 ^ i.val : ℕ)
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 25 => i.val < 11), 2 ^ i.val :=
        Finset.sum_le_sum_of_subset hsub
    _ < 2048 := by decide

/-- The row 147e42cf770d's weight hypothesis `< 4624` follows from `∀ i ∈ c.1, i.val < 11`. -/
theorem piece_147e42cf770d_weight_redundant (c : Finset (Fin 25)) (h : ∀ i ∈ c, i.val < 11) :
    (∑ i ∈ c, 2 ^ i.val : ℕ) < 4624 :=
  lt_trans (weight_lt_of_lt_eleven c h) (by norm_num)

end KBL.AG25

#print axioms KBL.AG25.piece_147e42cf770d_weight_redundant

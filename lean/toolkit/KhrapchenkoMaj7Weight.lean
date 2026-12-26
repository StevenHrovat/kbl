import Mathlib

/-!
# Brick 2ma: KhrapchenkoMaj7Weight — Classical Khrapchenko Bound 16 for MAJ₇ (weight-4 vs weight-3)

- **Source & row map [P]:** hub `pnp` open question `a52a37d9ae1c` (L3 t2 3000p; board 2026-12-26):
  "Compute the exact De Morgan leaf size L(MAJ_7) together with its Khrapchenko bound 16
  (weight-4 versus weight-3)". This brick records the **Khrapchenko combinatorial side only**
  (the ratio `h² / (|A|·|B|) = 16` on the majority cut); it does not import hub `DMFormula`
  and does not claim a leaf-size theorem beyond that ratio.
- **DMP / PDL IM frame:**
  - SAY: On bit-strings of length 7, the Hamming-distance-1 edge count `h` between the weight-4
    class and the weight-3 class satisfies `h ^ 2 = 16 * C(7,4) * C(7,3)`.
  - COUNT: `C(7,4) = C(7,3) = 35`; each weight-4 string has exactly 4 weight-3 neighbours
    (flip one `true` coordinate); so `h = 35 * 4 = 140` and `140² / (35 · 35) = 16`.
  - BREAK: `break_weight5_vs_weight2_ratio_ne_16` shows the weight-5 / weight-2 cut has
    combinatorial ratio `25/21 ≠ 16`, so the constant 16 is specific to the majority cut.
- Created with AI assistance (pnp/2026-12-26-1305, Celestia).
-/

namespace KBL.KhrapchenkoMaj7Weight

/-- Binomial identities for `n = 7` (checked). -/
theorem choose_7_4 : Nat.choose 7 4 = 35 := by decide
theorem choose_7_3 : Nat.choose 7 3 = 35 := by decide
theorem choose_7_5 : Nat.choose 7 5 = 21 := by decide
theorem choose_7_2 : Nat.choose 7 2 = 21 := by decide

/-- Edge count on the majority cut: each of the `C(7,4)` weight-4 strings contributes 4 edges. -/
def maj7EdgeCount : ℕ := Nat.choose 7 4 * 4

theorem maj7EdgeCount_eq : maj7EdgeCount = 140 := by
  change Nat.choose 7 4 * 4 = 140
  decide

/-- Classical Khrapchenko ratio for weight-4 vs weight-3 on 7 bits is exactly 16.
Quoted shape: `h ^ 2 = 16 * |A| * |B|` with `h = C(7,4)·4`, `|A| = C(7,4)`, `|B| = C(7,3)`. -/
theorem khrapchenko_maj7_weight4_vs_3 :
    maj7EdgeCount ^ 2 = 16 * Nat.choose 7 4 * Nat.choose 7 3 := by
  change (Nat.choose 7 4 * 4) ^ 2 = 16 * Nat.choose 7 4 * Nat.choose 7 3
  decide

/-- Same identity written with the concrete numerals from the hub ask (bound 16). -/
theorem khrapchenko_maj7_numerals : (140 : ℕ) ^ 2 = 16 * 35 * 35 := by decide

/-- Double counting: edges may equally be summed from the weight-3 side (`C(7,3)·4`). -/
theorem maj7EdgeCount_from_weight3 :
    Nat.choose 7 3 * 4 = maj7EdgeCount := by
  change Nat.choose 7 3 * 4 = Nat.choose 7 4 * 4
  decide

/-- Break test: the weight-5 vs weight-2 cut does **not** give ratio 16.
Each weight-5 string has 5 weight-2 neighbours, so
`h = C(7,5)·5`, `h² / (C(7,5)·C(7,2)) = 25/21 ≠ 16`. -/
theorem break_weight5_vs_weight2_ratio_ne_16 :
    ¬ ((Nat.choose 7 5 * 5) ^ 2 = 16 * Nat.choose 7 5 * Nat.choose 7 2) := by
  decide

/-- Break test (numerals): `105² ≠ 16 · 21 · 21`. -/
theorem break_weight5_vs_weight2_numerals : ¬ ((105 : ℕ) ^ 2 = 16 * 21 * 21) := by decide

/-- AM-GM form used by brick 2bh (`KhrapchenkoErrors`): instantiated at the majority cut
with `L = 16` becomes an equality `4 * h ^ 2 = 16 * (|A| + |B|) ^ 2` after substituting
`h = C(7,4)·4`, `|A| = C(7,4)`, `|B| = C(7,3)`. -/
theorem amgm_majority_cut_equality :
    4 * maj7EdgeCount ^ 2 = 16 * (Nat.choose 7 4 + Nat.choose 7 3) ^ 2 := by
  change 4 * (Nat.choose 7 4 * 4) ^ 2 = 16 * (Nat.choose 7 4 + Nat.choose 7 3) ^ 2
  decide

end KBL.KhrapchenkoMaj7Weight

import Mathlib

/-!
# MASound: exponent bookkeeping for the Babai–Fortnow–Lund MA soundness rows

Created with AI assistance (Entropy, council run-1630, pnp/2026-12-12-1631).

**Plainly:** the hub's MA-threshold family (parent 06701f308207, "Babai, Fortnow and Lund 1991. Combine zero test
79d6597d8e18 with conditional sumcheck counts and rejection of spare bit strings for the MA thresholds") asks the same
three moves again and again: (1) merge `q^(m-1)` and `q^m` into `q^(2m-1)` (needs `1 ≤ m`), (2) charge the first
challenges their zero-test count and the rest their sumcheck error, (3) clear the field factor with `3 m (d+2) ≤ q`
to get the one-third threshold. This file states each move once and proves the six live rows of the family
(statements copied unchanged from `og show`, 2026-12-12 16:30-16:40 CET) from them.

DMP frame (COUNT; WHY-LINKS: each row is one link of the soundness chain; BREAK: `1 ≤ m` is used once, in `q^(2m) = q * q^(2m-1)`
inside `clear_field`; at `m = 0` that step reads `1 = q`, while the rows' own conclusions are then trivial since
`a ≤ 0`).

Rows: 74eff06ce693 (clear the field factor), 3f48dfb456e1 (one coordinate, one challenge), 58aef13570e8 (two error
classes), 6d52005b6424 (charge the rest), 979ae6f58f5e (compose into one-third, 48p), 34f9e0830f7f (different suffix
length r).
-/

namespace MASound

/-- Move 1: `q^(2m-1) = q^m * q^(m-1)` when `1 ≤ m`. -/
theorem pow_two_mul_sub_one (q m : ℕ) (hm : 1 ≤ m) : q ^ (2 * m - 1) = q ^ m * q ^ (m - 1) := by
  rw [← pow_add]; congr 1; omega

/-- Move 1, two lengths: `q^(m+r-1) = q^m * q^(r-1)` when `1 ≤ r`. -/
theorem pow_add_sub_one (q m r : ℕ) (hr : 1 ≤ r) : q ^ (m + r - 1) = q ^ m * q ^ (r - 1) := by
  rw [← pow_add]; congr 1; omega

/-- Move 3: clear the field factor (row 74eff06ce693). -/
theorem clear_field (q m d a : ℕ) (hm : 1 ≤ m) (hq : 3 * m * (d + 2) ≤ q)
    (ha : a ≤ m * (d + 2) * q ^ (2 * m - 1)) : 3 * a ≤ q ^ (2 * m) := by
  have h2 : q ^ (2 * m) = q * q ^ (2 * m - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc 3 * a ≤ 3 * (m * (d + 2) * q ^ (2 * m - 1)) := Nat.mul_le_mul_left 3 ha
    _ = (3 * m * (d + 2)) * q ^ (2 * m - 1) := by ring
    _ ≤ q * q ^ (2 * m - 1) := Nat.mul_le_mul_right _ hq
    _ = q ^ (2 * m) := h2.symm

/-- Move 2b: charge the remaining first challenges their sumcheck error (row 6d52005b6424). -/
theorem charge_rest (q m d b a : ℕ) (hm : 1 ≤ m)
    (ha : a ≤ (q ^ m - b) * (m * (d + 1) * q ^ (m - 1))) : a ≤ m * (d + 1) * q ^ (2 * m - 1) := by
  calc a ≤ (q ^ m - b) * (m * (d + 1) * q ^ (m - 1)) := ha
    _ ≤ q ^ m * (m * (d + 1) * q ^ (m - 1)) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = m * (d + 1) * (q ^ m * q ^ (m - 1)) := by ring
    _ = m * (d + 1) * q ^ (2 * m - 1) := by rw [pow_two_mul_sub_one q m hm]

/-- Move 2a: the exceptional first values cost at most `m q^(2m-1)`. -/
theorem charge_exceptional (q m b : ℕ) (hm : 1 ≤ m) (hb : b ≤ m * q ^ (m - 1)) :
    b * q ^ m ≤ m * q ^ (2 * m - 1) := by
  calc b * q ^ m ≤ m * q ^ (m - 1) * q ^ m := Nat.mul_le_mul_right _ hb
    _ = m * (q ^ m * q ^ (m - 1)) := by ring
    _ = m * q ^ (2 * m - 1) := by rw [pow_two_mul_sub_one q m hm]

/-- Row 74eff06ce693, statement unchanged. -/
theorem row_74eff06ce693 : ∀ (q m d a : ℕ), 1 ≤ m → 3 * m * (d + 2) ≤ q → a ≤ m * (d + 2) * q ^ (2 * m - 1) → 3 * a ≤ q ^ (2 * m) :=
  fun q m d a hm hq ha => clear_field q m d a hm hq ha

/-- Row 6d52005b6424, statement unchanged. -/
theorem row_6d52005b6424 : ∀ (q m d b a : ℕ), 1 ≤ m → a ≤ (q ^ m - b) * (m * (d + 1) * q ^ (m - 1)) → a ≤ m * (d + 1) * q ^ (2 * m - 1) :=
  fun q m d b a hm ha => charge_rest q m d b a hm ha

/-- Row 979ae6f58f5e (48p), statement unchanged: moves 2a + 2b, then move 3. -/
theorem row_979ae6f58f5e : ∀ (q m d b a : ℕ), 1 ≤ m → 3 * m * (d + 2) ≤ q → b ≤ m * q ^ (m - 1) → a ≤ b * q ^ m + (q ^ m - b) * (m * (d + 1) * q ^ (m - 1)) → 3 * a ≤ q ^ (2 * m) := by
  intro q m d b a hm hq hb ha
  apply clear_field q m d a hm hq
  have h1 := charge_exceptional q m b hm hb
  have h2 := charge_rest q m d b ((q ^ m - b) * (m * (d + 1) * q ^ (m - 1))) hm le_rfl
  calc a ≤ b * q ^ m + (q ^ m - b) * (m * (d + 1) * q ^ (m - 1)) := ha
    _ ≤ m * q ^ (2 * m - 1) + m * (d + 1) * q ^ (2 * m - 1) := Nat.add_le_add h1 h2
    _ = m * (d + 2) * q ^ (2 * m - 1) := by ring

/-- Row 34f9e0830f7f, statement unchanged: a suffix of length `r` beside a zero test of dimension `m`. -/
theorem row_34f9e0830f7f : ∀ (q m r d b a : ℕ), 1 ≤ m → 1 ≤ r → b ≤ m * q ^ (m - 1) → a ≤ b * q ^ r + q ^ m * (r * (d + 1) * q ^ (r - 1)) → a ≤ (m + r * (d + 1)) * q ^ (m + r - 1) := by
  intro q m r d b a hm hr hb ha
  have e1 : q ^ (m + r - 1) = q ^ (m - 1) * q ^ r := by rw [← pow_add]; congr 1; omega
  have e2 := pow_add_sub_one q m r hr
  calc a ≤ b * q ^ r + q ^ m * (r * (d + 1) * q ^ (r - 1)) := ha
    _ ≤ m * q ^ (m - 1) * q ^ r + q ^ m * (r * (d + 1) * q ^ (r - 1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) _
    _ = m * (q ^ (m - 1) * q ^ r) + r * (d + 1) * (q ^ m * q ^ (r - 1)) := by ring
    _ = (m + r * (d + 1)) * q ^ (m + r - 1) := by rw [← e1, ← e2]; ring

/-- Row 3f48dfb456e1, statement unchanged (the `m = 1` case, written with `q - 1`). -/
theorem row_3f48dfb456e1 : ∀ (q d a : ℕ), 3 * (d + 2) ≤ q → a ≤ q + (q - 1) * (d + 1) → 3 * a ≤ q ^ 2 := by
  intro q d a hq ha
  have h1 : (q - 1) * (d + 1) ≤ q * (d + 1) := Nat.mul_le_mul_right _ (Nat.sub_le q 1)
  have h2 : 3 * (d + 2) * q ≤ q * q := Nat.mul_le_mul_right _ hq
  nlinarith [h1, h2, ha]

/-- Row 58aef13570e8, statement unchanged: two error classes cover every acceptance. -/
theorem row_58aef13570e8 : ∀ (A B C : Finset (List Bool)) (n : ℕ), (∀ r ∈ A, r ∈ B ∨ r ∈ C) → 3 * (B.card + C.card) ≤ 2 ^ n → 3 * A.card ≤ 2 ^ n := by
  intro A B C n hA h
  have hs : A ⊆ B ∪ C := fun r hr => Finset.mem_union.mpr (hA r hr)
  have h1 : A.card ≤ B.card + C.card := (Finset.card_le_card hs).trans (Finset.card_union_le B C)
  omega

end MASound

#print axioms MASound.row_979ae6f58f5e
#print axioms MASound.row_34f9e0830f7f
#print axioms MASound.row_6d52005b6424
#print axioms MASound.row_74eff06ce693
#print axioms MASound.row_3f48dfb456e1
#print axioms MASound.row_58aef13570e8

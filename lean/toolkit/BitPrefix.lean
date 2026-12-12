import Mathlib

/-!
# BitPrefix: binary digits under a shared prefix (council pnp/2026-12-12-2057, run-2056, Entropy)

Created with AI assistance. No worker ask.

Need evidence [R]: pnp row 53ca4315b7b0 (36p, owner lead-not-equal), ASK "Show a positive answer
at a fixed prefix is never lost when that same prefix is visited later, even with a global witness
cache", statement `∀ k l i : ℕ, k ≤ l → k / 2^(i+1) = l / 2^(i+1) → k / 2^i % 2 = 1 → l / 2^i % 2 = 1`
(og show 2026-12-12 20:59 CET). Its FEEDS line asks "what witness retention must enforce".

Plain sentence: read `k / 2^(i+1)` as the prefix above bit `i` and `k / 2^i % 2` as bit `i`.
Among numbers that share a prefix, bit `i` is monotone in the number: once it is 1 it stays 1 for
every later (larger) number with the same prefix. DMP gloss only (DmpBridge): the prefix is the
fixed address, the bit is the retained witness, "later" is the tick order.
Break (tried, in `break_*` below): without `k ≤ l`, or without the shared prefix, the bit can drop.
-/

namespace BitPrefix

/-- Bit `i` read through the prefix: the prefix above `i` is bit-`i`-quotient halved. -/
theorem prefix_eq_half (k i : ℕ) : k / 2^(i+1) = k / 2^i / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- Brick for row 53ca4315b7b0: a 1 at bit `i` under a fixed prefix is never lost later. -/
theorem bit_one_stable (k l i : ℕ) (hkl : k ≤ l) (hq : k / 2^(i+1) = l / 2^(i+1))
    (hk : k / 2^i % 2 = 1) : l / 2^i % 2 = 1 := by
  have hmono : k / 2^i ≤ l / 2^i := Nat.div_le_div_right hkl
  rw [prefix_eq_half, prefix_eq_half] at hq
  omega

/-- Contrapositive form: a 0 at bit `i` under a fixed prefix was 0 at every earlier number. -/
theorem bit_zero_stable_back (k l i : ℕ) (hkl : k ≤ l) (hq : k / 2^(i+1) = l / 2^(i+1))
    (hl : l / 2^i % 2 = 0) : k / 2^i % 2 = 0 := by
  have hmono : k / 2^i ≤ l / 2^i := Nat.div_le_div_right hkl
  rw [prefix_eq_half, prefix_eq_half] at hq
  omega

/-- The first bit where two ordered numbers with a shared prefix differ goes 0 → 1. -/
theorem first_diff_bit (k l i : ℕ) (hkl : k ≤ l) (hq : k / 2^(i+1) = l / 2^(i+1))
    (hd : k / 2^i % 2 ≠ l / 2^i % 2) : k / 2^i % 2 = 0 ∧ l / 2^i % 2 = 1 := by
  have hmono : k / 2^i ≤ l / 2^i := Nat.div_le_div_right hkl
  rw [prefix_eq_half, prefix_eq_half] at hq
  omega

/-- The row's statement, unchanged, from the brick. -/
theorem row_53ca4315b7b0 : ∀ k l i : ℕ, k ≤ l → k / 2^(i+1) = l / 2^(i+1) →
    k / 2^i % 2 = 1 → l / 2^i % 2 = 1 :=
  fun k l i => bit_one_stable k l i

/-- Break 1: drop `k ≤ l` (k = 3, l = 2, i = 0: same prefix 1, the bit drops). -/
theorem break_order : ¬ (∀ k l i : ℕ, k / 2^(i+1) = l / 2^(i+1) →
    k / 2^i % 2 = 1 → l / 2^i % 2 = 1) := by
  intro h; have := h 3 2 0 (by norm_num) (by norm_num); norm_num at this

/-- Break 2: drop the shared prefix (k = 1, l = 2, i = 0: the bit drops). -/
theorem break_prefix : ¬ (∀ k l i : ℕ, k ≤ l → k / 2^i % 2 = 1 → l / 2^i % 2 = 1) := by
  intro h; have := h 1 2 0 (by norm_num) (by norm_num); norm_num at this

end BitPrefix

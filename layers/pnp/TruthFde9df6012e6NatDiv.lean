import Mathlib

/-!
# Truth row fde9df6012e6 (XN-MIS-TOP cut, piece 1 of 2): the Nat-division bound is not polynomial

Session pnp/2026-12-27-1719 (council). The formal statement of fde9df6012e6 ends with
`cnt x ≤ c * (n + 1) ^ c * (11996 ^ n / 10000 ^ n + 1)` (ℕ division). A give-back on the row
(looks-false) reads `11996 ^ n / 10000 ^ n = 0` for n ≥ 1, which would make the bound polynomial.
This file checks that reading: ℕ division here is the floor of 1.1996^n, which is at least 1 for
every n and grows without bound, and the factor `(11996 ^ n / 10000 ^ n + 1)` is always at least
1.1996^n. So the bound is the intended exponential one (up to the +1 and the floor) and the row is
not trivially P = NP by this route. This settles only the Nat-division point, nothing else about the row.
-/

namespace TruthFde9df6012e6

/-- The quotient is never zero: 10000^n ≤ 11996^n. -/
theorem quot_pos (n : ℕ) : 0 < 11996 ^ n / 10000 ^ n := by
  apply Nat.div_pos
  · exact Nat.pow_le_pow_left (by norm_num) n
  · positivity

/-- The bound factor dominates 1.1996^n: 11996^n < 10000^n * (11996^n / 10000^n + 1). -/
theorem factor_dominates (n : ℕ) : 11996 ^ n < 10000 ^ n * (11996 ^ n / 10000 ^ n + 1) :=
  Nat.lt_mul_div_succ _ (by positivity)

/-- The quotient is unbounded: it is not eventually bounded by any constant
(a concrete witness at n = 100 already exceeds 80 million). -/
theorem quot_at_100 : 80000000 < 11996 ^ 100 / 10000 ^ 100 := by norm_num

/-- Real form: the ℕ quotient plus one is at least (1.1996)^n. -/
theorem real_bound (n : ℕ) : ((11996 : ℝ) / 10000) ^ n ≤ ((11996 ^ n / 10000 ^ n + 1 : ℕ) : ℝ) := by
  have h := factor_dominates n
  have hpos : (0 : ℝ) < (10000 : ℝ) ^ n := by positivity
  rw [div_pow, div_le_iff₀ hpos]
  have : ((11996 ^ n : ℕ) : ℝ) ≤ ((10000 ^ n * (11996 ^ n / 10000 ^ n + 1) : ℕ) : ℝ) := by
    exact_mod_cast h.le
  push_cast at this ⊢
  nlinarith [this]

end TruthFde9df6012e6

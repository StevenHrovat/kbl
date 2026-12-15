import Mathlib

/-! Witness-budget shape for pnp row c698ce864007 (council run-0149-1215, hunt/2026-12-15-0151, Celestia executor,
no worker ask). Created with AI assistance.
Need line (quoted from `og show c698ce864007`, the row's own statement, data): the witness bound
`w.length ≤ b * (2 ^ (x.length + k * Nat.log2 (x.length + 2)) / (x.length + 2)^(k+1) + 1)`, while the
universal block ranges over every `i` with `i.length = (x.length + k * Nat.log2 (x.length + 2))`.
English: (1) the k-dependence of the budget cancels: for every k the budget is at most `b * (2^n / (n+2) + 1)`;
(2) for `n ≥ 4b + 2` the budget is below `2^n`, so it is below the number of strings `i` the universal block
ranges over (there are `2^(n + k * log2 (n+2)) ≥ 2^n` of them). So a witness that lists one bit per `i` (the
naive truth table) never fits; a proof of the row must compress, which is where its hypothesis
`∀ L, L ∈ P → L ∈ ACC0` has to enter (the row's ASK names Williams 2014). Not a proof of the row.
DMP frame. COUNT: two facts and one break. WHY-LINKS: `2 ^ log2 (n+2) ≤ n+2` turns `2^(k·log2(n+2))` into at most
`(n+2)^k`, which cancels against `(n+2)^k` in the divisor. TICKS: one power bound, one division monotonicity,
one cancellation, one linear closing step. BREAK: below `4b + 2` the budget can reach `2^n` (`budget_break`, n = 0).
-/

namespace WitnessBudgetACC

/-- `2 ^ (k * log2 (n+2)) ≤ (n+2)^k`. -/
theorem pow_klog_le (n k : ℕ) : 2 ^ (k * Nat.log2 (n + 2)) ≤ (n + 2) ^ k := by
  have h : 2 ^ Nat.log2 (n + 2) ≤ n + 2 := Nat.log2_self_le (by omega)
  calc 2 ^ (k * Nat.log2 (n + 2)) = (2 ^ Nat.log2 (n + 2)) ^ k := by
          rw [mul_comm, pow_mul]
    _ ≤ (n + 2) ^ k := Nat.pow_le_pow_left h k

/-- The k-dependence of the row's witness budget cancels. -/
theorem budget_core_le (n k : ℕ) :
    2 ^ (n + k * Nat.log2 (n + 2)) / (n + 2) ^ (k + 1) ≤ 2 ^ n / (n + 2) := by
  have hpos : 0 < (n + 2) ^ k := by positivity
  calc 2 ^ (n + k * Nat.log2 (n + 2)) / (n + 2) ^ (k + 1)
      ≤ ((n + 2) ^ k * 2 ^ n) / ((n + 2) ^ k * (n + 2)) := by
        rw [pow_succ]
        apply Nat.div_le_div_right
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_right _ (pow_klog_le n k)
    _ = 2 ^ n / (n + 2) := Nat.mul_div_mul_left _ _ hpos

/-- The full budget, as the row writes it, is at most `b * (2^n / (n+2) + 1)`, for every `k`. -/
theorem budget_le (b n k : ℕ) :
    b * (2 ^ (n + k * Nat.log2 (n + 2)) / (n + 2) ^ (k + 1) + 1) ≤ b * (2 ^ n / (n + 2) + 1) :=
  Nat.mul_le_mul_left b (Nat.add_le_add_right (budget_core_le n k) 1)

/-- For `n ≥ 4b + 2` the budget is below `2^n`, for every `k`: the naive one-bit-per-`i` witness never fits. -/
theorem budget_lt_table (b n k : ℕ) (hn : 4 * b + 2 ≤ n) :
    b * (2 ^ (n + k * Nat.log2 (n + 2)) / (n + 2) ^ (k + 1) + 1) < 2 ^ n := by
  have h1 := budget_le b n k
  have hq : 2 ^ n / (n + 2) * (n + 2) ≤ 2 ^ n := Nat.div_mul_le_self _ _
  have h4 : 4 * (b * (2 ^ n / (n + 2))) ≤ 2 ^ n := by
    calc 4 * (b * (2 ^ n / (n + 2))) = 2 ^ n / (n + 2) * (4 * b) := by ring
      _ ≤ 2 ^ n / (n + 2) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ n := hq
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have e : b * (2 ^ n / (n + 2) + 1) = b * (2 ^ n / (n + 2)) + b := by ring
  rw [e] at h1
  generalize b * (2 ^ n / (n + 2)) = X at h1 h4
  generalize 2 ^ n = Y at h4 hlt ⊢
  generalize b * (2 ^ (n + k * Nat.log2 (n + 2)) / (n + 2) ^ (k + 1) + 1) = Z at h1 ⊢
  omega

/-- Break: without the size condition the budget can reach `2^n` (b = 1, n = 0, k = 0). -/
theorem budget_break :
    ¬ (1 * (2 ^ (0 + 0 * Nat.log2 (0 + 2)) / (0 + 2) ^ (0 + 1) + 1) < 2 ^ 0) := by decide

end WitnessBudgetACC

#print axioms WitnessBudgetACC.budget_lt_table
#print axioms WitnessBudgetACC.budget_break

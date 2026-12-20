/-
Brick 2li: CertCutTriplePenaltyParity (hunt/2026-12-20-1731, Celestia). Created with AI assistance.

The certified-cut key-case rows of the AG25 family (e.g. hub pnp row d08cd3d014b2, "Key 268 case of
d01628ce1708") carry the penalty t := ∑ i, ∑ j, (n i j - 1) * (n i j - 2) over natural numbers together with a
hypothesis `t%2 = 0`. This brick shows that hypothesis is always true (truncated subtraction included), so a
prover may discharge or ignore it, and that each summand vanishes exactly when n ≤ 2.
-/
import Mathlib

namespace CertCutTriplePenaltyParity

/-- Each summand (n - 1) * (n - 2) over ℕ is even. -/
theorem two_dvd_sub_one_mul_sub_two (n : ℕ) : 2 ∣ (n - 1) * (n - 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have e : (m + 2 - 1) * (m + 2 - 2) = m * (m + 1) := by
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, Nat.mul_comm]
    rw [e]; exact (Nat.even_mul_succ_self m).two_dvd

/-- A summand is zero iff n ≤ 2. -/
theorem sub_one_mul_sub_two_eq_zero_iff (n : ℕ) : (n - 1) * (n - 2) = 0 ↔ n ≤ 2 := by
  constructor
  · intro h; rcases Nat.mul_eq_zero.mp h with h | h <;> omega
  · intro h; interval_cases n <;> simp

/-- The double-sum penalty of the key-case rows is always even: its `t%2 = 0` hypothesis is free. -/
theorem penalty_mod_two {a b : ℕ} (n : Fin a → Fin b → ℕ) :
    (∑ i, ∑ j, (n i j - 1) * (n i j - 2)) % 2 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => two_dvd_sub_one_mul_sub_two _

/-- The penalty vanishes iff every multiplicity is at most 2. -/
theorem penalty_eq_zero_iff {a b : ℕ} (n : Fin a → Fin b → ℕ) :
    (∑ i, ∑ j, (n i j - 1) * (n i j - 2)) = 0 ↔ ∀ i j, n i j ≤ 2 := by
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), Finset.mem_univ, true_implies,
    sub_one_mul_sub_two_eq_zero_iff]

/-- Break test: n = 3 gives the smallest nonzero summand 2; n = 4 gives 6. -/
example : (3 - 1) * (3 - 2) = 2 ∧ (4 - 1) * (4 - 2) = 6 := by decide

end CertCutTriplePenaltyParity

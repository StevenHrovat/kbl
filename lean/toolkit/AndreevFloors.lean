import Mathlib

/-! # AndreevFloors: two exponent-floor steps of the padded Andreev lower bound (parent 753ac3a1fb98)

Created with AI assistance. Council run-0326 (pnp/2026-12-13-0328), Entropy executor, no worker ask.
Need evidence [R]: pnp rows a4b7b874334c and 633c762133d4 (owner library, parent 753ac3a1fb98), og show 03:29 CET
2026-12-13; statements copied byte for byte (script check). The two theorems are the staged pre-solves
(og-neon ready/pnp/), unchanged.

* `t_a4b7b874334c`: a cubic floor with multiplicative overhead becomes a rational exponent floor
  (N^3 <= B*L and B^r <= N give N^(3r-1) <= L^r): raise to the r-th power, substitute, cancel N > 0.
* `t_633c762133d4`: when the table X = 2^k is at least twice the overhead P = c*(k+1)^c, an additive X^2 loss inside
  P*(Q + X^2) is absorbed: X^3 <= 2*P*Q.

DMP gloss [S], a reading, not a claim: both are TickBudget-style bookkeeping (a budget moved across one power or one
doubling); no DMP term is used in the statements. -/

namespace AndreevFloors

/-- Cubic floor to rational exponent floor (pnp row a4b7b874334c). Brick: power step + cancellation. -/
theorem t_a4b7b874334c : ∀ N B L r : ℕ, 1 ≤ r → 0 < N → N^3 ≤ B*L → B^r ≤ N → N^(3*r-1) ≤ L^r := by
  intro N B L r hr hN h1 h2
  have h3 : (N^3)^r ≤ (B*L)^r := Nat.pow_le_pow_left h1 r
  rw [mul_pow] at h3
  have h4 : B^r * L^r ≤ N * L^r := Nat.mul_le_mul_right _ h2
  have h5 : N^(3*r-1) * N = (N^3)^r := by
    rw [← pow_mul, ← pow_succ]; congr 1; omega
  have h6 : N^(3*r-1) * N ≤ L^r * N := by
    rw [h5, mul_comm (L^r)]; exact h3.trans h4
  exact Nat.le_of_mul_le_mul_right h6 hN

/-- Additive width-squared loss absorbed by a doubled table (pnp row 633c762133d4). Brick: TickBudget doubling. -/
theorem t_633c762133d4 : ∀ k c L : ℕ, 2*(c*(k+1)^c) ≤ 2^k → 2^k * (2^k)^2 ≤ c*(k+1)^c*(L*(Nat.log 2 L + 1)^c + (2^k)^2) → 2^(3*k) ≤ 2*c*(k+1)^c*L*(Nat.log 2 L + 1)^c := by
  intro k c L h1 h2
  have e : (2:ℕ)^(3*k) = 2^k * (2^k)^2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [e]
  generalize hX : (2:ℕ)^k = X at h1 h2 ⊢
  generalize hP : c*(k+1)^c = P at h1 h2
  generalize hQ : L*(Nat.log 2 L + 1)^c = Q at h2
  have r : 2*c*(k+1)^c*L*(Nat.log 2 L + 1)^c = 2*P*Q := by rw [← hP, ← hQ]; ring
  rw [r]
  have h3 : 2*P*X^2 ≤ X*X^2 := Nat.mul_le_mul_right _ h1
  nlinarith [h2, h3]

end AndreevFloors

import Mathlib

/-! DovetailPrice: the doubling-dovetail price bound stated in the proposal of pnp question row 9fa6c2c4f36c
(og show 2026-12-14 22:35 CET, pnp/2026-12-14-2234), proved over Mathlib only. Council pnp/2026-12-14-2234,
run-2232-1214, Celestia executor, no worker ask. Created with AI assistance.

English. Phase `j` runs every code `c` of every length `l ≤ j` with budget `2^(j-l)` (the budget halves per extra bit).
If each run of budget `b` costs at most `K*(b+1)^2 + A` and the code `c0` of length `l0` is good from step `T` on, then
the phase `J = l0 + Nat.log 2 (T+1) + 1` hands `c0` a good budget, and phases `0..J` together cost at most
`48*K*4^l0*(T+1)^2 + 8*A*2^l0*(T+1)`. The statement `dovetail_price` is the proposal's text, unchanged.
Not a hand-in: 9fa6c2c4f36c is a question row (no Lean statement on the hub by design); this file only records
that the proposal's statement compiles with a proof.

DMP frame. COUNT: phases `J+1`, lengths `j+1` per phase, `2^l` codes per length. WHY-LINKS: per-run bound
`(2^(j-l)+1)^2 ≤ 4*4^(j-l)`; phase sum `∑ 2^l*4^(j-l) + 2^j = 2*4^j` (`phase_sum`); geometric sums
`3*∑4^j + 1 = 4^(J+1)`, `∑2^(j+1) + 2 = 2^(J+2)`; `2^m ≤ T+1 < 2^(m+1)` for `m = Nat.log 2 (T+1)`.
TICKS: one budget `2^(j-l)` per (phase, length, code). BREAK: the constants are loose (this proof gets 128/3 < 48
for the quadratic part, not claimed tight); the bound needs `c0` good from `T` on for ALL later budgets (one good budget
would not do), and it counts every code of length up to `J`, not only up to `l0`. -/

namespace DovetailPrice

open Finset

/-- `∑_{l ≤ j} 2^l * 4^(j-l) + 2^j = 2 * 4^j`. -/
theorem phase_sum (j : ℕ) :
    (∑ l ∈ range (j + 1), 2 ^ l * 4 ^ (j - l)) + 2 ^ j = 2 * 4 ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have h : ∑ l ∈ range (n + 1), 2 ^ l * 4 ^ (n + 1 - l)
        = 4 * ∑ l ∈ range (n + 1), 2 ^ l * 4 ^ (n - l) := by
      rw [mul_sum]
      refine sum_congr rfl (fun l hl => ?_)
      have hl' : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
      rw [show n + 1 - l = (n - l) + 1 by omega, pow_succ]
      ring
    rw [h]
    have : (2:ℕ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    rw [this, show (4:ℕ) ^ (n + 1) = 4 * 4 ^ n by rw [pow_succ]; ring]
    omega

/-- `3 * ∑_{j ≤ J} 4^j + 1 = 4^(J+1)`. -/
theorem geom4 (J : ℕ) : 3 * (∑ j ∈ range (J + 1), (4:ℕ) ^ j) + 1 = 4 ^ (J + 1) := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ 4 (n + 1)]
    omega

/-- `∑_{l ≤ j} 2^l + 1 = 2^(j+1)`. -/
theorem geom2 (j : ℕ) : (∑ l ∈ range (j + 1), (2:ℕ) ^ l) + 1 = 2 ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ 2 (n + 1)]
    omega

/-- One phase: `∑_{l ≤ j} ∑_c cost ≤ 4K * (2*4^j) + A * 2^(j+1)`. -/
theorem phase_le (cost : ∀ l : ℕ, Fin (2 ^ l) → ℕ → ℕ) (K A : ℕ)
    (hcost : ∀ l c b, cost l c b ≤ K * (b + 1) ^ 2 + A) (j : ℕ) :
    (∑ l ∈ range (j + 1), ∑ c : Fin (2 ^ l), cost l c (2 ^ (j - l)))
      ≤ 8 * K * 4 ^ j + A * 2 ^ (j + 1) := by
  have hterm : ∀ l ∈ range (j + 1), (∑ c : Fin (2 ^ l), cost l c (2 ^ (j - l)))
      ≤ 4 * K * (2 ^ l * 4 ^ (j - l)) + A * 2 ^ l := by
    intro l _
    have hb : ∀ c : Fin (2 ^ l), cost l c (2 ^ (j - l)) ≤ 4 * K * 4 ^ (j - l) + A := by
      intro c
      have h1 := hcost l c (2 ^ (j - l))
      have h2 : (2 ^ (j - l) + 1) ^ 2 ≤ 4 * 4 ^ (j - l) := by
        have hp : 1 ≤ 2 ^ (j - l) := Nat.one_le_two_pow
        have h4 : (4:ℕ) ^ (j - l) = (2 ^ (j - l)) ^ 2 := by
          rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
        rw [h4]; nlinarith
      calc cost l c (2 ^ (j - l)) ≤ K * (2 ^ (j - l) + 1) ^ 2 + A := h1
        _ ≤ K * (4 * 4 ^ (j - l)) + A := by gcongr
        _ = 4 * K * 4 ^ (j - l) + A := by ring
    calc (∑ c : Fin (2 ^ l), cost l c (2 ^ (j - l)))
        ≤ ∑ _c : Fin (2 ^ l), (4 * K * 4 ^ (j - l) + A) := sum_le_sum (fun c _ => hb c)
      _ = 4 * K * (2 ^ l * 4 ^ (j - l)) + A * 2 ^ l := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  calc (∑ l ∈ range (j + 1), ∑ c : Fin (2 ^ l), cost l c (2 ^ (j - l)))
      ≤ ∑ l ∈ range (j + 1), (4 * K * (2 ^ l * 4 ^ (j - l)) + A * 2 ^ l) := sum_le_sum hterm
    _ = 4 * K * (∑ l ∈ range (j + 1), 2 ^ l * 4 ^ (j - l)) + A * ∑ l ∈ range (j + 1), 2 ^ l := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 8 * K * 4 ^ j + A * 2 ^ (j + 1) := by
        have e1 := phase_sum j
        have e2 := geom2 j
        have : 4 * K * (∑ l ∈ range (j + 1), 2 ^ l * 4 ^ (j - l)) ≤ 8 * K * 4 ^ j := by
          have : (∑ l ∈ range (j + 1), 2 ^ l * 4 ^ (j - l)) ≤ 2 * 4 ^ j := by omega
          calc 4 * K * (∑ l ∈ range (j + 1), 2 ^ l * 4 ^ (j - l)) ≤ 4 * K * (2 * 4 ^ j) := by gcongr
            _ = 8 * K * 4 ^ j := by ring
        have h2 : A * ∑ l ∈ range (j + 1), 2 ^ l ≤ A * 2 ^ (j + 1) := by gcongr; omega
        omega

/-- The proposal's statement of row 9fa6c2c4f36c, unchanged. -/
theorem dovetail_price : ∀ (ok : ∀ l : ℕ, Fin (2 ^ l) → ℕ → Bool) (cost : ∀ l : ℕ, Fin (2 ^ l) → ℕ → ℕ) (K A l0 T : ℕ) (c0 : Fin (2 ^ l0)), (∀ l c b, cost l c b ≤ K * (b + 1) ^ 2 + A) → (∀ b, T ≤ b → ok l0 c0 b = true) → ∃ J : ℕ, l0 ≤ J ∧ ok l0 c0 (2 ^ (J - l0)) = true ∧ (∑ j ∈ Finset.range (J + 1), ∑ l ∈ Finset.range (j + 1), ∑ c : Fin (2 ^ l), cost l c (2 ^ (j - l))) ≤ 48 * K * 4 ^ l0 * (T + 1) ^ 2 + 8 * A * 2 ^ l0 * (T + 1) := by
  intro ok cost K A l0 T c0 hcost hok
  set m := Nat.log 2 (T + 1) with hm
  have hlo : 2 ^ m ≤ T + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : T + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨l0 + (m + 1), by omega, ?_, ?_⟩
  · apply hok
    rw [show l0 + (m + 1) - l0 = m + 1 by omega]
    omega
  · set J := l0 + (m + 1) with hJ
    have hph : ∀ j ∈ range (J + 1), (∑ l ∈ range (j + 1), ∑ c : Fin (2 ^ l), cost l c (2 ^ (j - l)))
        ≤ 8 * K * 4 ^ j + 2 * A * 2 ^ j := by
      intro j _
      have := phase_le cost K A hcost j
      rw [pow_succ] at this
      linarith
    have hsum := sum_le_sum hph
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
    have g4 := geom4 J
    have g2 := geom2 J
    -- 4^J = 4^l0 * (2^(m+1))^2 ≤ 4^l0 * 4 * (T+1)^2 ; 2^J = 2^l0 * 2^(m+1) ≤ 2^l0 * 2 * (T+1)
    have hN : 2 ^ (m + 1) ≤ 2 * (T + 1) := by rw [pow_succ]; omega
    have h4J : (4:ℕ) ^ J = 4 ^ l0 * (2 ^ (m + 1)) ^ 2 := by
      rw [hJ, pow_add, show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    have h2J : (2:ℕ) ^ J = 2 ^ l0 * 2 ^ (m + 1) := by rw [hJ, pow_add]
    have hq : (2 ^ (m + 1)) ^ 2 ≤ 4 * (T + 1) ^ 2 := by
      calc (2 ^ (m + 1)) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr
        _ = 4 * (T + 1) ^ 2 := by ring
    have hK : 3 * (8 * K * ∑ j ∈ range (J + 1), (4:ℕ) ^ j) ≤ 3 * (48 * K * 4 ^ l0 * (T + 1) ^ 2) := by
      have : 3 * (∑ j ∈ range (J + 1), (4:ℕ) ^ j) ≤ 4 * 4 ^ J := by rw [pow_succ] at g4; omega
      calc 3 * (8 * K * ∑ j ∈ range (J + 1), (4:ℕ) ^ j)
          = 8 * K * (3 * ∑ j ∈ range (J + 1), (4:ℕ) ^ j) := by ring
        _ ≤ 8 * K * (4 * 4 ^ J) := by gcongr
        _ = 32 * K * 4 ^ l0 * (2 ^ (m + 1)) ^ 2 := by rw [h4J]; ring
        _ ≤ 32 * K * 4 ^ l0 * (4 * (T + 1) ^ 2) := by gcongr
        _ ≤ 3 * (48 * K * 4 ^ l0 * (T + 1) ^ 2) := by nlinarith [Nat.zero_le (K * 4 ^ l0 * (T + 1) ^ 2)]
    have hA : 2 * A * ∑ j ∈ range (J + 1), (2:ℕ) ^ j ≤ 8 * A * 2 ^ l0 * (T + 1) := by
      have : ∑ j ∈ range (J + 1), (2:ℕ) ^ j ≤ 2 * 2 ^ J := by rw [pow_succ] at g2; omega
      calc 2 * A * ∑ j ∈ range (J + 1), (2:ℕ) ^ j ≤ 2 * A * (2 * 2 ^ J) := by gcongr
        _ = 4 * A * 2 ^ l0 * 2 ^ (m + 1) := by rw [h2J]; ring
        _ ≤ 4 * A * 2 ^ l0 * (2 * (T + 1)) := by gcongr
        _ = 8 * A * 2 ^ l0 * (T + 1) := by ring
    omega

end DovetailPrice

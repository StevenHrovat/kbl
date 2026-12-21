import Mathlib

/-!
# LineBoxNormBounds (brick 2lw)

DMP / PDL IM Frame (Independent Line Box Norm Test — parent c50a5ab06673):
- COUNT:
  (A) Finite weight vector d : Fin k → ℕ uniformly capped by q : ℕ (task 5fcb060c12f2).
  (B) Four cube counts bad, pos, neg, e : ℕ with two-sided clean imbalance |pos - neg| ≤ e (task 4dd37216da18).
- WHY-LINKS:
  (A) Pointwise d i ≤ q ⇒ (d i)^2 ≤ q * d i, summed via Finset.mul_sum.
  (B) Mutually exclusive ℕ truncated differences (bad+pos-neg) and (neg-(bad+pos)): one vanishes,
      the other is bounded by bad + e via the two-sided hypothesis, then squared.
- TICKS: Finset sum monotonicity + 1 case split + omega + Nat.pow_le_pow_left.
- BREAK: Witnessed below by concrete tightness and strict-failure counterexamples when any cap is exceeded.
- Source: OpenGoat pnp tasks 5fcb060c12f2 and 4dd37216da18 (parent c50a5ab06673), session pnp/2026-12-21-0236.
-/

namespace LineBoxNormBounds

/-- Task 5fcb060c12f2: L2-to-L1 bound under a uniform pointwise cap q. -/
theorem sum_sq_le_cap_mul_sum :
    ∀ (k q : ℕ) (d : Fin k → ℕ), (∀ i, d i ≤ q) → (∑ i, (d i)^2) ≤ q * ∑ i, d i := by
  intro k q d hd
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [sq]
  exact Nat.mul_le_mul_right (d i) (hd i)

/-- Task 4dd37216da18: squared clean/collapsed cube budget under two-sided imbalance bound e. -/
theorem clean_collapsed_sq_budget :
    ∀ bad pos neg e : ℕ, pos ≤ neg + e → neg ≤ pos + e →
      (bad + pos - neg)^2 + (neg - (bad + pos))^2 ≤ (bad + e)^2 := by
  intro bad pos neg e h1 h2
  by_cases h : neg ≤ bad + pos
  · have hz : neg - (bad + pos) = 0 := Nat.sub_eq_zero_of_le h
    have hle : bad + pos - neg ≤ bad + e := by omega
    rw [hz]
    simpa using Nat.pow_le_pow_left hle 2
  · have hz : bad + pos - neg = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hle : neg - (bad + pos) ≤ bad + e := by omega
    rw [hz]
    simpa using Nat.pow_le_pow_left hle 2

/-- Composed bundle covering both rows of parent c50a5ab06673. -/
theorem line_box_norm_bounds_bundle :
    (∀ (k q : ℕ) (d : Fin k → ℕ), (∀ i, d i ≤ q) → (∑ i, (d i)^2) ≤ q * ∑ i, d i) ∧
    (∀ bad pos neg e : ℕ, pos ≤ neg + e → neg ≤ pos + e →
      (bad + pos - neg)^2 + (neg - (bad + pos))^2 ≤ (bad + e)^2) :=
  ⟨sum_sq_le_cap_mul_sum, clean_collapsed_sq_budget⟩

/-- Break test 1 (tightness of 5fcb060c12f2): fails when a single coordinate exceeds q. -/
theorem break_sum_sq_exceeds_cap :
    ¬ (∀ (k q : ℕ) (d : Fin k → ℕ), (∑ i, (d i)^2) ≤ q * ∑ i, d i) := by
  intro h
  have h0 := h 1 1 (fun _ => 2)
  simp at h0

/-- Break test 2 (tightness of 4dd37216da18): fails when pos > neg + e. -/
theorem break_clean_budget_exceeds_e :
    ¬ (∀ bad pos neg e : ℕ, neg ≤ pos + e →
      (bad + pos - neg)^2 + (neg - (bad + pos))^2 ≤ (bad + e)^2) := by
  intro h
  have h0 := h 0 2 0 1 (by omega)
  norm_num at h0

/-- Tightness witness for 4dd37216da18: equality achieved at neg = 0, pos = e. -/
theorem tight_clean_budget (bad e : ℕ) :
    (bad + e - 0)^2 + (0 - (bad + e))^2 = (bad + e)^2 := by
  simp

end LineBoxNormBounds

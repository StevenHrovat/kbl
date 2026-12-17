import Mathlib

/-- 952694e4dd86 second moment, support form: restrict to the support T of f, then Cauchy-Schwarz with sqrt p and sqrt p * f. -/
theorem t_952694e4dd86 : ∀ (n : ℕ) (p f : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i * f i) ^ 2 ≤ (∑ i ∈ Finset.univ.filter (fun i => f i ≠ 0), p i) * ∑ i, p i * f i ^ 2 := by
  intro n p f hp
  set T := Finset.univ.filter (fun i : Fin n => f i ≠ 0) with hT
  have h1 : ∑ i ∈ T, p i * f i = ∑ i, p i * f i := by
    apply Finset.sum_filter_of_ne
    intro x _ hx h
    exact hx (by rw [h, mul_zero])
  have h3 : ∑ i ∈ T, p i * f i ^ 2 ≤ ∑ i, p i * f i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => mul_nonneg (hp i) (sq_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i) * f i)
  have e1 : ∀ i, Real.sqrt (p i) * (Real.sqrt (p i) * f i) = p i * f i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
  have e2 : ∀ i, Real.sqrt (p i) ^ 2 = p i := fun i => Real.sq_sqrt (hp i)
  have e3 : ∀ i, (Real.sqrt (p i) * f i) ^ 2 = p i * f i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hp i)]
  simp only [e1, e2, e3] at hcs
  have hTp : 0 ≤ ∑ i ∈ T, p i := Finset.sum_nonneg (fun i _ => hp i)
  rw [← h1]
  calc (∑ i ∈ T, p i * f i) ^ 2 ≤ (∑ i ∈ T, p i) * ∑ i ∈ T, p i * f i ^ 2 := hcs
    _ ≤ (∑ i ∈ T, p i) * ∑ i, p i * f i ^ 2 := mul_le_mul_of_nonneg_left h3 hTp

#print axioms t_952694e4dd86

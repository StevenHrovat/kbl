import Mathlib

/-- 8bdc4d651345 Bonferroni, second order: swap to a pointwise sum over i. With J the indices j with i in E j and j0 its least element,
the pairs (j0, j2), j2 in J, j2 > j0, already number J.card - 1, so each i in the union contributes at most p i. -/
theorem t_8bdc4d651345 : ∀ (n m : ℕ) (p : Fin n → ℚ) (E : Fin m → Finset (Fin n)), (∀ i, 0 ≤ p i) → (∑ j : Fin m, ∑ i ∈ E j, p i) - (∑ j : Fin m, ∑ j2 ∈ (Finset.univ : Finset (Fin m)).filter (fun j2 ↦ j < j2), ∑ i ∈ E j ∩ E j2, p i) ≤ ∑ i ∈ Finset.univ.biUnion E, p i := by
  intro n m p E hp
  classical
  set c : Fin n → ℚ := fun i => ∑ j : Fin m, if i ∈ E j then (1:ℚ) else 0 with hc
  set q : Fin n → ℚ := fun i => ∑ j : Fin m, ∑ j2 ∈ (Finset.univ : Finset (Fin m)).filter (fun j2 ↦ j < j2),
    if i ∈ E j ∩ E j2 then (1:ℚ) else 0 with hq
  have hA : ∑ j : Fin m, ∑ i ∈ E j, p i = ∑ i, p i * c i := by
    simp only [hc, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  have hB : ∑ j : Fin m, ∑ j2 ∈ (Finset.univ : Finset (Fin m)).filter (fun j2 ↦ j < j2), ∑ i ∈ E j ∩ E j2, p i
      = ∑ i, p i * q i := by
    simp only [hq, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j2 _ => ?_)
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  have hU : ∑ i ∈ Finset.univ.biUnion E, p i = ∑ i, if i ∈ Finset.univ.biUnion E then p i else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  have hq0 : ∀ i, 0 ≤ q i := fun i =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have key : ∀ i, p i * c i - p i * q i ≤ if i ∈ Finset.univ.biUnion E then p i else 0 := by
    intro i
    set J := (Finset.univ : Finset (Fin m)).filter (fun j => i ∈ E j) with hJ
    have hcJ : c i = (J.card : ℚ) := by simp only [hc, hJ]; rw [Finset.sum_boole]
    by_cases hJne : J.Nonempty
    · have hmem : i ∈ Finset.univ.biUnion E := by
        obtain ⟨j, hj⟩ := hJne
        simp only [hJ, Finset.mem_filter] at hj
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj.2⟩
      rw [if_pos hmem]
      set j0 := J.min' hJne with hj0
      have hj0J : j0 ∈ J := Finset.min'_mem J hJne
      have hj0E : i ∈ E j0 := (Finset.mem_filter.mp hj0J).2
      have hterm : (∑ j2 ∈ (Finset.univ : Finset (Fin m)).filter (fun j2 ↦ j0 < j2),
          if i ∈ E j0 ∩ E j2 then (1:ℚ) else 0) = ((J.erase j0).card : ℚ) := by
        rw [Finset.sum_boole]
        congr 2
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_erase, hJ]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨ne_of_gt h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨lt_of_le_of_ne (Finset.min'_le J x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)) (Ne.symm h1), hj0E, h2⟩
      have hle : ((J.erase j0).card : ℚ) ≤ q i := by
        rw [← hterm, hq]
        exact Finset.single_le_sum (f := fun j => ∑ j2 ∈ (Finset.univ : Finset (Fin m)).filter (fun j2 ↦ j < j2),
          if i ∈ E j ∩ E j2 then (1:ℚ) else 0)
          (fun j _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ j0)
      have hcard : ((J.erase j0).card : ℚ) = (J.card : ℚ) - 1 := by
        rw [Finset.card_erase_of_mem hj0J, Nat.cast_sub (Finset.card_pos.mpr hJne)]; simp
      rw [hcJ]
      have := hp i
      nlinarith
    · have hJe : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJne
      have hc0 : c i = 0 := by rw [hcJ, hJe]; simp
      rw [hc0, mul_zero, zero_sub]
      have h1 : 0 ≤ p i * q i := mul_nonneg (hp i) (hq0 i)
      split_ifs
      · linarith [hp i]
      · linarith
  rw [hA, hB, hU, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i _ => key i)

#print axioms t_8bdc4d651345

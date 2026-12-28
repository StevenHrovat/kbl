import Mathlib

theorem zero_one_rows_card_le_two_pow_rank : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℚ), (∀ i j, M i j = 0 ∨ M i j = 1) → (Finset.univ.image (fun i => M i)).card ≤ 2 ^ M.rank := by
  intro m n M hM
  classical
  let c : Fin n → (Fin m → ℚ) := fun j i => M i j
  have hrange : LinearMap.range M.mulVecLin = Submodule.span ℚ (Set.range c) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : M.mulVecLin x = ∑ j : Fin n, x j • c j := by
        ext i
        simp [Matrix.mulVec, dotProduct, c, mul_comm]
      rw [hx]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, c, Pi.single_apply]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range c)
  have hs_fin : s.Finite := (Set.finite_range c).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  have hcard : Fintype.card s = M.rank := by
    rw [Matrix.rank, hrange, ← hs_span]
    have h := finrank_span_eq_card hs_li
    rw [Subtype.range_coe] at h
    exact h.symm
  let g : Fin m → (s → Bool) := fun i v => decide (v.1 i = 1)
  have hdet : ∀ i₁ i₂ : Fin m, g i₁ = g i₂ → M i₁ = M i₂ := by
    intro i₁ i₂ hg
    let L : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun w => w i₁ - w i₂
        map_add' := fun u v => by simp; ring
        map_smul' := fun a u => by simp; ring }
    have hker : Submodule.span ℚ s ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      intro v hv
      have hgv : decide (v i₁ = 1) = decide (v i₂ = 1) := congr_fun hg ⟨v, hv⟩
      obtain ⟨j, rfl⟩ := hs_sub hv
      have h1 := hM i₁ j
      have h2 := hM i₂ j
      change c j i₁ - c j i₂ = 0
      dsimp only [c] at hgv ⊢
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
    ext j
    have hj : c j ∈ LinearMap.ker L := hker (hs_span.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
    exact sub_eq_zero.mp hj
  let rows : Finset (Fin n → ℚ) := Finset.univ.image (fun i => M i)
  let φ : (Fin n → ℚ) → (s → Bool) := fun r =>
    if h : ∃ i : Fin m, M i = r then g (Classical.choose h) else fun _ => false
  have hφ_inj : Set.InjOn φ rows := by
    intro r₁ hr₁ r₂ hr₂ hEq
    have h₁ : ∃ i, M i = r₁ := by simpa [rows] using hr₁
    have h₂ : ∃ i, M i = r₂ := by simpa [rows] using hr₂
    have hEq' : g (Classical.choose h₁) = g (Classical.choose h₂) := by
      simpa [φ, h₁, h₂] using hEq
    rw [← Classical.choose_spec h₁, ← Classical.choose_spec h₂]
    exact hdet _ _ hEq'
  have hle : rows.card ≤ (Finset.univ : Finset (s → Bool)).card :=
    Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hφ_inj
  simpa [rows, hcard] using hle

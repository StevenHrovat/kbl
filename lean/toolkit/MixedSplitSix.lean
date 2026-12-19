import Mathlib

/-!
# Four-symbol mixed-split lower bound `6 ≤ r + s` over `ℚ` (pnp row `77c43bae8a7f`)

DMP / PDL IM frame:
- COUNT: 16 entries of `Matrix (Fin 4) (Fin 4) ℂ`; rank of `Φ(Y) = Yᵀ - ∑ j : Fin s, D j * Y * (C j)ᵀ`
  is bounded above by `r` via `Fin r → ℂ` factorization, and bounded below by:
  - `16` when `s = 0` (`Φ = transpose`),
  - `6` when `s = 1` (kernel dimension `≤ 10` via `Sym_4 / Skew_4` decomposition of `Z = Zᵀ M`),
  - `4` when `s = 2` (existence of a 2D subspace `W ⊆ ℂ^4` with `dim (D₀ᵀ(W) + D₁ᵀ(W)) ≤ 2`
    over algebraically closed `ℂ`, forcing `U × U ⊆ range Ψ` of dimension `≥ 4`).
- WHY-LINKS: `IsSplit 4 r s A B C D` over `ℚ` casts to `ℂ`, giving `finrank ℂ (range Φ) ≤ r`.
  By swap symmetry `(r, s) ↔ (s, r)`, any counterexample `r + s ≤ 5` reduces to `s ≤ 2`,
  which contradicts `s = 0 → 16 ≤ r`, `s = 1 → 6 ≤ r`, `s = 2 → 4 ≤ r`.
- TICKS: finite-dimensional linear algebra over `ℂ` (no search, no `native_decide`, standard axioms only).
- BREAK: at `q = 3`, `s = 2` only yields `dim U = 3 - 2 = 1`, giving `dim (U × U) = 2 ≤ r`,
  which is consistent with `r = 2, s = 2` (`r + s = 4 = q + 1`); at `q = 4`, `dim U ≥ 4 - 2 = 2`
  gives `dim (U × U) ≥ 4`, strictly beating `q + 1 = 5`.

Extends brick `2iv` (`MixedSplitKernel.lean`). Created with AI assistance.
-/

namespace MixedSplitSix

open Matrix

/-- The mixed-split tensor identity on `Fin 4` over a field `K`. -/
def IsSplit {K : Type*} [Field K] (r s : ℕ)
    (A B : Fin r → Fin 4 → Fin 4 → K)
    (C D : Fin s → Fin 4 → Fin 4 → K) : Prop :=
  ∀ a b c d : Fin 4,
    (∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d) =
      if a = c ∧ b = d then (1 : K) else 0

lemma isSplit_cast_complex {r s : ℕ}
    {A B : Fin r → Fin 4 → Fin 4 → ℚ}
    {C D : Fin s → Fin 4 → Fin 4 → ℚ}
    (h : IsSplit r s A B C D) :
    IsSplit r s
      (fun i a b => (A i a b : ℂ)) (fun i c d => (B i c d : ℂ))
      (fun j b c => (C j b c : ℂ)) (fun j a d => (D j a d : ℂ)) := by
  intro a b c d
  have hq := h a b c d
  have hc := congrArg (Rat.cast (K := ℂ)) hq
  push_cast at hc
  split_ifs at hc ⊢ <;> simpa using hc

lemma swap_split {K : Type*} [Field K] {r s : ℕ}
    {A B : Fin r → Fin 4 → Fin 4 → K}
    {C D : Fin s → Fin 4 → Fin 4 → K}
    (h : IsSplit r s A B C D) :
    IsSplit s r
      (fun j x y => D j y x) C A (fun i x y => B i y x) := by
  intro a b c d
  have e := h b c d a
  have h1 : (∑ j, D j b a * C j c d) = ∑ j, C j c d * D j b a :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hiff : (b = d ∧ c = a) ↔ (a = c ∧ b = d) :=
    ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
  simp only [hiff] at e
  rw [h1, add_comm, e]

/-- The residual operator `Φ(Y) = Yᵀ - ∑ j, D j * Y * (C j)ᵀ` on `4 × 4` complex matrices. -/
noncomputable def residualOp (s : ℕ) (C D : Fin s → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun Y := Y.transpose - ∑ j : Fin s, D j * Y * (C j).transpose
  map_add' Y₁ Y₂ := by
    simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c Y := by
    simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
      RingHom.id_apply, smul_sub]

noncomputable def leftFactor (r : ℕ) (B : Fin r → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] (Fin r → ℂ) where
  toFun Y i := ∑ c : Fin 4, ∑ d : Fin 4, B i c d * Y d c
  map_add' Y₁ Y₂ := by
    ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' k Y := by
    ext i; simp [mul_left_comm, Finset.mul_sum]

noncomputable def rightFactor (r : ℕ) (A : Fin r → Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin r → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun v := ∑ i : Fin r, v i • A i
  map_add' v₁ v₂ := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' k v := by
    simp [smul_smul, Finset.smul_sum]

lemma residualOp_eq_comp {r s : ℕ}
    (A B : Fin r → Matrix (Fin 4) (Fin 4) ℂ)
    (C D : Fin s → Matrix (Fin 4) (Fin 4) ℂ)
    (h : IsSplit r s (fun i => A i) (fun i => B i) (fun j => C j) (fun j => D j)) :
    residualOp s C D = (rightFactor r A).comp (leftFactor r B) := by
  apply LinearMap.ext
  intro Y
  ext a b
  simp only [residualOp, leftFactor, rightFactor, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin s,
      (D j * Y * (C j).transpose) a b =
        ∑ c : Fin 4, ∑ d : Fin 4, (C j b c * D j a d) * Y d c := by
    intro j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  simp_rw [hterm]
  have hY : Y b a = ∑ c : Fin 4, ∑ d : Fin 4,
      (if a = c ∧ b = d then (1 : ℂ) else 0) * Y d c := by
    trans (∑ c : Fin 4, ∑ d : Fin 4, if c = a ∧ d = b then Y d c else 0)
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro d _ hd; simp [hd]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro c _ hc
        refine Finset.sum_eq_zero fun d _ => ?_
        simp [hc]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      by_cases hca : c = a
      · subst hca
        by_cases hdb : d = b
        · subst hdb; simp
        · have hbd : b ≠ d := Ne.symm hdb; simp [hdb, hbd]
      · have hac : a ≠ c := Ne.symm hca; simp [hca, hac]
  have hR : (∑ i : Fin r, (∑ c : Fin 4, ∑ d : Fin 4, B i c d * Y d c) * A i a b) =
      ∑ c : Fin 4, ∑ d : Fin 4, (∑ i : Fin r, A i a b * B i c d) * Y d c := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hS : (∑ j : Fin s, ∑ c : Fin 4, ∑ d : Fin 4, (C j b c * D j a d) * Y d c) =
      ∑ c : Fin 4, ∑ d : Fin 4, (∑ j : Fin s, C j b c * D j a d) * Y d c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
  rw [hY, hR, hS, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← sub_mul, ← h a b c d]
  ring

lemma finrank_range_residualOp_le {r s : ℕ}
    (A B : Fin r → Matrix (Fin 4) (Fin 4) ℂ)
    (C D : Fin s → Matrix (Fin 4) (Fin 4) ℂ)
    (h : IsSplit r s (fun i => A i) (fun i => B i) (fun j => C j) (fun j => D j)) :
    Module.finrank ℂ (LinearMap.range (residualOp s C D)) ≤ r := by
  rw [residualOp_eq_comp A B C D h]
  calc
    Module.finrank ℂ (LinearMap.range ((rightFactor r A).comp (leftFactor r B)))
      ≤ Module.finrank ℂ (LinearMap.range (rightFactor r A)) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    _ ≤ Module.finrank ℂ (Fin r → ℂ) := LinearMap.finrank_range_le _
    _ = r := by simp

lemma finrank_matrix4 : Module.finrank ℂ (Matrix (Fin 4) (Fin 4) ℂ) = 16 := by
  rw [Module.finrank_matrix]
  simp

lemma rank_nullity_residualOp {r s : ℕ}
    (A B : Fin r → Matrix (Fin 4) (Fin 4) ℂ)
    (C D : Fin s → Matrix (Fin 4) (Fin 4) ℂ)
    (h : IsSplit r s (fun i => A i) (fun i => B i) (fun j => C j) (fun j => D j)) :
    16 ≤ r + Module.finrank ℂ (LinearMap.ker (residualOp s C D)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (residualOp s C D)
  rw [finrank_matrix4] at hrn
  have hr := finrank_range_residualOp_le A B C D h
  omega

/-- Case `s = 0`: `16 ≤ r`. -/
lemma case_s0 {r : ℕ}
    (A B : Fin r → Matrix (Fin 4) (Fin 4) ℂ)
    (C D : Fin 0 → Matrix (Fin 4) (Fin 4) ℂ)
    (h : IsSplit r 0 (fun i => A i) (fun i => B i) (fun j => C j) (fun j => D j)) :
    16 ≤ r := by
  have hker : LinearMap.ker (residualOp 0 C D) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro Y hY
    rw [LinearMap.mem_ker] at hY
    simp only [residualOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero] at hY
    exact Matrix.transpose_eq_zero.mp hY
  have h16 := rank_nullity_residualOp A B C D h
  rw [hker, finrank_bot, add_zero] at h16
  exact h16

/-- If a linear map `Ψ` factors through `Φ` as `Ψ = L ∘ Φ`, then `finrank (range Ψ) ≤ finrank (range Φ)`. -/
lemma finrank_range_comp_le {V W U : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (Φ : V →ₗ[ℂ] W) (L : W →ₗ[ℂ] U) :
    Module.finrank ℂ (LinearMap.range (L.comp Φ)) ≤ Module.finrank ℂ (LinearMap.range Φ) := by
  have h1 : LinearMap.range (L.comp Φ) = Submodule.map L (LinearMap.range Φ) :=
    LinearMap.range_comp Φ L
  rw [h1]
  exact Submodule.finrank_map_le L (LinearMap.range Φ)

/-- For any nonzero `w : Fin 4 → ℂ`, the map `Y ↦ Y *ᵥ w` is surjective onto `Fin 4 → ℂ`. -/
lemma mulVec_surjective_of_ne_zero {w : Fin 4 → ℂ} (hw : w ≠ 0) :
    Function.Surjective (fun Y : Matrix (Fin 4) (Fin 4) ℂ => Y *ᵥ w) := by
  have ⟨j₀, hj₀⟩ : ∃ j₀, w j₀ ≠ 0 := Function.ne_iff.mp hw
  intro v
  refine ⟨Matrix.of (fun i j => if j = j₀ then v i / w j₀ else 0), ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, hj₀]

/-- Every `4 × 4` complex matrix has a 2D invariant subspace. -/
lemma exists_two_dim_invariant (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ w₁ w₂ : Fin 4 → ℂ, LinearIndependent ℂ ![w₁, w₂] ∧
      M *ᵥ w₁ ∈ Submodule.span ℂ ({w₁, w₂} : Set (Fin 4 → ℂ)) ∧
      M *ᵥ w₂ ∈ Submodule.span ℂ ({w₁, w₂} : Set (Fin 4 → ℂ)) := by
  let f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := Matrix.toLin' M
  obtain ⟨μ₁, hμ₁⟩ := Module.End.exists_eigenvalue f
  obtain ⟨w₁, hw₁⟩ := hμ₁.exists_hasEigenvector
  have hw₁_ne : w₁ ≠ 0 := hw₁.2
  have hw₁_eq : M *ᵥ w₁ = μ₁ • w₁ := by
    have := hw₁.apply_eq_smul
    simpa [f, Matrix.toLin'_apply] using this
  let S₁ : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ ({w₁} : Set (Fin 4 → ℂ))
  have hS₁_inv : ∀ x ∈ S₁, f x ∈ S₁ := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    refine ⟨c * μ₁, ?_⟩
    simp [f, Matrix.toLin'_apply, hw₁_eq, smul_smul]
  let fq : ((Fin 4 → ℂ) ⧸ S₁) →ₗ[ℂ] ((Fin 4 → ℂ) ⧸ S₁) :=
    Submodule.mapQ S₁ S₁ f (fun x hx => hS₁_inv x hx)
  have hdimS₁ : Module.finrank ℂ S₁ = 1 := finrank_span_singleton hw₁_ne
  have hdimQ : Module.finrank ℂ ((Fin 4 → ℂ) ⧸ S₁) = 3 := by
    have h := Submodule.finrank_quotient_add_finrank S₁
    have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
    omega
  have : Nontrivial ((Fin 4 → ℂ) ⧸ S₁) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨μ₂, hμ₂⟩ := Module.End.exists_eigenvalue fq
  obtain ⟨q₂, hq₂⟩ := hμ₂.exists_hasEigenvector
  have hq₂_ne : q₂ ≠ 0 := hq₂.2
  obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective S₁ q₂
  have hw₂_not_mem : w₂ ∉ S₁ := by
    intro hmem
    exact hq₂_ne ((Submodule.Quotient.mk_eq_zero S₁).mpr hmem)
  have hw₂_ne : w₂ ≠ 0 := fun h0 => hw₂_not_mem (h0 ▸ S₁.zero_mem)
  have hli : LinearIndependent ℂ ![w₁, w₂] := by
    rw [linearIndependent_fin2]
    refine ⟨hw₂_ne, fun c hc => ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc0 : c ≠ 0 := by
      intro h0; subst h0; simp at hc; exact hw₁_ne hc.symm
    apply hw₂_not_mem
    rw [Submodule.mem_span_singleton]
    refine ⟨c⁻¹, ?_⟩
    rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hw₂_eig : M *ᵥ w₂ - μ₂ • w₂ ∈ S₁ := by
    have heq : fq (Submodule.Quotient.mk w₂) = μ₂ • Submodule.Quotient.mk w₂ :=
      hq₂.apply_eq_smul
    have heq2 : Submodule.Quotient.mk (p := S₁) (M *ᵥ w₂ - μ₂ • w₂) = 0 := by
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero]
      simpa [fq, f, Matrix.toLin'_apply] using heq
    exact (Submodule.Quotient.mk_eq_zero S₁).mp heq2
  rw [Submodule.mem_span_singleton] at hw₂_eig
  obtain ⟨c, hc⟩ := hw₂_eig
  refine ⟨w₁, w₂, hli, ?_, ?_⟩
  · rw [hw₁_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · have hMw₂ : M *ᵥ w₂ = c • w₁ + μ₂ • w₂ := by
      have := congrArg (· + μ₂ • w₂) hc.symm
      simpa using this
    rw [hMw₂]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma finrank_span_pair_le_two (u v : Fin 4 → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ ({u, v} : Set (Fin 4 → ℂ))) ≤ 2 := by
  have h := finrank_span_le_card (R := ℂ) ({u, v} : Set (Fin 4 → ℂ))
  have hle : ({u, v} : Finset (Fin 4 → ℂ)).card ≤ 2 :=
    le_trans (Finset.card_insert_le u {v}) (by simp)
  exact le_trans h (by simpa using hle)

/-- Existence of a 2D subspace `W ⊆ ℂ^4` with `dim (A(W) + B(W)) ≤ 2`, or a common nonzero kernel vector. -/
lemma exists_common_ker_or_two_dim (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    (∃ w : Fin 4 → ℂ, w ≠ 0 ∧ A *ᵥ w = 0 ∧ B *ᵥ w = 0) ∨
    (∃ w₁ w₂ : Fin 4 → ℂ, LinearIndependent ℂ ![w₁, w₂] ∧
      Module.finrank ℂ (Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂, B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ))) ≤ 2) := by
  by_cases hA : IsUnit A.det
  · right
    obtain ⟨w₁, w₂, hli, h1, h2⟩ := exists_two_dim_invariant (A⁻¹ * B)
    refine ⟨w₁, w₂, hli, ?_⟩
    have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
    have hBw₁ : B *ᵥ w₁ ∈ Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂} : Set (Fin 4 → ℂ)) := by
      have hB : B *ᵥ w₁ = A *ᵥ ((A⁻¹ * B) *ᵥ w₁) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAinv, Matrix.one_mul]
      rw [hB]
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h1
      rw [← hab, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hBw₂ : B *ᵥ w₂ ∈ Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂} : Set (Fin 4 → ℂ)) := by
      have hB : B *ᵥ w₂ = A *ᵥ ((A⁻¹ * B) *ᵥ w₂) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAinv, Matrix.one_mul]
      rw [hB]
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h2
      rw [← hab, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hle : Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂, B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ)) ≤
        Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂} : Set (Fin 4 → ℂ)) := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact hBw₁
      · exact hBw₂
    calc
      Module.finrank ℂ (Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂, B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ)))
        ≤ Module.finrank ℂ (Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂} : Set (Fin 4 → ℂ))) :=
          Submodule.finrank_mono hle
      _ ≤ 2 := finrank_span_pair_le_two _ _
  · by_cases hB : IsUnit B.det
    · right
      obtain ⟨w₁, w₂, hli, h1, h2⟩ := exists_two_dim_invariant (B⁻¹ * A)
      refine ⟨w₁, w₂, hli, ?_⟩
      have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
      have hAw₁ : A *ᵥ w₁ ∈ Submodule.span ℂ ({B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ)) := by
        have hA' : A *ᵥ w₁ = B *ᵥ ((B⁻¹ * A) *ᵥ w₁) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBinv, Matrix.one_mul]
        rw [hA']
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h1
        rw [← hab, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hAw₂ : A *ᵥ w₂ ∈ Submodule.span ℂ ({B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ)) := by
        have hA' : A *ᵥ w₂ = B *ᵥ ((B⁻¹ * A) *ᵥ w₂) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBinv, Matrix.one_mul]
        rw [hA']
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h2
        rw [← hab, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hle : Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂, B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ)) ≤
          Submodule.span ℂ ({B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ)) := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl | rfl | rfl)
        · exact hAw₁
        · exact hAw₂
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      calc
        Module.finrank ℂ (Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂, B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ)))
          ≤ Module.finrank ℂ (Submodule.span ℂ ({B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ))) :=
            Submodule.finrank_mono hle
        _ ≤ 2 := finrank_span_pair_le_two _ _
    · have hA0 : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hA
      have hB0 : B.det = 0 := by simpa [isUnit_iff_ne_zero] using hB
      obtain ⟨w₁, hw₁_ne, hAw₁⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA0
      obtain ⟨w₂, hw₂_ne, hBw₂⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB0
      by_cases hli : LinearIndependent ℂ ![w₁, w₂]
      · right
        refine ⟨w₁, w₂, hli, ?_⟩
        have hle : Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂, B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ)) ≤
            Submodule.span ℂ ({A *ᵥ w₂, B *ᵥ w₁} : Set (Fin 4 → ℂ)) := by
          rw [Submodule.span_le]
          rintro x (rfl | rfl | rfl | rfl)
          · rw [hAw₁]; exact Submodule.zero_mem _
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · rw [hBw₂]; exact Submodule.zero_mem _
        calc
          Module.finrank ℂ (Submodule.span ℂ ({A *ᵥ w₁, A *ᵥ w₂, B *ᵥ w₁, B *ᵥ w₂} : Set (Fin 4 → ℂ)))
            ≤ Module.finrank ℂ (Submodule.span ℂ ({A *ᵥ w₂, B *ᵥ w₁} : Set (Fin 4 → ℂ))) :=
              Submodule.finrank_mono hle
          _ ≤ 2 := finrank_span_pair_le_two _ _
      · left
        rw [linearIndependent_fin2] at hli
        push Not at hli
        obtain ⟨c, hc⟩ := hli hw₂_ne
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        refine ⟨w₁, hw₁_ne, hAw₁, ?_⟩
        rw [← hc, Matrix.mulVec_smul, hBw₂, smul_zero]

/-- Dual vectors `α₁, α₂` biorthogonal to linearly independent `w₁, w₂ : Fin 4 → ℂ`. -/
lemma exists_dual_pair {w₁ w₂ : Fin 4 → ℂ} (hli : LinearIndependent ℂ ![w₁, w₂]) :
    ∃ α₁ α₂ : Fin 4 → ℂ,
      α₁ ⬝ᵥ w₁ = 1 ∧ α₁ ⬝ᵥ w₂ = 0 ∧ α₂ ⬝ᵥ w₁ = 0 ∧ α₂ ⬝ᵥ w₂ = 1 := by
  let M : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of (fun i j => ![w₁, w₂] i j)
  let eval : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.toLin' M
  have hinj : Function.Injective (Matrix.toLin' M.transpose) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hsum : ∑ j : Fin 2, v j • ![w₁, w₂] j = 0 := by
      ext i
      have := congrFun hv i
      simpa [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Function.swap, mul_comm] using this
    have h0 := (Fintype.linearIndependent_iff.mp hli) v hsum
    ext j; exact h0 j
  have hrank_t : Module.finrank ℂ (LinearMap.range (Matrix.toLin' M.transpose)) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  have hrank_eq : Module.finrank ℂ (LinearMap.range eval) = 2 := by
    have h1 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) = M.rank := rfl
    have h2 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' M.transpose)) = M.transpose.rank := rfl
    change Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) = 2
    rw [h1, ← Matrix.rank_transpose, ← h2, hrank_t]
  have hsurj : Function.Surjective eval := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
    omega
  obtain ⟨α₁, hα₁⟩ := hsurj ![1, 0]
  obtain ⟨α₂, hα₂⟩ := hsurj ![0, 1]
  have heval_eq : ∀ α i, eval α i = α ⬝ᵥ ![w₁, w₂] i := by
    intro α i
    simp [eval, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨α₁, α₂, ?_, ?_, ?_, ?_⟩
  · simpa [heval_eq] using congrFun hα₁ 0
  · simpa [heval_eq] using congrFun hα₁ 1
  · simpa [heval_eq] using congrFun hα₂ 0
  · simpa [heval_eq] using congrFun hα₂ 1

/-- Case `s = 2`: `4 ≤ finrank ℂ (range (residualOp 2 C D))`, hence `4 ≤ r`. -/
lemma case_s2 {r : ℕ}
    (A B : Fin r → Matrix (Fin 4) (Fin 4) ℂ)
    (C D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (h : IsSplit r 2 (fun i => A i) (fun i => B i) (fun j => C j) (fun j => D j)) :
    4 ≤ r := by
  have hr : Module.finrank ℂ (LinearMap.range (residualOp 2 C D)) ≤ r :=
    finrank_range_residualOp_le A B C D h
  suffices h4 : 4 ≤ Module.finrank ℂ (LinearMap.range (residualOp 2 C D)) by omega
  rcases exists_common_ker_or_two_dim (D 0).transpose (D 1).transpose with
    ⟨w, hw_ne, h0, h1⟩ | ⟨w₁, w₂, hli, hdimS⟩
  · let L : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun Z => Z.transpose *ᵥ w
        map_add' := fun X Y => by simp [Matrix.transpose_add, Matrix.add_mulVec]
        map_smul' := fun c X => by simp [Matrix.transpose_smul, Matrix.smul_mulVec] }
    have hcomp : ∀ Y, L (residualOp 2 C D Y) = Y *ᵥ w := by
      intro Y
      simp only [L, residualOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
        Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      rw [h0, h1]
      simp
    have hsurj : Function.Surjective (L.comp (residualOp 2 C D)) := by
      intro v
      obtain ⟨Y, hY⟩ := mulVec_surjective_of_ne_zero hw_ne v
      exact ⟨Y, by simpa [hcomp] using hY⟩
    have htop : LinearMap.range (L.comp (residualOp 2 C D)) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    have hle := finrank_range_comp_le (residualOp 2 C D) L
    rw [htop, finrank_top] at hle
    simpa using hle
  · let S : Submodule ℂ (Fin 4 → ℂ) :=
      Submodule.span ℂ ({(D 0).transpose *ᵥ w₁, (D 0).transpose *ᵥ w₂,
        (D 1).transpose *ᵥ w₁, (D 1).transpose *ᵥ w₂} : Set (Fin 4 → ℂ))
    have hdimS' : Module.finrank ℂ S ≤ 2 := hdimS
    let orthMap : (Fin 4 → ℂ) →ₗ[ℂ] Module.Dual ℂ S :=
      { toFun := fun v =>
          { toFun := fun u => v ⬝ᵥ u.1
            map_add' := fun u₁ u₂ => by simp [dotProduct_add]
            map_smul' := fun c u => by simp [dotProduct_smul] }
        map_add' := fun v₁ v₂ => by ext u; simp [add_dotProduct]
        map_smul' := fun c v => by ext u; simp [smul_dotProduct] }
    let U : Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker orthMap
    have hdimU : 2 ≤ Module.finrank ℂ U := by
      have hrn := LinearMap.finrank_range_add_finrank_ker orthMap
      have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
      have hrange : Module.finrank ℂ (LinearMap.range orthMap) ≤ Module.finrank ℂ S := by
        calc
          Module.finrank ℂ (LinearMap.range orthMap)
            ≤ Module.finrank ℂ (Module.Dual ℂ S) := Submodule.finrank_le _
          _ = Module.finrank ℂ S := Subspace.dual_finrank_eq
      change 2 ≤ Module.finrank ℂ (LinearMap.ker orthMap)
      omega
    obtain ⟨α₁, α₂, h11, h12, h21, h22⟩ := exists_dual_pair hli
    let L : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
      { toFun := fun Z => (Z.transpose *ᵥ w₁, Z.transpose *ᵥ w₂)
        map_add' := fun X Y => by simp [Matrix.transpose_add, Matrix.add_mulVec]
        map_smul' := fun c X => by simp [Matrix.transpose_smul, Matrix.smul_mulVec] }
    have hmem_range : ∀ v₁ ∈ U, ∀ v₂ ∈ U, (v₁, v₂) ∈ LinearMap.range (L.comp (residualOp 2 C D)) := by
      intro v₁ hv₁ v₂ hv₂
      let Y : Matrix (Fin 4) (Fin 4) ℂ :=
        Matrix.of (fun i j => v₁ i * α₁ j + v₂ i * α₂ j)
      refine ⟨Y, ?_⟩
      have hYt_zero : ∀ u ∈ S, Y.transpose *ᵥ u = 0 := by
        intro u hu
        have hdot1 : v₁ ⬝ᵥ u = 0 := by
          have := LinearMap.mem_ker.mp hv₁
          have := congrFun (congrArg DFunLike.coe this) ⟨u, hu⟩
          simpa [orthMap] using this
        have hdot2 : v₂ ⬝ᵥ u = 0 := by
          have := LinearMap.mem_ker.mp hv₂
          have := congrFun (congrArg DFunLike.coe this) ⟨u, hu⟩
          simpa [orthMap] using this
        ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Y, Matrix.of_apply,
          Pi.zero_apply]
        calc
          ∑ i : Fin 4, (v₁ i * α₁ j + v₂ i * α₂ j) * u i
            = (∑ i : Fin 4, v₁ i * u i) * α₁ j + (∑ i : Fin 4, v₂ i * u i) * α₂ j := by
                simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
                congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by
                change (v₁ ⬝ᵥ u) * α₁ j + (v₂ ⬝ᵥ u) * α₂ j = 0
                rw [hdot1, hdot2]; ring
      have hYw₁ : Y *ᵥ w₁ = v₁ := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Y, Matrix.of_apply]
        calc
          ∑ j : Fin 4, (v₁ i * α₁ j + v₂ i * α₂ j) * w₁ j
            = v₁ i * (α₁ ⬝ᵥ w₁) + v₂ i * (α₂ ⬝ᵥ w₁) := by
                simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
          _ = v₁ i := by rw [h11, h21]; ring
      have hYw₂ : Y *ᵥ w₂ = v₂ := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Y, Matrix.of_apply]
        calc
          ∑ j : Fin 4, (v₁ i * α₁ j + v₂ i * α₂ j) * w₂ j
            = v₁ i * (α₁ ⬝ᵥ w₂) + v₂ i * (α₂ ⬝ᵥ w₂) := by
                simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
          _ = v₂ i := by rw [h12, h22]; ring
      have hS01 : (D 0).transpose *ᵥ w₁ ∈ S := Submodule.subset_span (by simp)
      have hS02 : (D 0).transpose *ᵥ w₂ ∈ S := Submodule.subset_span (by simp)
      have hS11 : (D 1).transpose *ᵥ w₁ ∈ S := Submodule.subset_span (by simp)
      have hS12 : (D 1).transpose *ᵥ w₂ ∈ S := Submodule.subset_span (by simp)
      simp only [LinearMap.comp_apply, L, residualOp, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        hYt_zero _ hS01, hYt_zero _ hS02, hYt_zero _ hS11, hYt_zero _ hS12,
        Matrix.mulVec_zero, add_zero, sub_zero, hYw₁, hYw₂]
    have hprod_le : U.prod U ≤ LinearMap.range (L.comp (residualOp 2 C D)) := by
      rintro ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
      exact hmem_range v₁ hv₁ v₂ hv₂
    have hdim_prod : Module.finrank ℂ (U.prod U) = Module.finrank ℂ U + Module.finrank ℂ U := by
      let e : (U × U) ≃ₗ[ℂ] U.prod U :=
        { toFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← e.finrank_eq, Module.finrank_prod]
    calc
      4 ≤ Module.finrank ℂ U + Module.finrank ℂ U := by omega
      _ = Module.finrank ℂ (U.prod U) := hdim_prod.symm
      _ ≤ Module.finrank ℂ (LinearMap.range (L.comp (residualOp 2 C D))) :=
          Submodule.finrank_mono hprod_le
      _ ≤ Module.finrank ℂ (LinearMap.range (residualOp 2 C D)) :=
          finrank_range_comp_le (residualOp 2 C D) L

lemma card_sym_idx (d : ℕ) (hd : d ≤ 4) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
  interval_cases d <;> decide

lemma card_skew_idx (k : ℕ) (hk : k ≤ 4) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k * (k - 1) / 2 := by
  interval_cases k <;> decide

/-- Case `s = 1`: `5 ≤ r` (in fact `6 ≤ r`, via `dim (ker Φ) ≤ 10`). -/
lemma case_s1 {r : ℕ}
    (A B : Fin r → Matrix (Fin 4) (Fin 4) ℂ)
    (C D : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ)
    (h : IsSplit r 1 (fun i => A i) (fun i => B i) (fun j => C j) (fun j => D j)) :
    5 ≤ r := by
  have h16 := rank_nullity_residualOp A B C D h
  suffices hker : Module.finrank ℂ (LinearMap.ker (residualOp 1 C D)) ≤ 10 by omega
  let D₀ := D 0
  let C₀ := C 0
  have dim_box : ∀ (U V : Submodule ℂ (Fin 4 → ℂ)),
      let box : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
        { carrier := {Y | (∀ j, (fun i => Y i j) ∈ U) ∧ (∀ i, (fun j => Y i j) ∈ V)}
          add_mem' := fun {X Y} hX hY =>
            ⟨fun j => U.add_mem (hX.1 j) (hY.1 j), fun i => V.add_mem (hX.2 i) (hY.2 i)⟩
          zero_mem' := ⟨fun _ => U.zero_mem, fun _ => V.zero_mem⟩
          smul_mem' := fun c {X} hX =>
            ⟨fun j => U.smul_mem c (hX.1 j), fun i => V.smul_mem c (hX.2 i)⟩ }
      Module.finrank ℂ box ≤ Module.finrank ℂ U * Module.finrank ℂ V := by
    intro U V box
    let bU := Module.finBasis ℂ U
    let bV := Module.finBasis ℂ V
    obtain ⟨pU, hpU⟩ := Submodule.exists_isCompl U
    obtain ⟨pV, hpV⟩ := Submodule.exists_isCompl V
    let projU : (Fin 4 → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
      bU.equivFun.toLinearMap.comp (Submodule.projectionOnto U pU hpU)
    let projV : (Fin 4 → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
      bV.equivFun.toLinearMap.comp (Submodule.projectionOnto V pV hpV)
    have hprojU_inj : ∀ u ∈ U, projU u = 0 → u = 0 := by
      intro u hu h0
      have h1 : Submodule.projectionOnto U pU hpU u = ⟨u, hu⟩ :=
        Submodule.projectionOnto_apply_left hpU ⟨u, hu⟩
      have h2 : bU.equivFun ⟨u, hu⟩ = 0 := by simpa [projU, h1] using h0
      have h3 : (⟨u, hu⟩ : U) = 0 := bU.equivFun.injective (by rw [h2, map_zero])
      exact congrArg Subtype.val h3
    have hprojV_inj : ∀ v ∈ V, projV v = 0 → v = 0 := by
      intro v hv h0
      have h1 : Submodule.projectionOnto V pV hpV v = ⟨v, hv⟩ :=
        Submodule.projectionOnto_apply_left hpV ⟨v, hv⟩
      have h2 : bV.equivFun ⟨v, hv⟩ = 0 := by simpa [projV, h1] using h0
      have h3 : (⟨v, hv⟩ : V) = 0 := bV.equivFun.injective (by rw [h2, map_zero])
      exact congrArg Subtype.val h3
    let ψ : box →ₗ[ℂ] (Fin (Module.finrank ℂ U) → Fin (Module.finrank ℂ V) → ℂ) :=
      { toFun := fun Y k => projV (fun j => projU (fun i => Y.1 i j) k)
        map_add' := fun X Y => by
          ext k l
          have hadd : (fun j => projU (fun i => (X + Y).1 i j) k) =
              (fun j => projU (fun i => X.1 i j) k) + (fun j => projU (fun i => Y.1 i j) k) := by
            ext j
            change projU ((fun i => X.1 i j) + (fun i => Y.1 i j)) k = _
            rw [projU.map_add]; rfl
          rw [hadd, map_add]; rfl
        map_smul' := fun c X => by
          ext k l
          have hsmul : (fun j => projU (fun i => (c • X).1 i j) k) =
              c • (fun j => projU (fun i => X.1 i j) k) := by
            ext j
            change projU (c • (fun i => X.1 i j)) k = _
            rw [projU.map_smul]; rfl
          rw [hsmul, map_smul]; rfl }
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot (f := ψ), Submodule.eq_bot_iff]
      intro Y hY
      rw [LinearMap.mem_ker] at hY
      have hcol_in_V : ∀ k, (fun j => projU (fun i => Y.1 i j) k) ∈ V := by
        intro k
        have hlin : (fun j => projU (fun i => Y.1 i j) k) =
            ∑ i : Fin 4, projU (Pi.single i 1) k • (fun j => Y.1 i j) := by
          ext j
          have hvec : (fun i => Y.1 i j) = ∑ i : Fin 4, Y.1 i j • Pi.single i (1 : ℂ) := by
            ext i'; simp [Pi.single_apply]
          conv_lhs => rw [hvec, map_sum]
          simp [Finset.sum_apply, mul_comm]
        rw [hlin]
        exact V.sum_mem fun i _ => V.smul_mem _ (Y.2.2 i)
      have hprojU_zero : ∀ j, projU (fun i => Y.1 i j) = 0 := by
        have hk : ∀ k, (fun j => projU (fun i => Y.1 i j) k) = 0 := fun k =>
          hprojV_inj _ (hcol_in_V k) (congrFun hY k)
        intro j; ext k; exact congrFun (hk k) j
      ext i j
      exact congrFun (hprojU_inj _ (Y.2.1 j) (hprojU_zero j)) i
    calc
      Module.finrank ℂ box
        ≤ Module.finrank ℂ (Fin (Module.finrank ℂ U) → Fin (Module.finrank ℂ V) → ℂ) :=
          LinearMap.finrank_le_finrank_of_injective hψ_inj
      _ = Module.finrank ℂ U * Module.finrank ℂ V := by
          rw [Module.finrank_pi_fintype]
          simp [Fintype.card_fin]
  by_cases hD : IsUnit D₀.det
  · let M : Matrix (Fin 4) (Fin 4) ℂ := D₀.transpose * C₀.transpose
    let S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
      { carrier := {Z | Z = Z.transpose * M}
        add_mem' := fun {X Y} hX hY => by
          change X + Y = (X + Y).transpose * M
          rw [Matrix.transpose_add, Matrix.add_mul, ← hX, ← hY]
        zero_mem' := by change (0 : Matrix (Fin 4) (Fin 4) ℂ) = (0 : Matrix (Fin 4) (Fin 4) ℂ).transpose * M; simp
        smul_mem' := fun c {X} hX => by
          change c • X = (c • X).transpose * M
          rw [Matrix.transpose_smul, Matrix.smul_mul, ← hX] }
    have hker_le_S : Module.finrank ℂ (LinearMap.ker (residualOp 1 C D)) ≤ Module.finrank ℂ S := by
      let iso : LinearMap.ker (residualOp 1 C D) →ₗ[ℂ] S :=
        { toFun := fun Y =>
            ⟨D₀⁻¹ * Y.1.transpose, by
              have hY : Y.1.transpose = D₀ * Y.1 * C₀.transpose := by
                have := LinearMap.mem_ker.mp Y.2
                simp only [residualOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_one] at this
                exact sub_eq_zero.mp this
              change D₀⁻¹ * Y.1.transpose = (D₀⁻¹ * Y.1.transpose).transpose * (D₀.transpose * C₀.transpose)
              have hDinv : D₀⁻¹ * D₀ = 1 := Matrix.nonsing_inv_mul D₀ hD
              have hDt : D₀.transpose * (D₀⁻¹).transpose = 1 := by
                rw [← Matrix.transpose_mul, hDinv, Matrix.transpose_one]
              have h1 : D₀⁻¹ * Y.1.transpose = Y.1 * C₀.transpose := by
                rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDinv, Matrix.one_mul]
              have h2 : (D₀⁻¹ * Y.1.transpose).transpose * (D₀.transpose * C₀.transpose) = Y.1 * C₀.transpose := by
                rw [Matrix.transpose_mul, Matrix.transpose_transpose]
                have h3 : Y.1 * (D₀⁻¹).transpose * (D₀.transpose * C₀.transpose) =
                    Y.1 * ((D₀⁻¹).transpose * D₀.transpose) * C₀.transpose := by
                  simp only [Matrix.mul_assoc]
                rw [h3, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv D₀ hD, Matrix.transpose_one, Matrix.mul_one]
              exact h1.trans h2.symm ⟩
          map_add' := fun X Y => by ext i j; simp [Matrix.transpose_add, Matrix.mul_add]
          map_smul' := fun c X => by ext i j; simp [Matrix.transpose_smul] }
      have hiso_inj : Function.Injective iso := by
        rw [← LinearMap.ker_eq_bot (f := iso), Submodule.eq_bot_iff]
        intro Y hY
        rw [LinearMap.mem_ker] at hY
        have h0 : D₀⁻¹ * Y.1.transpose = 0 := congrArg Subtype.val hY
        have h1 : Y.1.transpose = 0 := by
          have := congrArg (D₀ * ·) h0
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv D₀ hD, Matrix.one_mul, Matrix.mul_zero] at this
          exact this
        ext i j
        exact congrFun (congrFun (Matrix.transpose_eq_zero.mp h1) i) j
      exact LinearMap.finrank_le_finrank_of_injective hiso_inj
    suffices hS : Module.finrank ℂ S ≤ 10 by omega
    let A₁ : Matrix (Fin 4) (Fin 4) ℂ := 1 + M.transpose
    let φ : S →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
      { toFun := fun Z => Z.1 + Z.1.transpose
        map_add' := fun X Y => by simp [Matrix.transpose_add]; abel
        map_smul' := fun c X => by simp [Matrix.transpose_smul, smul_add] }
    have hZ_eq : ∀ Z : S, Z.1.transpose = M.transpose * Z.1 := by
      intro Z
      have h1 : Z.1 = Z.1.transpose * M := Z.2
      calc
        Z.1.transpose = (Z.1.transpose * M).transpose := congrArg Matrix.transpose h1
        _ = M.transpose * Z.1 := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    let U : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' A₁)
    let K : Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker (Matrix.toLin' A₁)
    have hUK : Module.finrank ℂ U + Module.finrank ℂ K = 4 := by
      have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A₁)
      simpa using this
    have hsym_bound : Module.finrank ℂ (LinearMap.range φ) ≤
        Module.finrank ℂ U * (Module.finrank ℂ U + 1) / 2 := by
      obtain ⟨pU, hpU⟩ := Submodule.exists_isCompl U
      let bU := Module.finBasis ℂ U
      let projU : (Fin 4 → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
        bU.equivFun.toLinearMap.comp (Submodule.projectionOnto U pU hpU)
      have hprojU_inj : ∀ u ∈ U, projU u = 0 → u = 0 := by
        intro u hu h0
        have h1 : Submodule.projectionOnto U pU hpU u = ⟨u, hu⟩ :=
          Submodule.projectionOnto_apply_left hpU ⟨u, hu⟩
        have h2 : bU.equivFun ⟨u, hu⟩ = 0 := by simpa [projU, h1] using h0
        have h3 : (⟨u, hu⟩ : U) = 0 := bU.equivFun.injective (by rw [h2, map_zero])
        exact congrArg Subtype.val h3
      let d := Module.finrank ℂ U
      let idx := {p : Fin d × Fin d // p.1 ≤ p.2}
      let ψ : LinearMap.range φ →ₗ[ℂ] (idx → ℂ) :=
        { toFun := fun W p => projU (fun j => projU (fun i => W.1 i j) p.1.1) p.1.2
          map_add' := fun X Y => by
            ext p
            have hadd : (fun j => projU (fun i => (X + Y).1 i j) p.1.1) =
                (fun j => projU (fun i => X.1 i j) p.1.1) + (fun j => projU (fun i => Y.1 i j) p.1.1) := by
              ext j
              change projU ((fun i => X.1 i j) + (fun i => Y.1 i j)) p.1.1 = _
              rw [projU.map_add]; rfl
            rw [hadd, map_add]; rfl
          map_smul' := fun c X => by
            ext p
            have hsmul : (fun j => projU (fun i => (c • X).1 i j) p.1.1) =
                c • (fun j => projU (fun i => X.1 i j) p.1.1) := by
              ext j
              change projU (c • (fun i => X.1 i j)) p.1.1 = _
              rw [projU.map_smul]; rfl
            rw [hsmul, map_smul]; rfl }
      have hW_sym : ∀ W : LinearMap.range φ, W.1.transpose = W.1 := by
        rintro ⟨W, ⟨Z, rfl⟩⟩
        change (Z.1 + Z.1.transpose).transpose = Z.1 + Z.1.transpose
        rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      have hW_col : ∀ W : LinearMap.range φ, ∀ j, (fun i => W.1 i j) ∈ U := by
        rintro ⟨W, ⟨Z, rfl⟩⟩ j
        refine ⟨fun i => Z.1 i j, ?_⟩
        ext i
        have hmat : A₁ * Z.1 = Z.1 + Z.1.transpose := by
          rw [hZ_eq Z]; simp [A₁, Matrix.add_mul]
        have hij := congrFun (congrFun hmat i) j
        change (Matrix.toLin' A₁ (fun i => Z.1 i j)) i = (Z.1 + Z.1.transpose) i j
        simpa [Matrix.toLin'_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hij
      have hψ_inj : Function.Injective ψ := by
        rw [← LinearMap.ker_eq_bot (f := ψ), Submodule.eq_bot_iff]
        intro W hW
        rw [LinearMap.mem_ker] at hW
        have hsym_val : ∀ a b : Fin d,
            projU (fun j => projU (fun i => W.1 i j) a) b =
              projU (fun j => projU (fun i => W.1 i j) b) a := by
          intro a b
          have hlin : ∀ k, (fun j => projU (fun i => W.1 i j) k) =
              ∑ i : Fin 4, projU (Pi.single i 1) k • (fun j => W.1 i j) := by
            intro k; ext j
            have hvec : (fun i => W.1 i j) = ∑ i : Fin 4, W.1 i j • Pi.single i (1 : ℂ) := by
              ext i'; simp [Pi.single_apply]
            conv_lhs => rw [hvec, map_sum]
            simp [Finset.sum_apply, mul_comm]
          rw [hlin a, hlin b, map_sum, map_sum]
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
          have hlin2 : ∀ i k, projU (fun j => W.1 i j) k =
              ∑ j : Fin 4, projU (Pi.single j 1) k * W.1 i j := by
            intro i k
            have hvec : (fun j => W.1 i j) = ∑ j : Fin 4, W.1 i j • Pi.single j (1 : ℂ) := by
              ext j'; simp [Pi.single_apply]
            rw [hvec, map_sum]; simp [Finset.sum_apply, mul_comm]
          simp_rw [hlin2, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hWij : W.1 i j = W.1 j i := by
            simpa using congrFun (congrFun (hW_sym W) j) i
          rw [hWij]; ring
        have hall : ∀ a b : Fin d, projU (fun j => projU (fun i => W.1 i j) a) b = 0 := by
          intro a b
          by_cases hab : a ≤ b
          · exact congrFun hW ⟨(a, b), hab⟩
          · rw [hsym_val a b]
            exact congrFun hW ⟨(b, a), le_of_not_ge hab⟩
        have hcol_in_U : ∀ a, (fun j => projU (fun i => W.1 i j) a) ∈ U := by
          intro a
          have hlin : (fun j => projU (fun i => W.1 i j) a) =
              ∑ i : Fin 4, projU (Pi.single i 1) a • (fun j => W.1 i j) := by
            ext j
            have hvec : (fun i => W.1 i j) = ∑ i : Fin 4, W.1 i j • Pi.single i (1 : ℂ) := by
              ext i'; simp [Pi.single_apply]
            conv_lhs => rw [hvec, map_sum]
            simp [Finset.sum_apply, mul_comm]
          rw [hlin]
          refine U.sum_mem fun i _ => U.smul_mem _ ?_
          have hrow : (fun j => W.1 i j) = (fun j => W.1 j i) := by
            ext j; simpa using congrFun (congrFun (hW_sym W) j) i
          rw [hrow]; exact hW_col W i
        have h0a : ∀ a, (fun j => projU (fun i => W.1 i j) a) = 0 := fun a =>
          hprojU_inj _ (hcol_in_U a) (by ext b; exact hall a b)
        ext i j
        have h0j : projU (fun i => W.1 i j) = 0 := by ext a; exact congrFun (h0a a) j
        exact congrFun (hprojU_inj _ (hW_col W j) h0j) i
      have hle4 : d ≤ 4 := by
        have := Submodule.finrank_le U; simpa using this
      calc
        Module.finrank ℂ (LinearMap.range φ)
          ≤ Module.finrank ℂ (idx → ℂ) := LinearMap.finrank_le_finrank_of_injective hψ_inj
        _ = Fintype.card idx := by simp
        _ = d * (d + 1) / 2 := card_sym_idx d hle4
    have hskew_bound : Module.finrank ℂ (LinearMap.ker φ) ≤
        Module.finrank ℂ K * (Module.finrank ℂ K - 1) / 2 := by
      obtain ⟨pK, hpK⟩ := Submodule.exists_isCompl K
      let bK := Module.finBasis ℂ K
      let projK : (Fin 4 → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ K) → ℂ) :=
        bK.equivFun.toLinearMap.comp (Submodule.projectionOnto K pK hpK)
      have hprojK_inj : ∀ u ∈ K, projK u = 0 → u = 0 := by
        intro u hu h0
        have h1 : Submodule.projectionOnto K pK hpK u = ⟨u, hu⟩ :=
          Submodule.projectionOnto_apply_left hpK ⟨u, hu⟩
        have h2 : bK.equivFun ⟨u, hu⟩ = 0 := by simpa [projK, h1] using h0
        have h3 : (⟨u, hu⟩ : K) = 0 := bK.equivFun.injective (by rw [h2, map_zero])
        exact congrArg Subtype.val h3
      let k := Module.finrank ℂ K
      let idx := {p : Fin k × Fin k // p.1 < p.2}
      let ψ : LinearMap.ker φ →ₗ[ℂ] (idx → ℂ) :=
        { toFun := fun Z p => projK (fun j => projK (fun i => Z.1.1 i j) p.1.1) p.1.2
          map_add' := fun X Y => by
            ext p
            have hadd : (fun j => projK (fun i => (X + Y).1.1 i j) p.1.1) =
                (fun j => projK (fun i => X.1.1 i j) p.1.1) + (fun j => projK (fun i => Y.1.1 i j) p.1.1) := by
              ext j
              change projK ((fun i => X.1.1 i j) + (fun i => Y.1.1 i j)) p.1.1 = _
              rw [projK.map_add]; rfl
            rw [hadd, map_add]; rfl
          map_smul' := fun c X => by
            ext p
            have hsmul : (fun j => projK (fun i => (c • X).1.1 i j) p.1.1) =
                c • (fun j => projK (fun i => X.1.1 i j) p.1.1) := by
              ext j
              change projK (c • (fun i => X.1.1 i j)) p.1.1 = _
              rw [projK.map_smul]; rfl
            rw [hsmul, map_smul]; rfl }
      have hZ_skew : ∀ Z : LinearMap.ker φ, Z.1.1.transpose = -Z.1.1 := by
        intro Z
        have h0 : Z.1.1 + Z.1.1.transpose = 0 := LinearMap.mem_ker.mp Z.2
        exact eq_neg_of_add_eq_zero_right h0
      have hZ_col : ∀ Z : LinearMap.ker φ, ∀ j, (fun i => Z.1.1 i j) ∈ K := by
        intro Z j
        rw [LinearMap.mem_ker]
        ext i
        have h0 : A₁ * Z.1.1 = 0 := by
          have : A₁ * Z.1.1 = Z.1.1 + Z.1.1.transpose := by
            rw [hZ_eq Z.1]; simp [A₁, Matrix.add_mul]
          rw [this]; exact LinearMap.mem_ker.mp Z.2
        have := congrFun (congrFun h0 i) j
        simpa [Matrix.toLin'_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct] using this
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        intro Z hZ
        have hskew_val : ∀ a b : Fin k,
            projK (fun j => projK (fun i => Z.1.1 i j) a) b =
              -projK (fun j => projK (fun i => Z.1.1 i j) b) a := by
          intro a b
          have hlin : ∀ m, (fun j => projK (fun i => Z.1.1 i j) m) =
              ∑ i : Fin 4, projK (Pi.single i 1) m • (fun j => Z.1.1 i j) := by
            intro m; ext j
            have hvec : (fun i => Z.1.1 i j) = ∑ i : Fin 4, Z.1.1 i j • Pi.single i (1 : ℂ) := by
              ext i'; simp [Pi.single_apply]
            conv_lhs => rw [hvec, map_sum]
            simp [Finset.sum_apply, mul_comm]
          rw [hlin a, hlin b, map_sum, map_sum]
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
          have hlin2 : ∀ i m, projK (fun j => Z.1.1 i j) m =
              ∑ j : Fin 4, projK (Pi.single j 1) m * Z.1.1 i j := by
            intro i m
            have hvec : (fun j => Z.1.1 i j) = ∑ j : Fin 4, Z.1.1 i j • Pi.single j (1 : ℂ) := by
              ext j'; simp [Pi.single_apply]
            rw [hvec, map_sum]; simp [Finset.sum_apply, mul_comm]
          simp_rw [hlin2, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hZij : Z.1.1 i j = -Z.1.1 j i := by
            simpa using congrFun (congrFun (hZ_skew Z) j) i
          rw [hZij]; ring
        have hall : ∀ a b : Fin k, projK (fun j => projK (fun i => Z.1.1 i j) a) b = 0 := by
          intro a b
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact congrFun hZ ⟨(a, b), hlt⟩
          · have hself := hskew_val a a
            have h2 : (2 : ℂ) * projK (fun j => projK (fun i => Z.1.1 i j) a) a = 0 := by
              linear_combination hself
            exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
          · have hba : projK (fun j => projK (fun i => Z.1.1 i j) b) a = 0 := congrFun hZ ⟨(b, a), hgt⟩
            rw [hskew_val a b, hba, neg_zero]
        have hcol_in_K : ∀ a, (fun j => projK (fun i => Z.1.1 i j) a) ∈ K := by
          intro a
          have hlin : (fun j => projK (fun i => Z.1.1 i j) a) =
              ∑ i : Fin 4, projK (Pi.single i 1) a • (fun j => Z.1.1 i j) := by
            ext j
            have hvec : (fun i => Z.1.1 i j) = ∑ i : Fin 4, Z.1.1 i j • Pi.single i (1 : ℂ) := by
              ext i'; simp [Pi.single_apply]
            conv_lhs => rw [hvec, map_sum]
            simp [Finset.sum_apply, mul_comm]
          rw [hlin]
          refine K.sum_mem fun i _ => K.smul_mem _ ?_
          have hrow : (fun j => Z.1.1 i j) = -(fun j => Z.1.1 j i) := by
            ext j; simpa using congrFun (congrFun (hZ_skew Z) j) i
          rw [hrow]; exact K.neg_mem (hZ_col Z i)
        have h0a : ∀ a, (fun j => projK (fun i => Z.1.1 i j) a) = 0 := fun a =>
          hprojK_inj _ (hcol_in_K a) (by ext b; exact hall a b)
        ext i j
        have h0j : projK (fun i => Z.1.1 i j) = 0 := by ext a; exact congrFun (h0a a) j
        exact congrFun (hprojK_inj _ (hZ_col Z j) h0j) i
      have hle4 : k ≤ 4 := by
        have := Submodule.finrank_le K; simpa using this
      calc
        Module.finrank ℂ (LinearMap.ker φ)
          ≤ Module.finrank ℂ (idx → ℂ) := LinearMap.finrank_le_finrank_of_injective hψ_inj
        _ = Fintype.card idx := by simp
        _ = k * (k - 1) / 2 := card_skew_idx k hle4
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hd_le : Module.finrank ℂ U ≤ 4 := by
      have := Submodule.finrank_le U; simpa using this
    set d := Module.finrank ℂ U
    set k := Module.finrank ℂ K
    have hk : k = 4 - d := by omega
    rw [hk] at hskew_bound
    have hsum : d * (d + 1) / 2 + (4 - d) * (4 - d - 1) / 2 ≤ 10 := by
      interval_cases d <;> decide
    omega
  · have hD0 : D₀.det = 0 := by simpa [isUnit_iff_ne_zero] using hD
    let V : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' D₀)
    have hdimV : Module.finrank ℂ V ≤ 3 := by
      have hnot_inj : ¬ Function.Injective (Matrix.toLin' D₀) := by
        intro hinj
        obtain ⟨w, hw_ne, hDw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hD0
        exact hw_ne (hinj (by simpa [Matrix.toLin'_apply] using hDw))
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (Matrix.toLin' D₀)) := by
        by_contra h0
        push Not at h0
        have hbot : LinearMap.ker (Matrix.toLin' D₀) = ⊥ :=
          Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
        exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' D₀)
      have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
      change Module.finrank ℂ (LinearMap.range (Matrix.toLin' D₀)) ≤ 3
      omega
    have hY_rows : ∀ Y ∈ LinearMap.ker (residualOp 1 C D), ∀ i, (fun j => Y i j) ∈ V := by
      intro Y hY i
      have heq : Y.transpose = D₀ * (Y * C₀.transpose) := by
        rw [LinearMap.mem_ker] at hY
        simp only [residualOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_one] at hY
        rw [← Matrix.mul_assoc]
        exact sub_eq_zero.mp hY
      refine ⟨fun k => (Y * C₀.transpose) k i, ?_⟩
      ext j
      have hij := congrFun (congrFun heq j) i
      simpa [Matrix.toLin'_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hij.symm
    by_cases hC : IsUnit C₀.det
    · have hDt0 : D₀.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hD0
      obtain ⟨w, hw_ne, hDtw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDt0
      have hCt : IsUnit C₀.transpose.det := by rw [Matrix.det_transpose]; exact hC
      let v₀ : Fin 4 → ℂ := (C₀.transpose)⁻¹ *ᵥ w
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        have := congrArg (C₀.transpose *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hCt, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact hw_ne this
      let f : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun u => u ⬝ᵥ v₀
          map_add' := fun x y => by simp [add_dotProduct]
          map_smul' := fun c x => by simp [smul_dotProduct] }
      let U : Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker f
      have hdimU : Module.finrank ℂ U ≤ 3 := by
        have hf_ne : LinearMap.range f ≠ ⊥ := by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₀_ne
          intro hbot
          have hmem : f (Pi.single i₀ 1) ∈ LinearMap.range f := LinearMap.mem_range_self f _
          rw [hbot, Submodule.mem_bot] at hmem
          simp [f, dotProduct, Pi.single_apply] at hmem
          exact hi₀ hmem
        have hpos : 0 < Module.finrank ℂ (LinearMap.range f) := by
          by_contra h0
          push Not at h0
          exact hf_ne (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
        change Module.finrank ℂ (LinearMap.ker f) ≤ 3
        omega
      have hY_cols : ∀ Y ∈ LinearMap.ker (residualOp 1 C D), ∀ j, (fun i => Y i j) ∈ U := by
        intro Y hY j
        have heq : Y.transpose = D₀ * Y * C₀.transpose := by
          rw [LinearMap.mem_ker] at hY
          simp only [residualOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_one] at hY
          exact sub_eq_zero.mp hY
        have hYw : Y *ᵥ w = 0 := by
          have h1 : Y = C₀ * Y.transpose * D₀.transpose := by
            have := congrArg Matrix.transpose heq
            simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
          rw [h1, ← Matrix.mulVec_mulVec, hDtw, Matrix.mulVec_zero]
        have hYtv : Y.transpose *ᵥ v₀ = 0 := by
          rw [heq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hCv : C₀.transpose *ᵥ v₀ = w := by
            simp [v₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hCt]
          rw [hCv, hYw, Matrix.mulVec_zero]
        change (fun i => Y i j) ⬝ᵥ v₀ = 0
        have := congrFun hYtv j
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
      let box : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
        { carrier := {Y | (∀ j, (fun i => Y i j) ∈ U) ∧ (∀ i, (fun j => Y i j) ∈ V)}
          add_mem' := fun {X Y} hX hY =>
            ⟨fun j => U.add_mem (hX.1 j) (hY.1 j), fun i => V.add_mem (hX.2 i) (hY.2 i)⟩
          zero_mem' := ⟨fun _ => U.zero_mem, fun _ => V.zero_mem⟩
          smul_mem' := fun c {X} hX =>
            ⟨fun j => U.smul_mem c (hX.1 j), fun i => V.smul_mem c (hX.2 i)⟩ }
      have hle : LinearMap.ker (residualOp 1 C D) ≤ box := fun Y hY =>
        ⟨hY_cols Y hY, hY_rows Y hY⟩
      have hbox := dim_box U V
      have hmul : Module.finrank ℂ U * Module.finrank ℂ V ≤ 9 := Nat.mul_le_mul hdimU hdimV
      exact le_trans (Submodule.finrank_mono hle) (le_trans hbox (by omega))
    · have hC0 : C₀.det = 0 := by simpa [isUnit_iff_ne_zero] using hC
      let U : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' C₀)
      have hdimU : Module.finrank ℂ U ≤ 3 := by
        have hnot_inj : ¬ Function.Injective (Matrix.toLin' C₀) := by
          intro hinj
          obtain ⟨w, hw_ne, hCw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hC0
          exact hw_ne (hinj (by simpa [Matrix.toLin'_apply] using hCw))
        have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (Matrix.toLin' C₀)) := by
          by_contra h0; push Not at h0
          exact hnot_inj (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)))
        have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' C₀)
        have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
        change Module.finrank ℂ (LinearMap.range (Matrix.toLin' C₀)) ≤ 3
        omega
      have hY_cols : ∀ Y ∈ LinearMap.ker (residualOp 1 C D), ∀ j, (fun i => Y i j) ∈ U := by
        intro Y hY j
        have heq : Y = C₀ * (Y.transpose * D₀.transpose) := by
          rw [LinearMap.mem_ker] at hY
          simp only [residualOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_one] at hY
          have := congrArg Matrix.transpose (sub_eq_zero.mp hY)
          simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
        refine ⟨fun k => (Y.transpose * D₀.transpose) k j, ?_⟩
        ext i
        have hij := congrFun (congrFun heq i) j
        simpa [Matrix.toLin'_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hij.symm
      let box : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
        { carrier := {Y | (∀ j, (fun i => Y i j) ∈ U) ∧ (∀ i, (fun j => Y i j) ∈ V)}
          add_mem' := fun {X Y} hX hY =>
            ⟨fun j => U.add_mem (hX.1 j) (hY.1 j), fun i => V.add_mem (hX.2 i) (hY.2 i)⟩
          zero_mem' := ⟨fun _ => U.zero_mem, fun _ => V.zero_mem⟩
          smul_mem' := fun c {X} hX =>
            ⟨fun j => U.smul_mem c (hX.1 j), fun i => V.smul_mem c (hX.2 i)⟩ }
      have hle : LinearMap.ker (residualOp 1 C D) ≤ box := fun Y hY =>
        ⟨hY_cols Y hY, hY_rows Y hY⟩
      have hbox := dim_box U V
      have hmul : Module.finrank ℂ U * Module.finrank ℂ V ≤ 9 := Nat.mul_le_mul hdimU hdimV
      exact le_trans (Submodule.finrank_mono hle) (le_trans hbox (by omega))

lemma six_le_of_s_le_two {r s : ℕ}
    (A B : Fin r → Fin 4 → Fin 4 → ℂ)
    (C D : Fin s → Fin 4 → Fin 4 → ℂ)
    (h : IsSplit r s A B C D) (hs : s ≤ 2) :
    6 ≤ r + s := by
  interval_cases s
  · have h16 := case_s0 (fun i => Matrix.of (A i)) (fun i => Matrix.of (B i))
      (fun j => Matrix.of (C j)) (fun j => Matrix.of (D j)) h
    omega
  · have h5 := case_s1 (fun i => Matrix.of (A i)) (fun i => Matrix.of (B i))
      (fun j => Matrix.of (C j)) (fun j => Matrix.of (D j)) h
    omega
  · have h4 := case_s2 (fun i => Matrix.of (A i)) (fun i => Matrix.of (B i))
      (fun j => Matrix.of (C j)) (fun j => Matrix.of (D j)) h
    omega

/-- Exact statement of pnp row `77c43bae8a7f`. -/
theorem row_77c43bae8a7f :
    ∀ (r s : ℕ) (A B : Fin r → Fin 4 → Fin 4 → ℚ) (C D : Fin s → Fin 4 → Fin 4 → ℚ),
      (∀ a b c d : Fin 4,
        (∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d) =
          if a = c ∧ b = d then (1 : ℚ) else 0) →
      6 ≤ r + s := by
  intro r s A B C D h
  have hc := isSplit_cast_complex h
  by_cases hs : s ≤ 2
  · exact six_le_of_s_le_two _ _ _ _ hc hs
  · by_cases hr : r ≤ 2
    · have hswap := swap_split hc
      have h6 := six_le_of_s_le_two _ _ _ _ hswap hr
      omega
    · omega

end MixedSplitSix

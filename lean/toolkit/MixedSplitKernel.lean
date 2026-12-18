import Mathlib

/-!
# Mixed-split kernel-dimension reduction toward pnp row 77c43bae8a7f

Row 77c43bae8a7f ("Four-symbol mixed-split lower bound 6 at most r + s over Q",
L2 t0 r1 30p, defs none):
  ∀ (r s : ℕ) (A B : Fin r → Fin 4 → Fin 4 → ℚ) (C D : Fin s → Fin 4 → Fin 4 → ℚ),
    (∀ a b c d : Fin 4,
      (∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d) =
        if a = c ∧ b = d then (1 : ℚ) else 0) →
    6 ≤ r + s

This brick formalizes the exact matrix-operator kernel reduction behind row 77c43bae8a7f
(and general alphabet size `q`):
- Contracting `IsSplit q r s A B C D` against `Yᵀ` shows that the linear operator
  `Φ(Y) = Yᵀ - ∑ j : Fin s, D j * Y * (C j)ᵀ` on `Matrix (Fin q) (Fin q) ℚ`
  factors through `Fin r → ℚ`, hence has rank at most `r`.
- By rank-nullity on `Matrix (Fin q) (Fin q) ℚ` (of dimension `q ^ 2`),
  `q ^ 2 ≤ r + Module.finrank ℚ (LinearMap.ker Φ)`.
- For `s = 0`, `ker Φ = ⊥`, immediately giving `q ^ 2 ≤ r`.
- Combining with the `(r, s) ↔ (s, r)` swap symmetry reduces the full statement of
  row `77c43bae8a7f` (`q = 4`) to just two kernel-dimension bounds on `4 × 4`
  rational matrices: `s = 1 → finrank (ker Φ) ≤ 10` and `s = 2 → finrank (ker Φ) ≤ 12`.

Created with AI assistance.
-/

namespace MixedSplitKernel

/-- The mixed-split tensor identity on `Fin q` over `ℚ`. -/
def IsSplit (q r s : ℕ) (A B : Fin r → Fin q → Fin q → ℚ)
    (C D : Fin s → Fin q → Fin q → ℚ) : Prop :=
  ∀ a b c d : Fin q,
    (∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d) =
      if a = c ∧ b = d then (1 : ℚ) else 0

/-- The linear operator `Y ↦ Yᵀ - ∑ j : Fin s, D j * Y * (C j)ᵀ` on `q × q` rational matrices. -/
noncomputable def residualOp (q s : ℕ) (C D : Fin s → Matrix (Fin q) (Fin q) ℚ) :
    Matrix (Fin q) (Fin q) ℚ →ₗ[ℚ] Matrix (Fin q) (Fin q) ℚ where
  toFun Y := Y.transpose - ∑ j : Fin s, D j * Y * (C j).transpose
  map_add' Y₁ Y₂ := by
    simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c Y := by
    simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
      RingHom.id_apply, smul_sub]

/-- The `Fin r`-factored operator `Y ↦ ∑ i : Fin r, (∑ c d, B i c d * Y d c) • A i`. -/
noncomputable def leftFactor (q r : ℕ) (B : Fin r → Matrix (Fin q) (Fin q) ℚ) :
    Matrix (Fin q) (Fin q) ℚ →ₗ[ℚ] (Fin r → ℚ) where
  toFun Y i := ∑ c : Fin q, ∑ d : Fin q, B i c d * Y d c
  map_add' Y₁ Y₂ := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' k Y := by
    ext i
    simp [mul_left_comm, Finset.mul_sum]

noncomputable def rightFactor (q r : ℕ) (A : Fin r → Matrix (Fin q) (Fin q) ℚ) :
    (Fin r → ℚ) →ₗ[ℚ] Matrix (Fin q) (Fin q) ℚ where
  toFun v := ∑ i : Fin r, v i • A i
  map_add' v₁ v₂ := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' k v := by
    simp [Finset.smul_sum, mul_smul]

/-- Under `IsSplit q r s A B C D`, `residualOp q s C D` factors through `Fin r → ℚ`. -/
theorem residualOp_eq_comp {q r s : ℕ}
    (A B : Fin r → Matrix (Fin q) (Fin q) ℚ)
    (C D : Fin s → Matrix (Fin q) (Fin q) ℚ)
    (h : IsSplit q r s A B C D) :
    residualOp q s C D = (rightFactor q r A).comp (leftFactor q r B) := by
  ext Y a b
  simp only [residualOp, rightFactor, leftFactor, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hsum :
      ∑ c : Fin q, ∑ d : Fin q,
        ((∑ i : Fin r, A i a b * B i c d) + (∑ j : Fin s, C j b c * D j a d)) * Y d c =
      ∑ c : Fin q, ∑ d : Fin q, (if a = c ∧ b = d then (1 : ℚ) else 0) * Y d c := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h a b c d]
  have hrhs :
      (∑ c : Fin q, ∑ d : Fin q, (if a = c ∧ b = d then (1 : ℚ) else 0) * Y d c) = Y b a := by
    trans ∑ c : Fin q, if a = c then Y b c else 0
    · refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hac : a = c
      · simp [hac]
      · simp [hac]
    · simp
  have hlhs1 :
      (∑ c : Fin q, ∑ d : Fin q, (∑ i : Fin r, A i a b * B i c d) * Y d c) =
      ∑ i : Fin r, (∑ c : Fin q, ∑ d : Fin q, B i c d * Y d c) * A i a b := by
    calc
      (∑ c : Fin q, ∑ d : Fin q, (∑ i : Fin r, A i a b * B i c d) * Y d c)
          = ∑ c : Fin q, ∑ d : Fin q, ∑ i : Fin r, (A i a b * B i c d) * Y d c := by
            simp only [Finset.sum_mul]
      _ = ∑ c : Fin q, ∑ i : Fin r, ∑ d : Fin q, (A i a b * B i c d) * Y d c := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ i : Fin r, ∑ c : Fin q, ∑ d : Fin q, (A i a b * B i c d) * Y d c := Finset.sum_comm
      _ = ∑ i : Fin r, (∑ c : Fin q, ∑ d : Fin q, B i c d * Y d c) * A i a b := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hlhs2 :
      (∑ c : Fin q, ∑ d : Fin q, (∑ j : Fin s, C j b c * D j a d) * Y d c) =
      ∑ j : Fin s, (D j * Y * (C j).transpose) a b := by
    calc
      (∑ c : Fin q, ∑ d : Fin q, (∑ j : Fin s, C j b c * D j a d) * Y d c)
          = ∑ c : Fin q, ∑ d : Fin q, ∑ j : Fin s, (C j b c * D j a d) * Y d c := by
            simp only [Finset.sum_mul]
      _ = ∑ c : Fin q, ∑ j : Fin s, ∑ d : Fin q, (C j b c * D j a d) * Y d c := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ j : Fin s, ∑ c : Fin q, ∑ d : Fin q, (C j b c * D j a d) * Y d c := Finset.sum_comm
      _ = ∑ j : Fin s, (D j * Y * (C j).transpose) a b := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hrhs] at hsum
  simp only [add_mul, Finset.sum_add_distrib] at hsum
  rw [hlhs1, hlhs2] at hsum
  linarith

/-- Rank-nullity kernel bound: `q ^ 2 ≤ r + finrank ℚ (ker (residualOp q s C D))`. -/
theorem q_sq_le_r_add_finrank_ker {q r s : ℕ}
    (A B : Fin r → Matrix (Fin q) (Fin q) ℚ)
    (C D : Fin s → Matrix (Fin q) (Fin q) ℚ)
    (h : IsSplit q r s A B C D) :
    q ^ 2 ≤ r + Module.finrank ℚ (LinearMap.ker (residualOp q s C D)) := by
  have hcomp := residualOp_eq_comp A B C D h
  have hrange_le :
      Module.finrank ℚ (LinearMap.range (residualOp q s C D)) ≤ r := by
    rw [hcomp]
    calc
      Module.finrank ℚ (LinearMap.range ((rightFactor q r A).comp (leftFactor q r B)))
          ≤ Module.finrank ℚ (LinearMap.range (rightFactor q r A)) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ ≤ Module.finrank ℚ (Fin r → ℚ) := LinearMap.finrank_range_le (rightFactor q r A)
      _ = r := by simp
  have hrn := LinearMap.finrank_range_add_finrank_ker (residualOp q s C D)
  have hdom : Module.finrank ℚ (Matrix (Fin q) (Fin q) ℚ) = q ^ 2 := by
    rw [Module.finrank_matrix]
    simp [sq]
  rw [hdom] at hrn
  omega

/-- Pure-split corollary (`s = 0`): `q ^ 2 ≤ r`. -/
theorem q_sq_le_r_of_s_eq_zero {q r : ℕ}
    (A B : Fin r → Matrix (Fin q) (Fin q) ℚ)
    (C D : Fin 0 → Matrix (Fin q) (Fin q) ℚ)
    (h : IsSplit q r 0 A B C D) :
    q ^ 2 ≤ r := by
  have hker : LinearMap.ker (residualOp q 0 C D) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro Y hY
    rw [LinearMap.mem_ker] at hY
    simp only [residualOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero] at hY
    ext a b
    have := congr_fun (congr_fun hY b) a
    simpa [Matrix.transpose_apply] using this
  have hbound := q_sq_le_r_add_finrank_ker A B C D h
  rw [hker, finrank_bot, add_zero] at hbound
  exact hbound

/-- Swap symmetry `(r, s) ↔ (s, r)` for `IsSplit`. -/
theorem swap_split {q r s : ℕ}
    (A B : Fin r → Matrix (Fin q) (Fin q) ℚ)
    (C D : Fin s → Matrix (Fin q) (Fin q) ℚ)
    (h : IsSplit q r s A B C D) :
    IsSplit q s r (fun j a b => D j b a) (fun j c d => C j c d)
      (fun i b c => A i b c) (fun i a d => B i d a) := by
  intro a b c d
  have e := h b c d a
  have h1 : (∑ j, D j b a * C j c d) = ∑ j, C j c d * D j b a :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hiff : (b = d ∧ c = a) ↔ (a = c ∧ b = d) :=
    ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
  simp only [hiff] at e
  rw [h1, add_comm, e]

/-- Reduction of pnp row `77c43bae8a7f` (`q = 4`) to just the `s = 1` and `s = 2`
kernel-dimension bounds on `4 × 4` rational matrices. -/
theorem row77_of_kernel_bounds
    (h1 : ∀ (C D : Fin 1 → Matrix (Fin 4) (Fin 4) ℚ),
      Module.finrank ℚ (LinearMap.ker (residualOp 4 1 C D)) ≤ 10)
    (h2 : ∀ (C D : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ),
      Module.finrank ℚ (LinearMap.ker (residualOp 4 2 C D)) ≤ 12) :
    ∀ (r s : ℕ) (A B : Fin r → Fin 4 → Fin 4 → ℚ) (C D : Fin s → Fin 4 → Fin 4 → ℚ),
      IsSplit 4 r s A B C D → 6 ≤ r + s := by
  have hge :
      ∀ (r s : ℕ) (A B : Fin r → Fin 4 → Fin 4 → ℚ) (C D : Fin s → Fin 4 → Fin 4 → ℚ),
        s ≤ r → IsSplit 4 r s A B C D → 6 ≤ r + s := by
    intro r s A B C D hsr h
    match s with
    | 0 =>
      have := q_sq_le_r_of_s_eq_zero A B C D h
      omega
    | 1 =>
      have hb := q_sq_le_r_add_finrank_ker A B C D h
      have hk := h1 C D
      omega
    | 2 =>
      have hb := q_sq_le_r_add_finrank_ker A B C D h
      have hk := h2 C D
      omega
    | s' + 3 =>
      omega
  intro r s A B C D h
  by_cases hsr : s ≤ r
  · exact hge r s A B C D hsr h
  · have := hge s r _ _ _ _ (by omega) (swap_split A B C D h)
    omega

/-- Sharpness witness for `s = 1`: with `C 0 = D 0 = 1`, every symmetric matrix lies in
`ker (residualOp q 1 C D)`. -/
theorem symm_mem_ker_id {q : ℕ} (Y : Matrix (Fin q) (Fin q) ℚ) (hY : Y.transpose = Y) :
    Y ∈ LinearMap.ker (residualOp q 1 (fun _ => 1) (fun _ => 1)) := by
  rw [LinearMap.mem_ker]
  simp [residualOp, hY]

end MixedSplitKernel

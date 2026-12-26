import Mathlib

/-!
# AbpPowerEvalRank (KBL Lean toolkit brick 2mu)

- Target: OpenGoat `pnp` row `45674ad07b9c` (prove drafted L2 t0 r1 60p, owner `lead-equal`,
  parent `483e7a3e0463`: "Sharpens exact evaluation-matrix rank ceilings for width-3 algebraic
  branching programs").
- IM / DMP frame:
  - COUNT: for any field `K`, degree `d : ℕ`, and evaluation points `x y : Fin (d + 1) → K`,
    the `(d + 1) × (d + 1)` power-sum evaluation matrix `M_{i,j} = (x_i + y_j)^d` factors as
    `V(x) * diag(C(d, 0), …, C(d, d)) * (V(y).submatrix id Fin.rev).transpose`.
  - WHY-LINKS:
    1. `powerEvalMatrix_eq_mul`: binomial expansion gives the exact 3-factor Vandermonde
       factorization over any commutative ring.
    2. `det_vandermonde_ne_zero_of_injective`: injective grid points force a nonzero Vandermonde
       determinant over any integral domain.
    3. `det_powerEvalMatrix_ne_zero`: injective `x, y` and nonzero binomial coefficients
       `(d.choose k : K) ≠ 0` force `det (powerEvalMatrix d x y) ≠ 0`.
    4. `rank_eq_of_det_ne_zero` + `powerEvalMatrix_rank_eq`: full rank `d + 1` over any field.
    5. `hub_45674ad07b9c`: exact hub statement for width-3 depth-3 diagonal ABP over `ℚ`
       having evaluation-matrix rank `4 > 3`.
  - TICKS / SCOPE: Mathlib only; no hub imports; works over arbitrary `d` and field `K`.
  - BREAK:
    1. `break_repeated_point_det_zero` & `break_repeated_point_rank_lt`: dropping injectivity
       of `x` collapses the determinant to `0` and rank strictly below `4` (`≤ 3`).
    2. `break_degree_drop_rank_le`: lowering depth from `3` to `2` on the same `4 × 4` grid
       caps the evaluation rank at `3 < 4`.
- Created with AI assistance.
-/

namespace KBL.AbpPowerEvalRank

open scoped BigOperators

/-- The `(d + 1) × (d + 1)` evaluation matrix of `(x + y)^d` on grids `x, y : Fin (d + 1) → K`. -/
def powerEvalMatrix {K : Type*} [CommRing K] (d : ℕ) (x y : Fin (d + 1) → K) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun i j => (x i + y j) ^ d

/-- Exact Vandermonde–binomial–reversed-Vandermonde factorization of `powerEvalMatrix d x y`. -/
theorem powerEvalMatrix_eq_mul {K : Type*} [CommRing K] (d : ℕ) (x y : Fin (d + 1) → K) :
    powerEvalMatrix d x y =
      (Matrix.vandermonde x * Matrix.diagonal (fun k : Fin (d + 1) => (d.choose k.val : K))) *
        Matrix.transpose ((Matrix.vandermonde y).submatrix id Fin.rev) := by
  ext i j
  simp only [powerEvalMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply,
    Fin.val_rev]
  rw [add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hsub : d + 1 - (k.val + 1) = d - k.val := by omega
  rw [hsub]
  ring

/-- Over an integral domain, the Vandermonde matrix of an injective tuple has nonzero determinant. -/
theorem det_vandermonde_ne_zero_of_injective {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {v : Fin n → K} (hv : Function.Injective v) :
    (Matrix.vandermonde v).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.2 ?_
  intro i _
  refine Finset.prod_ne_zero_iff.2 ?_
  intro j hj
  have hlt : i < j := Finset.mem_Ioi.1 hj
  exact sub_ne_zero.2 (fun h => ne_of_gt hlt (hv h))

/-- Reversing the columns of a square matrix preserves determinant nonzeroness. -/
theorem det_submatrix_rev_ne_zero {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    (M.submatrix id Fin.rev).det ≠ 0 := by
  have hrev : M.submatrix id Fin.rev = M.submatrix id (Fin.revPerm (n := n)) := rfl
  rw [hrev, Matrix.det_permute']
  refine mul_ne_zero ?_ hM
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;>
    simp [h]

/-- Over an integral domain, `powerEvalMatrix d x y` has nonzero determinant whenever `x, y` are
    injective and every binomial coefficient `d.choose k` is nonzero in `K`. -/
theorem det_powerEvalMatrix_ne_zero {K : Type*} [CommRing K] [IsDomain K] (d : ℕ)
    (x y : Fin (d + 1) → K)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hbin : ∀ k : Fin (d + 1), (d.choose k.val : K) ≠ 0) :
    (powerEvalMatrix d x y).det ≠ 0 := by
  rw [powerEvalMatrix_eq_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_transpose]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact det_vandermonde_ne_zero_of_injective hx
  · exact Finset.prod_ne_zero_iff.2 fun k _ => hbin k
  · exact det_submatrix_rev_ne_zero (Matrix.vandermonde y) (det_vandermonde_ne_zero_of_injective hy)

/-- Any square matrix over a field with nonzero determinant has full rank `n`. -/
theorem rank_eq_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hdet : M.det ≠ 0) :
    M.rank = n := by
  have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet)
  rcases hU with ⟨u, rfl⟩
  have hle : (u : Matrix (Fin n) (Fin n) K).rank ≤ n := by
    simpa using Matrix.rank_le_card_height (u : Matrix (Fin n) (Fin n) K)
  have hge : n ≤ (u : Matrix (Fin n) (Fin n) K).rank := by
    have hmul := Matrix.rank_mul_le_left (u : Matrix (Fin n) (Fin n) K)
      ((u⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)
    have hone : (u : Matrix (Fin n) (Fin n) K) *
        ((u⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) = 1 := by
      exact_mod_cast u.mul_inv
    rw [hone, Matrix.rank_one] at hmul
    simpa using hmul
  exact le_antisymm hle hge

/-- Main theorem: over any field `K`, the `(d + 1) × (d + 1)` evaluation matrix of `(x + y)^d`
    on injective grids `x, y` with nonzero binomial coefficients has full rank `d + 1`. -/
theorem powerEvalMatrix_rank_eq {K : Type*} [Field K] (d : ℕ)
    (x y : Fin (d + 1) → K)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hbin : ∀ k : Fin (d + 1), (d.choose k.val : K) ≠ 0) :
    (powerEvalMatrix d x y).rank = d + 1 :=
  rank_eq_of_det_ne_zero _ (det_powerEvalMatrix_ne_zero d x y hx hy hbin)

/-- Over any field of characteristic `0`, `powerEvalMatrix d x y` has full rank `d + 1`
    on any injective grids `x, y`. -/
theorem powerEvalMatrix_rank_eq_charZero {K : Type*} [Field K] [CharZero K] (d : ℕ)
    (x y : Fin (d + 1) → K)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (powerEvalMatrix d x y).rank = d + 1 := by
  refine powerEvalMatrix_rank_eq d x y hx hy ?_
  intro k
  exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (Nat.lt_succ_iff.1 k.isLt))

/-- Exact hub statement for OpenGoat `pnp` row `45674ad07b9c` (60p, width-3 depth-3 diagonal
    ABP over `ℚ` achieving evaluation-matrix rank 4). -/
theorem hub_45674ad07b9c :
    (Matrix.of fun i j : Fin 4 =>
      ((Matrix.diagonal ![((i : ℕ) : ℚ) + ((j : ℕ) : ℚ), 1, 1] *
        Matrix.diagonal ![((i : ℕ) : ℚ) + ((j : ℕ) : ℚ), 1, 1] *
        Matrix.diagonal ![((i : ℕ) : ℚ) + ((j : ℕ) : ℚ), 1, 1]) 0 0)).rank = 4 := by
  have hmat :
      (Matrix.of fun i j : Fin 4 =>
        ((Matrix.diagonal ![((i : ℕ) : ℚ) + ((j : ℕ) : ℚ), 1, 1] *
          Matrix.diagonal ![((i : ℕ) : ℚ) + ((j : ℕ) : ℚ), 1, 1] *
          Matrix.diagonal ![((i : ℕ) : ℚ) + ((j : ℕ) : ℚ), 1, 1]) 0 0)) =
      powerEvalMatrix 3 (fun i : Fin 4 => ((i : ℕ) : ℚ)) (fun j : Fin 4 => ((j : ℕ) : ℚ)) := by
    ext i j
    simp only [powerEvalMatrix, Matrix.of_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    ring
  rw [hmat]
  refine powerEvalMatrix_rank_eq_charZero 3 _ _ ?_ ?_
  · intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  · intro a b hab
    exact Fin.ext (Nat.cast_injective hab)

/-- Break test 1a: repeating a grid point (`x 0 = x 1 = 0`) makes the determinant zero. -/
theorem break_repeated_point_det_zero :
    (powerEvalMatrix 3 ![0, 0, 1, 2] ![0, 1, 2, 3] : Matrix (Fin 4) (Fin 4) ℚ).det = 0 := by
  refine Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := (1 : Fin 4)) (by decide) ?_
  ext c
  simp [powerEvalMatrix]

/-- Break test 1b: repeating a grid point forces rank strictly below `4` (`≤ 3`). -/
theorem break_repeated_point_rank_lt :
    (powerEvalMatrix 3 ![0, 0, 1, 2] ![0, 1, 2, 3] : Matrix (Fin 4) (Fin 4) ℚ).rank < 4 := by
  let f : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  let L : Matrix (Fin 4) (Fin 3) ℚ := Matrix.of fun i k => if f i = k then 1 else 0
  let R : Matrix (Fin 3) (Fin 4) ℚ :=
    Matrix.of fun k j => ((![0, 1, 2] k : ℚ) + (![0, 1, 2, 3] j : ℚ)) ^ 3
  have hfac :
      (powerEvalMatrix 3 ![0, 0, 1, 2] ![0, 1, 2, 3] : Matrix (Fin 4) (Fin 4) ℚ) = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [powerEvalMatrix, L, R, f, Matrix.mul_apply, Fin.sum_univ_three]
  have hle : (L * R).rank ≤ 3 := calc
    (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card (Fin 3) := Matrix.rank_le_card_width L
    _ = 3 := by simp
  rw [hfac]
  omega

/-- Break test 2: lowering depth from `3` to `2` on the same `4 × 4` grid caps rank at `3 < 4`. -/
theorem break_degree_drop_rank_le :
    (Matrix.of fun i j : Fin 4 => (((i : ℕ) : ℚ) + ((j : ℕ) : ℚ)) ^ 2).rank ≤ 3 := by
  let L : Matrix (Fin 4) (Fin 3) ℚ :=
    Matrix.of fun i k => (((i : ℕ) : ℚ) ^ (k : ℕ)) * ((Nat.choose 2 k.val : ℕ) : ℚ)
  let R : Matrix (Fin 3) (Fin 4) ℚ :=
    Matrix.of fun k j => ((j : ℕ) : ℚ) ^ (2 - k.val)
  have hfac : (Matrix.of fun i j : Fin 4 => (((i : ℕ) : ℚ) + ((j : ℕ) : ℚ)) ^ 2) = L * R := by
    ext i j
    simp [L, R, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [hfac]
  calc
    (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card (Fin 3) := Matrix.rank_le_card_width L
    _ = 3 := by simp

end KBL.AbpPowerEvalRank

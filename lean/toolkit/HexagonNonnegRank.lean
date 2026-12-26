import Mathlib

/-!
# Brick 2mh: Regular hexagon slack matrix nonnegative rank (≤ 5, tensor ≤ 25, algebraic rank ≤ 3)

Need evidence [R]: pnp hub nonnegative-rank family under parent `08925d510c7a`
("Multiplicativity of nonnegative rank under tensoring: caps amplification for
extended-formulation lower bounds"):
- `e115f44cbc40` (prove drafted L2 t0 r1 60p): Upper bound `rank+(S) ≤ 5` via an
  explicit nonnegative factorization of the regular hexagon slack matrix (Gouveia–Parrilo–Thomas 2013).
- `4953f394d860` (prove drafted L2 t0 r1 60p): Baseline `rank+(S ⊗ S) ≤ 25` via
  the Kronecker product of two size-5 nonnegative factorizations.
- `d50d615f2504` (prove drafted L2 t0 r1 30p): General rank floor `U * V = A → A.rank ≤ a`.

Quoted formal statements (data only; theorem statements unchanged):
- `e115f44cbc40`:
    let S : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i);
    ∃ U : Matrix (Fin 6) (Fin 5) ℚ, ∃ V : Matrix (Fin 5) (Fin 6) ℚ,
      (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ U * V = S
- `4953f394d860`:
    let S : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i);
    ∃ W : Matrix (Fin 6 × Fin 6) (Fin 5 × Fin 5) ℚ, ∃ X : Matrix (Fin 5 × Fin 5) (Fin 6 × Fin 6) ℚ,
      (∀ i k, 0 ≤ W i k) ∧ (∀ k j, 0 ≤ X k j) ∧ W * X = Matrix.kroneckerMap (fun x y => x * y) S S
- `d50d615f2504`:
    ∀ (m n a : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (U : Matrix (Fin m) (Fin a) ℚ)
      (V : Matrix (Fin a) (Fin n) ℚ), U * V = A → A.rank ≤ a

DMP / PDL IM frame (verbose IM):
- SAY: The 6×6 regular hexagon slack matrix `S i j = ![0, 0, 1, 2, 2, 1] (j - i)` admits an
  exact nonnegative factorization `U * V = S` through `Fin 5` with entries in `{0, 1, 2}`
  (obtained by lifting the hexagon `{x, y, x - y ∈ [-1, 1]}` to a 5-facet 3D polytope with
  two lower bounds `l₁ = 0, l₂ = y` and three upper bounds `u₁ = 1 - x + y, u₂ = 1 + x,
  u₃ = (1 + y)/2` on the auxiliary coordinate `z`, eliminating `z` to yield `2 × 3 = 6`
  facet inequalities). Tensoring `U ⊗ U` and `V ⊗ V` via `Matrix.mul_kronecker_mul` gives
  a nonnegative rank-25 factorization of `S ⊗ S`. Algebraically, `U * V = A` forces
  `A.rank ≤ a` via `Matrix.rank_mul_le_left` and `Matrix.rank_le_width`.
- COUNT: 6×5 + 5×6 = 60 rational entries in `{0, 1, 2}`; 36 matrix product entries; 25 tensor
  rank-1 terms; 3 algebraic rank terms in the signed break factorization.
- WHY-LINKS:
  1. [phase 0, 1.0] Explicit integer-entry `U_hex : Matrix (Fin 6) (Fin 5) ℚ` and
     `V_hex : Matrix (Fin 5) (Fin 6) ℚ`, entrywise `≥ 0`, `U_hex * V_hex = hexSlack`
     checked by finite case split + `norm_num`.
  2. [phase 0, 1.0] General `kronecker_nonneg_factor` combines `mul_nonneg` and
     `Matrix.mul_kronecker_mul` to lift any nonnegative factorization to its Kronecker product.
  3. [phase 0, 1.0] General `rank_le_of_mul_eq` proves `A.rank ≤ a` from `U * V = A`.
  4. [phase 0, 1.0] Break test `break_signed_rank3` exhibits a signed 6×3 × 3×6 factorization
     `U3 * V3 = hexSlack` (proving `hexSlack.rank ≤ 3`) where `U3 0 1 = -1 < 0`, showing
     nonnegativity is the constraint separating `rank(S) ≤ 3` from `rank+(S) = 5`.
- TICKS: `hexSlack`, `U_hex`, `V_hex`, `U_hex_nonneg`, `V_hex_nonneg`,
  `U_hex_mul_V_hex`, `hex_nonneg_rank_le_five`, `kronecker_nonneg_factor`,
  `hex_tensor_nonneg_rank_le_25`, `rank_le_of_mul_eq`, `U3_signed`, `V3_signed`,
  `break_signed_rank3`.
- BREAK: Dropping nonnegativity collapses the factorization width from 5 to 3 (`U3_signed * V3_signed = hexSlack`,
  `hexSlack.rank ≤ 3`, with `U3_signed 0 1 = -1 < 0`).
- Source: Gouveia, Parrilo, Thomas (2013), *Lifts of Convex Sets and Cone Factorizations*;
  Fiorini, Kaibel, Pashkovich, Theis (2013). Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.HexagonNonnegRank

open scoped BigOperators

/-- The 6×6 slack matrix of the regular hexagon `{x, y, x - y ∈ [-1, 1]}`. -/
def hexSlack : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i)

/-- Explicit nonnegative left factor `U : Matrix (Fin 6) (Fin 5) ℚ` with entries in `{0, 1, 2}`. -/
def U_hex : Matrix (Fin 6) (Fin 5) ℚ :=
  !![0, 1, 1, 0, 0;
     0, 2, 0, 0, 1;
     0, 1, 0, 1, 0;
     1, 0, 0, 1, 0;
     2, 0, 0, 0, 1;
     1, 0, 1, 0, 0]

/-- Explicit nonnegative right factor `V : Matrix (Fin 5) (Fin 6) ℚ` with entries in `{0, 1, 2}`. -/
def V_hex : Matrix (Fin 5) (Fin 6) ℚ :=
  !![0, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 1;
     0, 0, 1, 2, 1, 0;
     2, 1, 0, 0, 0, 1;
     1, 0, 0, 1, 0, 0]

theorem U_hex_nonneg : ∀ i k, 0 ≤ U_hex i k := by
  intro i k
  fin_cases i <;> fin_cases k <;> norm_num [U_hex]

theorem V_hex_nonneg : ∀ k j, 0 ≤ V_hex k j := by
  intro k j
  fin_cases k <;> fin_cases j <;> norm_num [V_hex]

theorem U_hex_mul_V_hex : U_hex * V_hex = hexSlack := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U_hex, V_hex, hexSlack, Matrix.mul_apply, Fin.sum_univ_five] <;>
    norm_num

/-- Target `e115f44cbc40` (60p): `rank+(S) ≤ 5` for the regular hexagon slack matrix. -/
theorem hex_nonneg_rank_le_five :
    let S : Matrix (Fin 6) (Fin 6) ℚ :=
      Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i)
    ∃ U : Matrix (Fin 6) (Fin 5) ℚ, ∃ V : Matrix (Fin 5) (Fin 6) ℚ,
      (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ U * V = S :=
  ⟨U_hex, V_hex, U_hex_nonneg, V_hex_nonneg, U_hex_mul_V_hex⟩

/-- General tensor-product multiplicativity for nonnegative factorizations over `ℚ`. -/
theorem kronecker_nonneg_factor
    {m₁ n₁ r₁ m₂ n₂ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    {A : Matrix m₁ n₁ ℚ} {U₁ : Matrix m₁ r₁ ℚ} {V₁ : Matrix r₁ n₁ ℚ}
    {B : Matrix m₂ n₂ ℚ} {U₂ : Matrix m₂ r₂ ℚ} {V₂ : Matrix r₂ n₂ ℚ}
    (hU₁ : ∀ i k, 0 ≤ U₁ i k) (hV₁ : ∀ k j, 0 ≤ V₁ k j) (h₁ : U₁ * V₁ = A)
    (hU₂ : ∀ i k, 0 ≤ U₂ i k) (hV₂ : ∀ k j, 0 ≤ V₂ k j) (h₂ : U₂ * V₂ = B) :
    (∀ i k, 0 ≤ Matrix.kroneckerMap (· * ·) U₁ U₂ i k) ∧
    (∀ k j, 0 ≤ Matrix.kroneckerMap (· * ·) V₁ V₂ k j) ∧
    Matrix.kroneckerMap (· * ·) U₁ U₂ * Matrix.kroneckerMap (· * ·) V₁ V₂ =
      Matrix.kroneckerMap (· * ·) A B := by
  refine ⟨?_, ?_, ?_⟩
  · intro i k
    exact mul_nonneg (hU₁ i.1 k.1) (hU₂ i.2 k.2)
  · intro k j
    exact mul_nonneg (hV₁ k.1 j.1) (hV₂ k.2 j.2)
  · rw [← Matrix.mul_kronecker_mul, h₁, h₂]

/-- Target `4953f394d860` (60p): `rank+(S ⊗ S) ≤ 25` for the Kronecker square of the hexagon. -/
theorem hex_tensor_nonneg_rank_le_25 :
    let S : Matrix (Fin 6) (Fin 6) ℚ :=
      Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i)
    ∃ W : Matrix (Fin 6 × Fin 6) (Fin 5 × Fin 5) ℚ,
    ∃ X : Matrix (Fin 5 × Fin 5) (Fin 6 × Fin 6) ℚ,
      (∀ i k, 0 ≤ W i k) ∧ (∀ k j, 0 ≤ X k j) ∧
      W * X = Matrix.kroneckerMap (fun x y => x * y) S S :=
  ⟨Matrix.kroneckerMap (· * ·) U_hex U_hex,
   Matrix.kroneckerMap (· * ·) V_hex V_hex,
   kronecker_nonneg_factor U_hex_nonneg V_hex_nonneg U_hex_mul_V_hex
     U_hex_nonneg V_hex_nonneg U_hex_mul_V_hex⟩

/-- Target `d50d615f2504` (30p): any factorization `U * V = A` through `Fin a` forces `A.rank ≤ a`. -/
theorem rank_le_of_mul_eq :
    ∀ (m n a : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
      (U : Matrix (Fin m) (Fin a) ℚ) (V : Matrix (Fin a) (Fin n) ℚ),
      U * V = A → A.rank ≤ a := by
  intro m n a A U V hUV
  rw [← hUV]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_width U)

/-- Signed 6×3 left factor of `hexSlack` from `S i j = 1 + a_i x_j + b_i y_j`. -/
def U3_signed : Matrix (Fin 6) (Fin 3) ℚ :=
  !![1, -1,  0;
     1,  0, -1;
     1,  1, -1;
     1,  1,  0;
     1,  0,  1;
     1, -1,  1]

/-- Signed 3×6 right factor of `hexSlack` from the 6 hexagon vertices in `ℝ²`. -/
def V3_signed : Matrix (Fin 3) (Fin 6) ℚ :=
  !![1, 1, 1,  1,  1,  1;
     1, 1, 0, -1, -1,  0;
     0, 1, 1,  0, -1, -1]

/-- BREAK: Dropping nonnegativity drops factorization width from 5 to 3
(`hexSlack.rank ≤ 3`, while `U3_signed 0 1 = -1 < 0`). -/
theorem break_signed_rank3 :
    U3_signed * V3_signed = hexSlack ∧ hexSlack.rank ≤ 3 ∧ U3_signed 0 1 < 0 := by
  have hmul : U3_signed * V3_signed = hexSlack := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U3_signed, V3_signed, hexSlack, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  refine ⟨hmul, rank_le_of_mul_eq 6 6 3 hexSlack U3_signed V3_signed hmul, ?_⟩
  norm_num [U3_signed]

end KBL.HexagonNonnegRank

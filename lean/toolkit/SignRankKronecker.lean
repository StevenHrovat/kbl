import Mathlib

/-!
# SignRankKronecker: Sign-rank Kronecker submultiplicativity and Sylvester Hadamard upper bounds (KBL toolkit, brick 2mn)

Need evidence [R]: pnp hub rows under parent `fbaae72b092c` ("Exact sign-rank of small
inner-product matrices tests whether Forster's 2^(m/2) bound is tight"):
- `0ec05526b5e2` (prove drafted L2 t0 r1 60p): Classical: sign-rank is submultiplicative
  under the Kronecker product (tensor the vectors).
- `3fae5ed05754` (prove drafted L2 t0 r1 30p): Small case: the 2×2 Hadamard matrix has
  an integer sign realization in dimension 2 (`realZ 1 2`).
- `6fc16cb72ad8` (prove drafted L2 t0 r1 30p): Classical: the 4×4 Hadamard matrix has
  sign-rank at most 3; explicit integer vectors in dimension 3 (`realZ 2 3`).
- `53e0dcf4e0e1` (prove drafted L2 t0 r1 60p): Upper bound: `H_4 = H_2 ⊗ H_2` has an
  integer sign realization in dimension 9 (`realZ 4 9`).
- `08dcda1ad409` (prove drafted L2 t0 r1 60p): Upper bound: `H_5 = H_2 ⊗ H_3` has an
  integer sign realization in dimension 18 (`realZ 5 18`).

Companion to brick `2mm` (`CoverHalfspaceSignRank.lean`), which supplies the lower-bound
side (`¬ realR (d + 1) d`) under the same parent `fbaae72b092c`.

DMP / PDL IM frame (verbose IM):
- SAY: Sign-rank is submultiplicative under Kronecker (tensor) product over both `ℝ` and
  `ℤ`; combining explicit integer realizations `realZ 1 2` for `H_1` and `realZ 2 3` for
  `H_2` with `ip (n + m) x y = ip n (x % 2^n) (y % 2^n) * ip m (x / 2^n) (y / 2^n)` yields
  `realZ 3 6`, `realZ 4 9`, and `realZ 5 18` by pure tensor composition.
- COUNT:
  - Base cases: `H_1` (2×2) in dim 2; `H_2` (4×4) in dim 3 with integer coordinates in
    `{-5, -3, -1, 0, 1, 5}`.
  - Tensor products: `(1,2) ⊗ (2,3) ↦ (3,6)`; `(2,3) ⊗ (2,3) ↦ (4,9)`;
    `(2,3) ⊗ (3,6) ↦ (5,18)`.
  - Block check: plain linear-algebraic tensoring; no ETM, vII, vBox, or vAPI claimed.
- WHY-LINKS:
  1. [phase 0, 1.0] Tensor product of inner products factors:
     `∑ k : Fin d × Fin e, (u1 a k.1 * u2 c k.2) * (v1 b k.1 * v2 f k.2)
       = (∑ i, u1 a i * v1 b i) * (∑ j, u2 c j * v2 f j)`.
  2. [phase 0, 1.0] Multiplying two strictly positive reals (or integers) stays strictly
     positive (`mul_pos`), giving general Kronecker submultiplicativity (`0ec05526b5e2`).
  3. [phase 0, 1.0] Splitting bit index `Fin (n + m)` via `Fin.sum_univ_add` and
     `Nat.testBit_mod_two_pow` / `Nat.testBit_div_two_pow` shows `ip (n + m)` is the
     Kronecker product of `ip n` and `ip m`.
  4. [phase 0, 1.0] `realZ_kronecker` composes `realZ n d` and `realZ m e` into
     `realZ (n + m) (d * e)` via `finProdFinEquiv`.
  5. [phase 0, 1.0] Explicit integer witnesses close `realZ 1 2` and `realZ 2 3`;
     `realZ_kronecker` closes `realZ 3 6`, `realZ 4 9`, and `realZ 5 18`.
- TICKS: `ip`, `realZ`, `realR`, `kronecker_inner_real`, `kronecker_inner_int`,
  `signRank_kronecker_real`, `ip_add_split`, `realZ_kronecker`, `realZ_one_two`,
  `realZ_two_three`, `realZ_three_six`, `realZ_four_nine`, `realZ_five_eighteen`,
  `realZ_imp_realR`, `hub_0ec05526b5e2`, `hub_3fae5ed05754`, `hub_6fc16cb72ad8`,
  `hub_53e0dcf4e0e1`, `hub_08dcda1ad409`, `break_not_realZ_one_one`.
- BREAK: `¬ realZ 1 1` — the 2×2 Hadamard matrix admits no 1-dimensional integer sign
  realization (product of diagonal signs vs off-diagonal signs), showing `realZ 1 2` is sharp.
- Source: Classical sign-rank Kronecker submultiplicativity and Sylvester Hadamard matrix
  construction. Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.SignRankKronecker

open scoped BigOperators

/-- Inner-product character: `(-1)` to the popcount of the bitwise AND on the low `n` bits.
Matches the hub `ip` of `fbaae72b092c` children byte-for-byte in meaning. -/
def ip (n x y : ℕ) : ℤ :=
  (-1) ^ (Finset.univ.filter
    (fun i : Fin n => x.testBit i.val = true ∧ y.testBit i.val = true)).card

/-- Integer sign realization of the `2^n × 2^n` Sylvester Hadamard matrix in dimension `d`. -/
def realZ (n d : ℕ) : Prop :=
  ∃ u v : Fin (2 ^ n) → Fin d → ℤ,
    ∀ x y : Fin (2 ^ n), LT.lt 0 (ip n x.val y.val * ∑ k, u x k * v y k)

/-- Real sign realization of the `2^n × 2^n` Sylvester Hadamard matrix in dimension `d`. -/
def realR (n d : ℕ) : Prop :=
  ∃ u v : Fin (2 ^ n) → Fin d → ℝ,
    ∀ x y : Fin (2 ^ n), LT.lt 0 ((ip n x.val y.val : ℝ) * ∑ k, u x k * v y k)

/-- Inner product of tensor-product vectors factors over `ℝ`. -/
theorem kronecker_inner_real {d e : ℕ} (a b : Fin d → ℝ) (c f : Fin e → ℝ) :
    (∑ k : Fin d × Fin e, (a k.1 * c k.2) * (b k.1 * f k.2)) =
      (∑ i : Fin d, a i * b i) * (∑ j : Fin e, c j * f j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Inner product of tensor-product vectors factors over `ℤ`. -/
theorem kronecker_inner_int {d e : ℕ} (a b : Fin d → ℤ) (c f : Fin e → ℤ) :
    (∑ k : Fin d × Fin e, (a k.1 * c k.2) * (b k.1 * f k.2)) =
      (∑ i : Fin d, a i * b i) * (∑ j : Fin e, c j * f j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- General submultiplicativity of real sign-rank under Kronecker product. -/
theorem signRank_kronecker_real {α β γ δ : Type}
    (M : α → β → ℤ) (N : γ → δ → ℤ) (d e : ℕ)
    (hM : ∃ u : α → Fin d → ℝ, ∃ v : β → Fin d → ℝ,
      ∀ a b, LT.lt 0 ((M a b : ℝ) * ∑ k, u a k * v b k))
    (hN : ∃ u : γ → Fin e → ℝ, ∃ v : δ → Fin e → ℝ,
      ∀ a b, LT.lt 0 ((N a b : ℝ) * ∑ k, u a k * v b k)) :
    ∃ U : α × γ → Fin d × Fin e → ℝ, ∃ V : β × δ → Fin d × Fin e → ℝ,
      ∀ p q, LT.lt 0 ((M p.1 q.1 : ℝ) * (N p.2 q.2 : ℝ) * ∑ k, U p k * V q k) := by
  rcases hM with ⟨uM, vM, hM⟩
  rcases hN with ⟨uN, vN, hN⟩
  refine ⟨fun p k => uM p.1 k.1 * uN p.2 k.2, fun q k => vM q.1 k.1 * vN q.2 k.2, fun p q => ?_⟩
  rw [kronecker_inner_real]
  have h1 := hM p.1 q.1
  have h2 := hN p.2 q.2
  have hprod : 0 < ((M p.1 q.1 : ℝ) * ∑ i, uM p.1 i * vM q.1 i) *
      ((N p.2 q.2 : ℝ) * ∑ j, uN p.2 j * vN q.2 j) := mul_pos h1 h2
  convert hprod using 1
  ring

/-- Bit-splitting factorization of the Sylvester Hadamard character `ip`:
`ip (n + m) x y = ip n (x % 2^n) (y % 2^n) * ip m (x / 2^n) (y / 2^n)`. -/
theorem ip_add_split (n m x y : ℕ) :
    ip (n + m) x y = ip n (x % 2 ^ n) (y % 2 ^ n) * ip m (x / 2 ^ n) (y / 2 ^ n) := by
  unfold ip
  rw [← pow_add]
  congr 1
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.coe_castAdd, Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.coe_natAdd, Nat.testBit_div_two_pow, Nat.add_comm]

/-- Integer sign realizations of Sylvester Hadamard matrices compose under Kronecker product. -/
theorem realZ_kronecker {n m d e : ℕ} (h1 : realZ n d) (h2 : realZ m e) :
    realZ (n + m) (d * e) := by
  rcases h1 with ⟨u1, v1, h1⟩
  rcases h2 with ⟨u2, v2, h2⟩
  have hpow : ∀ z : Fin (2 ^ (n + m)), z.val / 2 ^ n < 2 ^ m := fun z => by
    have hlt : z.val < 2 ^ (n + m) := z.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add, Nat.add_comm m n]
    exact hlt
  let x1 : Fin (2 ^ (n + m)) → Fin (2 ^ n) := fun x =>
    ⟨x.val % 2 ^ n, Nat.mod_lt x.val (Nat.two_pow_pos n)⟩
  let x2 : Fin (2 ^ (n + m)) → Fin (2 ^ m) := fun x => ⟨x.val / 2 ^ n, hpow x⟩
  refine ⟨fun x k => u1 (x1 x) (finProdFinEquiv.symm k).1 * u2 (x2 x) (finProdFinEquiv.symm k).2,
          fun y k => v1 (x1 y) (finProdFinEquiv.symm k).1 * v2 (x2 y) (finProdFinEquiv.symm k).2,
          fun x y => ?_⟩
  have hsum : (∑ k : Fin (d * e),
      (u1 (x1 x) (finProdFinEquiv.symm k).1 * u2 (x2 x) (finProdFinEquiv.symm k).2) *
      (v1 (x1 y) (finProdFinEquiv.symm k).1 * v2 (x2 y) (finProdFinEquiv.symm k).2)) =
      (∑ i : Fin d, u1 (x1 x) i * v1 (x1 y) i) * (∑ j : Fin e, u2 (x2 x) j * v2 (x2 y) j) := by
    rw [← kronecker_inner_int]
    exact Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin d × Fin e => (u1 (x1 x) p.1 * u2 (x2 x) p.2) * (v1 (x1 y) p.1 * v2 (x2 y) p.2))
  rw [hsum, ip_add_split n m x.val y.val]
  have hp := mul_pos (h1 (x1 x) (x1 y)) (h2 (x2 x) (x2 y))
  convert hp using 1
  ring

/-- Base case: `H_1` (2×2) has an integer sign realization in dimension 2. -/
theorem realZ_one_two : realZ 1 2 := by
  refine ⟨fun x k => ip 1 x.val k.val, fun y k => if y = k then 1 else 0, ?_⟩
  decide

/-- Explicit 3D integer witness for `H_2` (4×4): row vectors `u2`. -/
def uH2 : Fin 4 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![ 1,  0,  0]
  | ⟨1, _⟩ => ![ 0,  1,  0]
  | ⟨2, _⟩ => ![ 0,  0,  1]
  | ⟨3, _⟩ => ![-3, -1,  1]

/-- Explicit 3D integer witness for `H_2` (4×4): column vectors `v2`. -/
def vH2 : Fin 4 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![1,  1,  5]
  | ⟨1, _⟩ => ![1, -1,  1]
  | ⟨2, _⟩ => ![1,  1, -1]
  | ⟨3, _⟩ => ![1, -5, -1]

/-- Base case: `H_2` (4×4) has an integer sign realization in dimension 3. -/
theorem realZ_two_three : realZ 2 3 := by
  refine ⟨uH2, vH2, ?_⟩
  decide

/-- Derived upper bound: `H_3 = H_1 ⊗ H_2` has an integer sign realization in dimension 6. -/
theorem realZ_three_six : realZ 3 6 :=
  realZ_kronecker realZ_one_two realZ_two_three

/-- Derived upper bound: `H_4 = H_2 ⊗ H_2` has an integer sign realization in dimension 9. -/
theorem realZ_four_nine : realZ 4 9 :=
  realZ_kronecker realZ_two_three realZ_two_three

/-- Derived upper bound: `H_5 = H_2 ⊗ H_3` has an integer sign realization in dimension 18. -/
theorem realZ_five_eighteen : realZ 5 18 :=
  realZ_kronecker realZ_two_three realZ_three_six

/-- Any integer sign realization induces a real sign realization of the same dimension. -/
theorem realZ_imp_realR {n d : ℕ} (h : realZ n d) : realR n d := by
  rcases h with ⟨u, v, h⟩
  refine ⟨fun x k => (u x k : ℝ), fun y k => (v y k : ℝ), fun x y => ?_⟩
  have hxy : ((0 : ℤ) : ℝ) < ((ip n x.val y.val * ∑ k, u x k * v y k : ℤ) : ℝ) :=
    Int.cast_lt.mpr (h x y)
  simpa using hxy

/-- Exact hub statement for row `0ec05526b5e2`. -/
theorem hub_0ec05526b5e2 :
    ∀ {α β γ δ : Type} (M : α → β → ℤ) (N : γ → δ → ℤ) (d e : ℕ),
      (∃ u : α → Fin d → ℝ, ∃ v : β → Fin d → ℝ,
        ∀ a b, LT.lt 0 ((M a b : ℝ) * ∑ k, u a k * v b k)) →
      (∃ u : γ → Fin e → ℝ, ∃ v : δ → Fin e → ℝ,
        ∀ a b, LT.lt 0 ((N a b : ℝ) * ∑ k, u a k * v b k)) →
      ∃ U : α × γ → Fin d × Fin e → ℝ, ∃ V : β × δ → Fin d × Fin e → ℝ,
        ∀ p q, LT.lt 0 ((M p.1 q.1 : ℝ) * (N p.2 q.2 : ℝ) * ∑ k, U p k * V q k) :=
  fun M N d e hM hN => signRank_kronecker_real M N d e hM hN

/-- Exact hub statement for row `3fae5ed05754`. -/
theorem hub_3fae5ed05754 : realZ 1 2 := realZ_one_two

/-- Exact hub statement for row `6fc16cb72ad8`. -/
theorem hub_6fc16cb72ad8 : realZ 2 3 := realZ_two_three

/-- Exact hub statement for row `53e0dcf4e0e1`. -/
theorem hub_53e0dcf4e0e1 : realZ 4 9 := realZ_four_nine

/-- Exact hub statement for row `08dcda1ad409`. -/
theorem hub_08dcda1ad409 : realZ 5 18 := realZ_five_eighteen

/-- Break / sharpness test: `H_1` (2×2) has no 1D integer sign realization, so `realZ 1 2`
is sharp. -/
theorem break_not_realZ_one_one : ¬ realZ 1 1 := by
  rintro ⟨u, v, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  have hip00 : ip 1 0 0 = 1 := by decide
  have hip01 : ip 1 0 1 = 1 := by decide
  have hip10 : ip 1 1 0 = 1 := by decide
  have hip11 : ip 1 1 1 = -1 := by decide
  simp only [Fin.val_zero, Fin.val_one, Fin.sum_univ_one, hip00, hip01, hip10, hip11,
    one_mul, neg_one_mul] at h00 h01 h10 h11
  have hprod : 0 < (u 0 0 * v 0 0) * (u 0 0 * v 1 0) * (u 1 0 * v 0 0) * (-(u 1 0 * v 1 0)) :=
    mul_pos (mul_pos (mul_pos h00 h01) h10) h11
  have hsq : (u 0 0 * v 0 0) * (u 0 0 * v 1 0) * (u 1 0 * v 0 0) * (-(u 1 0 * v 1 0)) =
      -((u 0 0 * u 1 0 * v 0 0 * v 1 0) ^ 2) := by ring
  rw [hsq] at hprod
  have hnonneg : 0 ≤ (u 0 0 * u 1 0 * v 0 0 * v 1 0) ^ 2 := sq_nonneg _
  linarith

end KBL.SignRankKronecker

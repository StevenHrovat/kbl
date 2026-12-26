import Mathlib

/-!
# CyclicTridiagDet: Closed form for cyclic tridiagonal determinants over any CommRing
(KBL toolkit, brick 2mv)

Need evidence: pnp hub row `d18d8b2d750a` (prove drafted L2 t0 r1 60p, `assemble_ready`,
owner `lead-equal`, parent `0a0e6b549e82`, children `13c99e46afd7`, `776cf4651120`):
- Ask: "Closed form: with rs=b^2 and n at least 3, the cyclic tridiagonal det with diagonal r+s
  is r^n+s^n-2(-b)^n. Define the continuant by recursion, apply the periodic expansion and the
  Lucas identity (linked rows)."
- Feeds `0a0e6b549e82`: the closed form `det C_n = r^n + s^n - 2(-b)^n` the question asks.

DMP / PDL IM frame (verbose IM):
- SAY: For any commutative ring `R`, any `a, b : R`, and any `m : ℕ`, the `(m + 3) × (m + 3)`
  cyclic tridiagonal matrix `C_{m+3}(a, b)` satisfies the periodic Laplace expansion
  `det C_{m+3}(a, b) = a * det T_{m+2}(a, b) - 2 * b^2 * det T_{m+1}(a, b) - 2 * (-b)^(m+3)`,
  where `T_n(a, b)` is the non-cyclic tridiagonal matrix. Its determinant satisfies the
  continuant recurrence `det T_{n+2} = a * det T_{n+1} - b^2 * det T_n`. When `a = r + s`
  and `r * s = b^2`, `det T_n = ∑_{k=0}^n r^k s^{n-k}` (geometric sum, division-free in any
  `CommRing`), and the Lucas-type identity
  `(r + s) * geomSum(m+2) - 2 * (r * s) * geomSum(m+1) = r^(m+3) + s^(m+3)`
  yields `det C_n = r^n + s^n - 2 * (-b)^n` for all `3 ≤ n`.
- COUNT: 3 nonzero entries in row 0 of `C_{m+3}` (`j = 0, 1, last`); 2 nonzero entries in col 0
  of each off-diagonal cofactor (`i = 0, last`); triangular cofactors have `b` on all `m + 1`
  diagonal entries.
- WHY-LINKS:
  1. `det_tridiag_succ_succ`: Laplace expansion along row 0 then col 0 gives the continuant
     recurrence for `tridiag`.
  2. `det_tridiag_eq_geomSum`: strong induction matches `det T_n(r + s, b)` to `geomSum r s n`.
  3. `lucas_geomSum`: division-free telescoping identity for `r^(m+3) + s^(m+3)`.
  4. `det_cyclicTridiag`: row-0 / col-0 expansion + lower/upper triangular `b^(m+1)` cofactors.
  5. `hub_d18d8b2d750a`: exact hub statement for `d18d8b2d750a`.
- BREAK: `break_n_eq_two` (fails at `n = 2`, showing `3 ≤ n` is necessary),
  `break_rs_ne_b_sq` (fails when `r * s ≠ b ^ 2`).
- Block check: Mathlib only; no hub imports; no ETM/vII/vBox/vAPI claimed. Created with AI assistance.
-/

namespace KBL.CyclicTridiagDet

open scoped BigOperators

/-- Non-cyclic `n × n` tridiagonal matrix with diagonal `a` and super/sub-diagonal `b`. -/
def tridiag {R : Type*} [Zero R] (a b : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i = j then a
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then b
    else 0

/-- Cyclic `n × n` tridiagonal matrix with diagonal `a` and cyclic neighbor entries `b`. -/
def cyclicTridiag {R : Type*} [Zero R] (a b : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i = j then a
    else if ((i : ℕ) + 1) % n = (j : ℕ) ∨ ((j : ℕ) + 1) % n = (i : ℕ) then b
    else 0

/-- Division-free geometric sum `∑_{k=0}^n r^k s^{n-k}` in any commutative ring. -/
def geomSum {R : Type*} [CommRing R] (r s : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), r ^ k * s ^ (n - k)

lemma geomSum_zero {R : Type*} [CommRing R] (r s : R) : geomSum r s 0 = 1 := by
  simp [geomSum]

lemma geomSum_one {R : Type*} [CommRing R] (r s : R) : geomSum r s 1 = r + s := by
  simp [geomSum, Finset.sum_range_succ, add_comm]

lemma geomSum_succ {R : Type*} [CommRing R] (r s : R) (n : ℕ) :
    geomSum r s (n + 1) = r ^ (n + 1) + s * geomSum r s n := by
  unfold geomSum
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  rw [hsub, pow_succ]
  ring

lemma geomSum_succ_alt {R : Type*} [CommRing R] (r s : R) (n : ℕ) :
    geomSum r s (n + 1) = s ^ (n + 1) + r * geomSum r s n := by
  unfold geomSum
  rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hsub : n + 1 - (k + 1) = n - k := by omega
  rw [hsub, pow_succ]
  ring

lemma geomSum_recurrence {R : Type*} [CommRing R] (r s : R) (n : ℕ) :
    geomSum r s (n + 2) = (r + s) * geomSum r s (n + 1) - r * s * geomSum r s n := by
  have h1 := geomSum_succ r s (n + 1)
  calc
    geomSum r s (n + 2) = r ^ (n + 2) + s * geomSum r s (n + 1) := h1
    _ = r * (r ^ (n + 1) + s * geomSum r s n) + s * geomSum r s (n + 1) -
          r * s * geomSum r s n := by ring
    _ = r * geomSum r s (n + 1) + s * geomSum r s (n + 1) - r * s * geomSum r s n := by
          rw [← geomSum_succ r s n]
    _ = (r + s) * geomSum r s (n + 1) - r * s * geomSum r s n := by ring

lemma lucas_geomSum {R : Type*} [CommRing R] (r s : R) (n : ℕ) :
    (r + s) * geomSum r s (n + 1) - 2 * (r * s) * geomSum r s n = r ^ (n + 2) + s ^ (n + 2) := by
  have h1 := geomSum_succ r s (n + 1)
  have h3 := geomSum_recurrence r s n
  have h4 : r * geomSum r s (n + 1) + s * geomSum r s (n + 1) - 2 * (r * s) * geomSum r s n =
      (geomSum r s (n + 2) - r * s * geomSum r s n) := by
    rw [h3]; ring
  have h5 : geomSum r s (n + 2) - r * s * geomSum r s n = r ^ (n + 2) + s ^ (n + 2) := by
    rw [h1, geomSum_succ_alt r s n]
    ring
  calc
    (r + s) * geomSum r s (n + 1) - 2 * (r * s) * geomSum r s n
      = r * geomSum r s (n + 1) + s * geomSum r s (n + 1) - 2 * (r * s) * geomSum r s n := by ring
    _ = geomSum r s (n + 2) - r * s * geomSum r s n := h4
    _ = r ^ (n + 2) + s ^ (n + 2) := h5

lemma tridiag_eq_zero {R : Type*} [Zero R] {a b : R} {n : ℕ} {i j : Fin n}
    (h1 : (i : ℕ) ≠ (j : ℕ)) (h2 : (i : ℕ) + 1 ≠ (j : ℕ)) (h3 : (j : ℕ) + 1 ≠ (i : ℕ)) :
    tridiag a b n i j = 0 := by
  unfold tridiag
  rw [Matrix.of_apply, ite_eq_right (by intro h; exact h1 (congrArg Fin.val h)),
    ite_eq_right (by rintro (h | h); exact h2 h; exact h3 h)]

lemma cyclicTridiag_eq_b {R : Type*} [Zero R] {a b : R} {n : ℕ} {i j : Fin n}
    (hne : (i : ℕ) ≠ (j : ℕ))
    (hadj : ((i : ℕ) + 1) % n = (j : ℕ) ∨ ((j : ℕ) + 1) % n = (i : ℕ)) :
    cyclicTridiag a b n i j = b := by
  unfold cyclicTridiag
  rw [Matrix.of_apply, ite_eq_right (by intro h; exact hne (congrArg Fin.val h)), ite_eq_left hadj]

lemma cyclicTridiag_eq_zero {R : Type*} [Zero R] {a b : R} {n : ℕ} {i j : Fin n}
    (hne : (i : ℕ) ≠ (j : ℕ))
    (h1 : ((i : ℕ) + 1) % n ≠ (j : ℕ)) (h2 : ((j : ℕ) + 1) % n ≠ (i : ℕ)) :
    cyclicTridiag a b n i j = 0 := by
  unfold cyclicTridiag
  rw [Matrix.of_apply, ite_eq_right (by intro h; exact hne (congrArg Fin.val h)),
    ite_eq_right (by rintro (h | h); exact h1 h; exact h2 h)]

lemma succAbove_one_zero (n : ℕ) : ((Fin.succ 0 : Fin (n + 2)).succAbove 0 : ℕ) = 0 := by
  simp [Fin.succAbove]

lemma succAbove_one_succ {n : ℕ} (j : Fin n) :
    ((Fin.succ 0 : Fin (n + 2)).succAbove j.succ : ℕ) = (j : ℕ) + 2 := by
  simp [Fin.succAbove]

lemma det_tridiag_zero {R : Type*} [CommRing R] (a b : R) :
    (tridiag a b 0).det = 1 := by
  simp [Matrix.det_isEmpty]

lemma det_tridiag_one {R : Type*} [CommRing R] (a b : R) :
    (tridiag a b 1).det = a := by
  simp [tridiag, Matrix.det_unique]

lemma tridiag_submatrix_succ {R : Type*} [Zero R] (a b : R) (n : ℕ) :
    (tridiag a b (n + 1)).submatrix Fin.succ Fin.succ = tridiag a b n := by
  ext i j
  simp [tridiag, Fin.ext_iff]

lemma det_tridiag_succ_succ {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (tridiag a b (n + 2)).det =
      a * (tridiag a b (n + 1)).det - b ^ 2 * (tridiag a b n).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ i : Fin n, (-1 : R) ^ ((i.succ.succ : Fin (n + 2)) : ℕ) *
      tridiag a b (n + 2) 0 i.succ.succ *
      ((tridiag a b (n + 2)).submatrix Fin.succ i.succ.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h0 : tridiag a b (n + 2) 0 i.succ.succ = 0 :=
      tridiag_eq_zero (by simp) (by simp) (by simp)
    simp [h0]
  rw [htail, add_zero]
  have h00 : tridiag a b (n + 2) 0 0 = a := by simp [tridiag]
  have h01 : tridiag a b (n + 2) 0 (Fin.succ 0) = b := by
    simp [tridiag, Fin.ext_iff]
  have hsub0 : (tridiag a b (n + 2)).submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
      tridiag a b (n + 1) := by
    simpa [Fin.succAbove_zero] using tridiag_submatrix_succ a b (n + 1)
  have hsub1 : ((tridiag a b (n + 2)).submatrix Fin.succ (Fin.succ 0).succAbove).det =
      b * (tridiag a b n).det := by
    set M := (tridiag a b (n + 2)).submatrix Fin.succ (Fin.succ 0).succAbove
    rw [Matrix.det_succ_column_zero]
    rw [Fin.sum_univ_succ]
    have hcoltail : ∑ i : Fin n, (-1 : R) ^ ((i.succ : Fin (n + 1)) : ℕ) *
        M i.succ 0 * (M.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hM : M i.succ 0 = 0 := by
        change tridiag a b (n + 2) i.succ.succ ((Fin.succ 0 : Fin (n + 2)).succAbove 0) = 0
        exact tridiag_eq_zero
          (by rw [succAbove_one_zero]; simp)
          (by rw [succAbove_one_zero]; simp)
          (by rw [succAbove_one_zero]; simp)
      simp [hM]
    rw [hcoltail, add_zero]
    have hM00 : M 0 0 = b := by
      simp [M, tridiag, Fin.ext_iff]
    have hMsub : M.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = tridiag a b n := by
      ext i j
      simp [M, tridiag, Fin.succAbove_zero, Fin.ext_iff]
    rw [hM00, hMsub]
    simp
  rw [h00, h01, hsub0, hsub1]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one]
  ring

lemma det_tridiag_eq_geomSum {R : Type*} [CommRing R] (r s b : R) (hrs : r * s = b ^ 2) :
    ∀ n : ℕ, (tridiag (r + s) b n).det = geomSum r s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [det_tridiag_zero, geomSum_zero]
    | 1 => rw [det_tridiag_one, geomSum_one]
    | m + 2 =>
      rw [det_tridiag_succ_succ, ih (m + 1) (by omega), ih m (by omega), ← hrs,
        ← geomSum_recurrence]

/-- Submatrix of `cyclicTridiag a b (m + 3)` deleting row 0 and column 0 is `tridiag a b (m + 2)`. -/
lemma cyclicTridiag_submatrix_zero {R : Type*} [Zero R] (a b : R) (m : ℕ) :
    (cyclicTridiag a b (m + 3)).submatrix Fin.succ Fin.succ = tridiag a b (m + 2) := by
  ext i j
  simp only [Matrix.submatrix_apply, cyclicTridiag, tridiag, Matrix.of_apply, Fin.val_succ,
    Fin.ext_iff]
  have hi : (i : ℕ) < m + 2 := i.isLt
  have hj : (j : ℕ) < m + 2 := j.isLt
  have heq : (i : ℕ) + 1 = (j : ℕ) + 1 ↔ (i : ℕ) = (j : ℕ) := by omega
  have h1 : ((i : ℕ) + 1 + 1) % (m + 3) = (j : ℕ) + 1 ↔ (i : ℕ) + 1 = (j : ℕ) := by
    by_cases htop : (i : ℕ) + 1 + 1 = m + 3
    · rw [htop, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((j : ℕ) + 1 + 1) % (m + 3) = (i : ℕ) + 1 ↔ (j : ℕ) + 1 = (i : ℕ) := by
    by_cases htop : (j : ℕ) + 1 + 1 = m + 3
    · rw [htop, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [heq, h1, h2]

/-- Cofactor (0, 1) of `cyclicTridiag a b (m + 3)`. -/
lemma det_cyclicTridiag_cofactor_one {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    ((cyclicTridiag a b (m + 3)).submatrix Fin.succ (Fin.succ 0).succAbove).det =
      b * (tridiag a b (m + 1)).det + (-1 : R) ^ (m + 1) * b ^ (m + 2) := by
  set M := (cyclicTridiag a b (m + 3)).submatrix Fin.succ (Fin.succ 0).succAbove
  rw [Matrix.det_succ_column_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : ∑ i : Fin m, (-1 : R) ^ (((i.castSucc.succ : Fin (m + 2)) : ℕ)) *
      M i.castSucc.succ 0 * (M.submatrix i.castSucc.succ.succAbove Fin.succ).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : (i : ℕ) < m := i.isLt
    have hM : M i.castSucc.succ 0 = 0 := by
      change cyclicTridiag a b (m + 3) i.castSucc.succ.succ ((Fin.succ 0).succAbove 0) = 0
      apply cyclicTridiag_eq_zero
      · rw [succAbove_one_zero]; simp
      · rw [succAbove_one_zero]
        have hr : (i.castSucc.succ.succ : ℕ) = (i : ℕ) + 2 := by simp
        rw [hr, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [succAbove_one_zero]
        have hr : (i.castSucc.succ.succ : ℕ) = (i : ℕ) + 2 := by simp
        rw [hr, Nat.mod_eq_of_lt (by omega)]; omega
    simp [hM]
  rw [hmid, zero_add]
  have hM00 : M 0 0 = b := by
    change cyclicTridiag a b (m + 3) (Fin.succ 0) ((Fin.succ 0).succAbove 0) = b
    apply cyclicTridiag_eq_b
    · rw [succAbove_one_zero]; simp
    · right; rw [succAbove_one_zero, Nat.mod_eq_of_lt (by omega)]; simp
  have hMlast0 : M (Fin.last m).succ 0 = b := by
    change cyclicTridiag a b (m + 3) (Fin.last m).succ.succ ((Fin.succ 0).succAbove 0) = b
    apply cyclicTridiag_eq_b
    · rw [succAbove_one_zero]; simp
    · left
      rw [succAbove_one_zero]
      have hr : ((Fin.last m).succ.succ : ℕ) = m + 2 := by simp
      rw [hr, show m + 2 + 1 = m + 3 by omega, Nat.mod_self]
  have hsub0 : M.submatrix (0 : Fin (m + 2)).succAbove Fin.succ = tridiag a b (m + 1) := by
    ext i j
    simp only [M, Matrix.submatrix_apply, cyclicTridiag, tridiag, Matrix.of_apply, Fin.ext_iff]
    have hi : (i : ℕ) < m + 1 := i.isLt
    have hj : (j : ℕ) < m + 1 := j.isLt
    have hr : (((0 : Fin (m + 2)).succAbove i).succ : ℕ) = (i : ℕ) + 2 := by
      simp
    have hc : ((Fin.succ 0 : Fin (m + 3)).succAbove j.succ : ℕ) = (j : ℕ) + 2 :=
      succAbove_one_succ j
    rw [hr, hc]
    have h1 : ((i : ℕ) + 2 + 1) % (m + 3) = (j : ℕ) + 2 ↔ (i : ℕ) + 1 = (j : ℕ) := by
      by_cases htop : (i : ℕ) + 2 + 1 = m + 3
      · rw [htop, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : ((j : ℕ) + 2 + 1) % (m + 3) = (i : ℕ) + 2 ↔ (j : ℕ) + 1 = (i : ℕ) := by
      by_cases htop : (j : ℕ) + 2 + 1 = m + 3
      · rw [htop, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have heq : (i : ℕ) + 2 = (j : ℕ) + 2 ↔ (i : ℕ) = (j : ℕ) := by omega
    simp only [h1, h2, heq]
  have hsublast_det : (M.submatrix (Fin.last m).succ.succAbove Fin.succ).det = b ^ (m + 1) := by
    set L := M.submatrix (Fin.last m).succ.succAbove Fin.succ
    have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    have htri : L.BlockTriangular OrderDual.toDual := by
      intro i j hij
      change (i : ℕ) < (j : ℕ) at hij
      have hi : (i : ℕ) < m + 1 := i.isLt
      have hj : (j : ℕ) < m + 1 := j.isLt
      change cyclicTridiag a b (m + 3) (((Fin.last m).succ.succAbove i).succ)
        ((Fin.succ 0).succAbove j.succ) = 0
      have hr : (((Fin.last m).succ.succAbove i).succ : ℕ) = (i : ℕ) + 1 := by
        rw [hlast_eq, Fin.succAbove_last]; simp
      have hc : ((Fin.succ 0 : Fin (m + 3)).succAbove j.succ : ℕ) = (j : ℕ) + 2 :=
        succAbove_one_succ j
      apply cyclicTridiag_eq_zero
      · rw [hr, hc]; omega
      · rw [hr, hc, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [hr, hc]
        by_cases htop : (j : ℕ) + 2 + 1 = m + 3
        · rw [htop, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [Matrix.det_of_isLowerTriangular L htri]
    have hdiag : ∀ i : Fin (m + 1), L i i = b := by
      intro i
      have hi : (i : ℕ) < m + 1 := i.isLt
      change cyclicTridiag a b (m + 3) (((Fin.last m).succ.succAbove i).succ)
        ((Fin.succ 0).succAbove i.succ) = b
      have hr : (((Fin.last m).succ.succAbove i).succ : ℕ) = (i : ℕ) + 1 := by
        rw [hlast_eq, Fin.succAbove_last]; simp
      have hc : ((Fin.succ 0 : Fin (m + 3)).succAbove i.succ : ℕ) = (i : ℕ) + 2 :=
        succAbove_one_succ i
      apply cyclicTridiag_eq_b
      · rw [hr, hc]; omega
      · left; rw [hr, hc, Nat.mod_eq_of_lt (by omega)]
    simp [hdiag]
  rw [hM00, hMlast0, hsub0, hsublast_det]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.val_last]
  ring

/-- Cofactor (0, last) of `cyclicTridiag a b (m + 3)`. -/
lemma det_cyclicTridiag_cofactor_last {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    ((cyclicTridiag a b (m + 3)).submatrix Fin.succ (Fin.last (m + 2)).succAbove).det =
      b ^ (m + 2) + (-1 : R) ^ (m + 1) * b * (tridiag a b (m + 1)).det := by
  set M := (cyclicTridiag a b (m + 3)).submatrix Fin.succ (Fin.last (m + 2)).succAbove
  rw [Matrix.det_succ_column_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : ∑ i : Fin m, (-1 : R) ^ (((i.castSucc.succ : Fin (m + 2)) : ℕ)) *
      M i.castSucc.succ 0 * (M.submatrix i.castSucc.succ.succAbove Fin.succ).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : (i : ℕ) < m := i.isLt
    have hM : M i.castSucc.succ 0 = 0 := by
      change cyclicTridiag a b (m + 3) i.castSucc.succ.succ ((Fin.last (m + 2)).succAbove 0) = 0
      rw [Fin.succAbove_last]
      apply cyclicTridiag_eq_zero
      · simp
      · have hr : (i.castSucc.succ.succ : ℕ) = (i : ℕ) + 2 := by simp
        rw [hr, Nat.mod_eq_of_lt (by omega)]; simp
      · have hr : (i.castSucc.succ.succ : ℕ) = (i : ℕ) + 2 := by simp
        rw [hr]; simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)]
    simp [hM]
  rw [hmid, zero_add]
  have hM00 : M 0 0 = b := by
    change cyclicTridiag a b (m + 3) (Fin.succ 0) ((Fin.last (m + 2)).succAbove 0) = b
    rw [Fin.succAbove_last]
    apply cyclicTridiag_eq_b
    · simp
    · right; simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)]
  have hMlast0 : M (Fin.last m).succ 0 = b := by
    change cyclicTridiag a b (m + 3) (Fin.last m).succ.succ ((Fin.last (m + 2)).succAbove 0) = b
    rw [Fin.succAbove_last]
    apply cyclicTridiag_eq_b
    · simp
    · left
      have hr : ((Fin.last m).succ.succ : ℕ) = m + 2 := by simp
      simp only [Fin.val_castSucc, Fin.val_zero]; rw [hr, show m + 2 + 1 = m + 3 by omega, Nat.mod_self]
  have hsub0_det : (M.submatrix (0 : Fin (m + 2)).succAbove Fin.succ).det = b ^ (m + 1) := by
    set U := M.submatrix (0 : Fin (m + 2)).succAbove Fin.succ
    have htri : U.BlockTriangular id := by
      intro i j hij
      change (j : ℕ) < (i : ℕ) at hij
      have hi : (i : ℕ) < m + 1 := i.isLt
      have hj : (j : ℕ) < m + 1 := j.isLt
      change cyclicTridiag a b (m + 3) (((0 : Fin (m + 2)).succAbove i).succ)
        ((Fin.last (m + 2)).succAbove j.succ) = 0
      rw [Fin.succAbove_zero, Fin.succAbove_last]
      apply cyclicTridiag_eq_zero
      · simp; omega
      · simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases htop : (i : ℕ) + 1 + 1 + 1 = m + 3
        · rw [htop, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [Fin.val_succ, Fin.val_castSucc]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ i : Fin (m + 1), U i i = b := by
      intro i
      have hi : (i : ℕ) < m + 1 := i.isLt
      change cyclicTridiag a b (m + 3) (((0 : Fin (m + 2)).succAbove i).succ)
        ((Fin.last (m + 2)).succAbove i.succ) = b
      rw [Fin.succAbove_zero, Fin.succAbove_last]
      apply cyclicTridiag_eq_b
      · simp
      · right
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [Nat.mod_eq_of_lt (by omega)]
    simp [hdiag]
  have hsublast : M.submatrix (Fin.last m).succ.succAbove Fin.succ = tridiag a b (m + 1) := by
    have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    ext i j
    simp only [M, Matrix.submatrix_apply, hlast_eq, Fin.succAbove_last, cyclicTridiag, tridiag,
      Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    have hi : (i : ℕ) < m + 1 := i.isLt
    have hj : (j : ℕ) < m + 1 := j.isLt
    have h1 : ((i : ℕ) + 1 + 1) % (m + 3) = (j : ℕ) + 1 ↔ (i : ℕ) + 1 = (j : ℕ) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : ((j : ℕ) + 1 + 1) % (m + 3) = (i : ℕ) + 1 ↔ (j : ℕ) + 1 = (i : ℕ) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have heq : (i : ℕ) + 1 = (j : ℕ) + 1 ↔ (i : ℕ) = (j : ℕ) := by omega
    simp only [h1, h2, heq]
  rw [hM00, hMlast0, hsub0_det, hsublast]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.val_last]
  ring

/-- General periodic expansion for cyclic tridiagonal determinants (`n = m + 3 ≥ 3`). -/
theorem det_cyclicTridiag {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    (cyclicTridiag a b (m + 3)).det =
      a * (tridiag a b (m + 2)).det - 2 * b ^ 2 * (tridiag a b (m + 1)).det -
        2 * (-b) ^ (m + 3) := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : ∑ i : Fin m, (-1 : R) ^ (((i.castSucc.succ.succ : Fin (m + 3)) : ℕ)) *
      cyclicTridiag a b (m + 3) 0 i.castSucc.succ.succ *
      ((cyclicTridiag a b (m + 3)).submatrix Fin.succ i.castSucc.succ.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : (i : ℕ) < m := i.isLt
    have hc : cyclicTridiag a b (m + 3) 0 i.castSucc.succ.succ = 0 := by
      apply cyclicTridiag_eq_zero
      · simp
      · simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [hc]
  rw [hmid, zero_add]
  have h00 : cyclicTridiag a b (m + 3) 0 0 = a := by simp [cyclicTridiag]
  have h01 : cyclicTridiag a b (m + 3) 0 (Fin.succ 0) = b := by
    apply cyclicTridiag_eq_b
    · simp
    · left; simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)]
  have h0last : cyclicTridiag a b (m + 3) 0 (Fin.last m).succ.succ = b := by
    apply cyclicTridiag_eq_b
    · simp
    · right
      simp only [Fin.val_zero, Fin.val_succ, Fin.val_last]
      rw [show m + 1 + 1 + 1 = m + 3 by omega, Nat.mod_self]
  have hsub0 : (cyclicTridiag a b (m + 3)).submatrix Fin.succ (0 : Fin (m + 3)).succAbove =
      tridiag a b (m + 2) := by
    simpa [Fin.succAbove_zero] using cyclicTridiag_submatrix_zero a b m
  have hlast_eq : (Fin.last m).succ.succ = Fin.last (m + 2) := by
    ext; simp
  rw [h00, h01, h0last, hsub0, hlast_eq, det_cyclicTridiag_cofactor_one,
    det_cyclicTridiag_cofactor_last]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one, Fin.val_last]
  have hsign1 : (-1 : R) ^ (m + 2) * ((-1 : R) ^ (m + 1)) = -1 := by
    rw [← pow_add]
    have : m + 2 + (m + 1) = 2 * (m + 1) + 1 := by omega
    rw [this, pow_succ, pow_mul]
    norm_num
  have hnegb : (-b) ^ (m + 3) = (-1 : R) ^ (m + 3) * b ^ (m + 3) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hsign2 : (-1 : R) ^ (m + 1) = (-1 : R) ^ (m + 3) := by
    rw [show m + 3 = (m + 1) + 2 by omega, pow_add]
    ring
  have hsign3 : (-1 : R) ^ (m + 2) = -((-1 : R) ^ (m + 3)) := by
    rw [pow_succ]
    ring
  rw [hnegb]
  calc
    a * (tridiag a b (m + 2)).det +
        (-1 * b * (b * (tridiag a b (m + 1)).det + (-1) ^ (m + 1) * b ^ (m + 2)) +
          (-1) ^ (m + 2) * b * (b ^ (m + 2) + (-1) ^ (m + 1) * b * (tridiag a b (m + 1)).det))
      = a * (tridiag a b (m + 2)).det - b ^ 2 * (tridiag a b (m + 1)).det +
          ((-1) ^ (m + 2) * (-1) ^ (m + 1)) * b ^ 2 * (tridiag a b (m + 1)).det -
          (-1) ^ (m + 1) * b ^ (m + 3) + (-1) ^ (m + 2) * b ^ (m + 3) := by ring
    _ = a * (tridiag a b (m + 2)).det - b ^ 2 * (tridiag a b (m + 1)).det +
          (-1) * b ^ 2 * (tridiag a b (m + 1)).det -
          (-1) ^ (m + 3) * b ^ (m + 3) + (-((-1) ^ (m + 3))) * b ^ (m + 3) := by
            rw [hsign1, hsign2, hsign3]
    _ = a * (tridiag a b (m + 2)).det - 2 * b ^ 2 * (tridiag a b (m + 1)).det -
          2 * ((-1) ^ (m + 3) * b ^ (m + 3)) := by ring

/-- Exact hub statement for `d18d8b2d750a`. -/
theorem hub_d18d8b2d750a :
    ∀ (R : Type) [CommRing R] (r s b : R), r * s = b ^ 2 → ∀ n, 3 ≤ n →
      (Matrix.of (fun i j : Fin n =>
        if i = j then r + s
        else if ((i : ℕ) + 1) % n = (j : ℕ) ∨ ((j : ℕ) + 1) % n = (i : ℕ) then b
        else 0)).det = r ^ n + s ^ n - 2 * (-b) ^ n := by
  intro R _ r s b hrs n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  change (cyclicTridiag (r + s) b (m + 3)).det = r ^ (m + 3) + s ^ (m + 3) - 2 * (-b) ^ (m + 3)
  rw [det_cyclicTridiag, det_tridiag_eq_geomSum r s b hrs (m + 2),
    det_tridiag_eq_geomSum r s b hrs (m + 1), ← hrs]
  have hL := lucas_geomSum r s (m + 1)
  linear_combination hL

/-- Break test 1: at `n = 2`, the formula fails (`3 ≤ n` is necessary). -/
theorem break_n_eq_two :
    (cyclicTridiag (1 + 1 : ℤ) 1 2).det ≠ (1 : ℤ) ^ 2 + 1 ^ 2 - 2 * (-1 : ℤ) ^ 2 := by
  rw [Matrix.det_fin_two]
  decide

/-- Break test 2: without `r * s = b ^ 2`, the formula fails at `n = 3`. -/
theorem break_rs_ne_b_sq :
    (cyclicTridiag (1 + 1 : ℤ) 0 3).det ≠ (1 : ℤ) ^ 3 + 1 ^ 3 - 2 * (-0 : ℤ) ^ 3 := by
  rw [Matrix.det_fin_three]
  decide

end KBL.CyclicTridiagDet

#print axioms KBL.CyclicTridiagDet.det_tridiag_succ_succ
#print axioms KBL.CyclicTridiagDet.det_tridiag_eq_geomSum
#print axioms KBL.CyclicTridiagDet.det_cyclicTridiag
#print axioms KBL.CyclicTridiagDet.hub_d18d8b2d750a
#print axioms KBL.CyclicTridiagDet.break_n_eq_two
#print axioms KBL.CyclicTridiagDet.break_rs_ne_b_sq

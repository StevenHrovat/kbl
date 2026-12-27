import Mathlib

/-!
# KBL Toolkit Brick 2nk: Sharp R_R(perm_n) ≥ 3 Obstruction (n ≥ 4), 3-Term Full Support (n ≥ 5), and n = 3 Sharpness

**DMP / PDL IM Frame**
- **COUNT:** 4×4 complementary 2×2 block partitions (`{0,1}` vs `{2,3}` across the 3 column pairs
  containing column 0: `{0,1}`, `{0,2}`, `{0,3}` and their pairwise-intersecting complements
  `{2,3}`, `{1,3}`, `{1,2}`), arbitrary integral domain `R` with `(2 : R) ≠ 0`, and exact
  3×3 sharpness witnesses over `ZMod 7` and `ℂ`.
- **WHY-LINKS:**
  - Directly extends brick `2nf` (`PermDetHadamardObs.lean`) for the permanent-vs-determinant
    Hadamard rank family on OpenGoat `pnp` (open 60p row `e5f5f1f4297f` `PERM5-C-GE5`,
    open 63p row `c9afcac600fd` `R_Q(5) = 5`, open 30p row `b4dcdce12000` `R_Q(perm_5) ≥ 5`,
    parent questions `0a01acda2fb4` and `4fa5e4a46e08`).
  - Brick `2nf` proved `no_one_term_hadamardDet` (for `n ≥ 3`) and `two_term_full_support`
    (for `n ≥ 4`). This brick pushes the unconditional domain lower bound up by one full rank:
    1. `Hub_e5f5f1f4297f` exact statement and equivalence `sign σ * (∑ t, ∏ i, B t i (σ i)) = 1 ↔ IsHadamardDet B`.
    2. **Shared 2×2 vanishing** (`block4_shared_zero`): in any 2-term full-support identity at `n = 4`,
       a 2×2 permanent vanishes in term 0 iff it vanishes in term 1.
    3. **Complementary 2×2 dichotomy** (`block4_dichotomy`): for every complementary pair of 2×2 blocks
       `(I × J, Iᶜ × Jᶜ)`, at least one of the two 2×2 permanents of term 0 vanishes.
    4. **2-path sharing obstruction** (`no_two_vanishing_top`, `no_two_vanishing_bot`): on any fixed row pair,
       no two vanishing column pairs can share a column (else the third pair has equal 2×2 diagonal/off-diagonal
       products in both terms, forcing `+1 = -1` and contradicting `2 ≠ 0`).
    5. **Unconditional rank lower bound** (`no_two_term_hadamardDet_four`, `no_two_term_hadamardDet`):
       no 2-term Hadamard-determinant identity exists at any size `n ≥ 4` over any integral domain `R`
       with `(2 : R) ≠ 0` (in particular over `ℂ`, `ℚ`, `ℝ`, `ℤ`, and `ZMod p` for every odd prime `p`).
    6. **3-term full support** (`three_term_full_support`): combining `no_two_term_hadamardDet` with
       zero-entry descent, every 3-term identity at size `n + 5` over any integral domain with `2 ≠ 0`
       has all entries nonzero (explicitly instantiated for `Fin 5` over `ℂ` and `ℚ`).
- **TICKS:** Purely algebraic ring/domain derivations and explicit 3×3 matrix evaluations; zero `sorry`,
  no `native_decide`, standard axioms only.
- **BREAK:**
  1. `break_two_term_three_zmod7` & `break_two_term_three_complex`: explicit 2-term Hadamard-determinant
     identities DO exist at `n = 3` over `ZMod 7` (`ω = 2`) and over `ℂ` (via primitive 3rd root
     of unity `ω = -1/2 + (√3/2)i`), proving the size threshold `n ≥ 4` is sharp.
  2. `break_one_term_four_zmod2` & `break_two_term_four_zmod2`: over `ZMod 2` (where `2 = 0`), 1-term and
     2-term identities DO exist at `n = 4`, proving the hypothesis `(2 : R) ≠ 0` is sharp.

Created with AI assistance (pnp/2026-12-27-0718).
-/

namespace KBL.PermDetRankThreeObs

open Equiv Finset

/-- An `r`-term Hadamard-determinant identity of size `n` over a commutative ring `R`. -/
def IsHadamardDet {R : Type*} [CommRing R] {r n : ℕ}
    (A : Fin r → Fin n → Fin n → R) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    (∑ k : Fin r, ∏ i : Fin n, A k i (σ i)) = ((Equiv.Perm.sign σ : ℤ) : R)

/-- Exact formal statement of OpenGoat pnp 60p row `e5f5f1f4297f` (`PERM5-C-GE5`). -/
def Hub_e5f5f1f4297f : Prop :=
  ¬ ∃ B : Fin 4 → Fin 5 → Fin 5 → ℂ, ∀ σ : Equiv.Perm (Fin 5),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ t : Fin 4, ∏ i : Fin 5, B t i (σ i) = 1

/-- Squaring `sign σ` to `1` in any commutative ring. -/
theorem sign_cast_mul_self {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
  cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
  | inl h => simp [h]
  | inr h => simp [h]

/-- Sign-multiplied form (used by `e5f5f1f4297f`) is equivalent to `IsHadamardDet`. -/
theorem mul_sign_eq_one_iff_isHadamardDet {R : Type*} [CommRing R] {r n : ℕ}
    (B : Fin r → Fin n → Fin n → R) :
    (∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : R) * ∑ t : Fin r, ∏ i : Fin n, B t i (σ i) = 1) ↔
    IsHadamardDet B := by
  constructor
  · intro h σ
    have h1 := h σ
    have h2 := congrArg (fun x => ((Equiv.Perm.sign σ : ℤ) : R) * x) h1
    simpa [← mul_assoc, sign_cast_mul_self] using h2
  · intro h σ
    rw [h σ, sign_cast_mul_self]

theorem hub_e5f5f1f4297f_iff :
    Hub_e5f5f1f4297f ↔ ¬ ∃ B : Fin 4 → Fin 5 → Fin 5 → ℂ, IsHadamardDet B := by
  unfold Hub_e5f5f1f4297f
  constructor
  · intro h ⟨B, hB⟩
    exact h ⟨B, (mul_sign_eq_one_iff_isHadamardDet B).mpr hB⟩
  · intro h ⟨B, hB⟩
    exact h ⟨B, (mul_sign_eq_one_iff_isHadamardDet B).mp hB⟩

/-! ### Section 1: Basic Symmetries & Head/Zero-Entry Restriction -/

theorem IsHadamardDet.permTerms {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (ρ : Equiv.Perm (Fin r)) :
    IsHadamardDet (fun k => A (ρ k)) := by
  intro σ
  rw [Equiv.sum_comp ρ (fun k => ∏ i : Fin n, A k i (σ i))]
  exact hA σ

theorem IsHadamardDet.permRows {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (τ : Equiv.Perm (Fin n)) (i₀ : Fin n) :
    IsHadamardDet (fun k i j =>
      (if i = i₀ then ((Equiv.Perm.sign τ : ℤ) : R) else 1) * A k (τ i) j) := by
  intro σ
  have hterm : ∀ k : Fin r,
      (∏ i : Fin n,
        (if i = i₀ then ((Equiv.Perm.sign τ : ℤ) : R) else 1) * A k (τ i) (σ i)) =
        ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i : Fin n, A k i ((σ * τ⁻¹) i) := by
    intro k
    rw [Finset.prod_mul_distrib]
    have hs : (∏ i : Fin n, (if i = i₀ then ((Equiv.Perm.sign τ : ℤ) : R) else 1)) =
        ((Equiv.Perm.sign τ : ℤ) : R) := by simp
    rw [hs]
    congr 1
    have hcomp : (∏ i : Fin n, A k (τ i) ((σ * τ⁻¹) (τ i))) =
        ∏ i : Fin n, A k i ((σ * τ⁻¹) i) :=
      Equiv.prod_comp τ (fun i => A k i ((σ * τ⁻¹) i))
    rw [← hcomp]
    refine Finset.prod_congr rfl ?_
    intro i _
    simp [Equiv.Perm.mul_apply]
  simp_rw [hterm, ← Finset.mul_sum, hA (σ * τ⁻¹)]
  rw [map_mul, map_inv, Units.val_mul, Int.cast_mul]
  have hinv : ((Equiv.Perm.sign τ)⁻¹ : ℤˣ) = Equiv.Perm.sign τ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [hinv]
  have hsq := sign_cast_mul_self (R := R) τ
  calc
    ((Equiv.Perm.sign τ : ℤ) : R) *
        (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R))
      = (((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
          ((Equiv.Perm.sign σ : ℤ) : R) := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : R) := by rw [hsq, one_mul]

theorem IsHadamardDet.permCols {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (τ : Equiv.Perm (Fin n)) (i₀ : Fin n) :
    IsHadamardDet (fun k i j =>
      (if i = i₀ then ((Equiv.Perm.sign τ : ℤ) : R) else 1) * A k i (τ j)) := by
  intro σ
  have hterm : ∀ k : Fin r,
      (∏ i : Fin n,
        (if i = i₀ then ((Equiv.Perm.sign τ : ℤ) : R) else 1) * A k i (τ (σ i))) =
        ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i : Fin n, A k i ((τ * σ) i) := by
    intro k
    rw [Finset.prod_mul_distrib]
    have hs : (∏ i : Fin n, (if i = i₀ then ((Equiv.Perm.sign τ : ℤ) : R) else 1)) =
        ((Equiv.Perm.sign τ : ℤ) : R) := by simp
    rw [hs]
    rfl
  simp_rw [hterm, ← Finset.mul_sum, hA (τ * σ)]
  rw [map_mul, Units.val_mul, Int.cast_mul]
  have hsq := sign_cast_mul_self (R := R) τ
  calc
    ((Equiv.Perm.sign τ : ℤ) : R) *
        (((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R))
      = (((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
          ((Equiv.Perm.sign σ : ℤ) : R) := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : R) := by rw [hsq, one_mul]

/-- Equivalence between `Fin (n + 1)` and nonzero elements of `Fin (n + 2)`. -/
private def succEquiv (n : ℕ) : Fin (n + 1) ≃ {x : Fin (n + 2) // x ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun x := x.1.pred x.2
  left_inv i := Fin.pred_succ i
  right_inv x := Subtype.ext (Fin.succ_pred x.1 x.2)

/-- Lift a permutation of `Fin (n + 1)` to `Fin (n + 2)` fixing `0`. -/
private def liftSuccPerm {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.Perm.extendDomain τ (succEquiv n)

private lemma liftSuccPerm_zero {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    liftSuccPerm τ 0 = 0 :=
  Equiv.Perm.extendDomain_apply_not_subtype τ (succEquiv n) (by simp)

private lemma liftSuccPerm_succ {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    liftSuccPerm τ i.succ = (τ i).succ :=
  Equiv.Perm.extendDomain_apply_image τ (succEquiv n) i

private lemma sign_liftSuccPerm {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.sign (liftSuccPerm τ) = Equiv.Perm.sign τ :=
  Equiv.Perm.sign_extendDomain τ (succEquiv n)

/-- Restrict an `r`-term identity of size `n + 2` to size `n + 1` by fixing `0` and absorbing
    `A k 0 0` into row `0` of the submatrix. -/
theorem IsHadamardDet.restrictSucc {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin (n + 2) → Fin (n + 2) → R} (hA : IsHadamardDet A) :
    IsHadamardDet (fun k (i j : Fin (n + 1)) =>
      (if i = 0 then A k 0 0 else 1) * A k i.succ j.succ) := by
  intro τ
  have h := hA (liftSuccPerm τ)
  rw [sign_liftSuccPerm] at h
  rw [← h]
  refine Finset.sum_congr rfl ?_
  intro k _
  symm
  rw [Fin.prod_univ_succ, liftSuccPerm_zero]
  simp_rw [liftSuccPerm_succ]
  rw [Finset.prod_mul_distrib]
  have hs : (∏ i : Fin (n + 1), (if i = 0 then A k 0 0 else 1)) = A k 0 0 := by simp
  rw [hs]

/-- Restrict an `r`-term identity of size `m + 1 + d` down to size `m + 1`. -/
theorem IsHadamardDet.restrictSize {R : Type*} [CommRing R] {r m : ℕ} :
    ∀ d : ℕ, (∃ A : Fin r → Fin (m + d + 1) → Fin (m + d + 1) → R, IsHadamardDet A) →
      ∃ B : Fin r → Fin (m + 1) → Fin (m + 1) → R, IsHadamardDet B
  | 0, h => h
  | d + 1, ⟨_, hA⟩ =>
    IsHadamardDet.restrictSize d ⟨_, hA.restrictSucc (n := m + d)⟩

/-- Zero-entry descent: if term `k₀` vanishes at `(i₀, j₀)` in an `(r + 1)`-term identity
    of size `n + 2`, then an `r`-term identity exists at size `n + 1`. -/
theorem zero_entry_reduces_rank {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin (r + 1) → Fin (n + 2) → Fin (n + 2) → R}
    (hA : IsHadamardDet A) (k₀ : Fin (r + 1)) (i₀ j₀ : Fin (n + 2))
    (hzero : A k₀ i₀ j₀ = 0) :
    ∃ B : Fin r → Fin (n + 1) → Fin (n + 1) → R, IsHadamardDet B := by
  let A1 := fun k => A (Equiv.swap (0 : Fin (r + 1)) k₀ k)
  have hA1 : IsHadamardDet A1 := hA.permTerms (Equiv.swap 0 k₀)
  have hz1 : A1 0 i₀ j₀ = 0 := by simp [A1, hzero]
  let A2 := fun k i j =>
    (if i = (0 : Fin (n + 2)) then ((Equiv.Perm.sign (Equiv.swap 0 i₀) : ℤ) : R) else 1) *
      A1 k (Equiv.swap 0 i₀ i) j
  have hA2 : IsHadamardDet A2 := hA1.permRows (Equiv.swap 0 i₀) 0
  have hz2 : A2 0 0 j₀ = 0 := by simp [A2, hz1]
  let A3 := fun k i j =>
    (if i = (0 : Fin (n + 2)) then ((Equiv.Perm.sign (Equiv.swap 0 j₀) : ℤ) : R) else 1) *
      A2 k i (Equiv.swap 0 j₀ j)
  have hA3 : IsHadamardDet A3 := hA2.permCols (Equiv.swap 0 j₀) 0
  have hz3 : A3 0 0 0 = 0 := by simp [A3, hz2]
  refine ⟨fun k (i j : Fin (n + 1)) =>
      (if i = 0 then A3 k.succ 0 0 else 1) * A3 k.succ i.succ j.succ, ?_⟩
  intro τ
  have h := hA3 (liftSuccPerm τ)
  rw [sign_liftSuccPerm, Fin.sum_univ_succ] at h
  have h0term : (∏ i : Fin (n + 2), A3 0 i (liftSuccPerm τ i)) = 0 := by
    rw [Fin.prod_univ_succ, liftSuccPerm_zero, hz3, zero_mul]
  rw [h0term, zero_add] at h
  rw [← h]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Finset.prod_mul_distrib]
  have hs : (∏ i : Fin (n + 1), (if i = 0 then A3 k.succ 0 0 else 1)) = A3 k.succ 0 0 := by simp
  rw [hs]
  symm
  rw [Fin.prod_univ_succ, liftSuccPerm_zero]
  simp_rw [liftSuccPerm_succ]

/-! ### Section 2: Unconditional 1-Term Obstruction (n = 3) & Full Support for 2-Term (n = 4) -/

/-- Cross-ratio cocycle obstruction: over any domain with `2 ≠ 0`, no `2 × 3` full-support
    block can have all three `2 × 2` permanents vanish. -/
theorem no_three_vanishing_2x2_perms {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {a1 a2 a3 b1 b2 b3 : R}
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0)
    (h12 : a1 * b2 + a2 * b1 = 0)
    (h23 : a2 * b3 + a3 * b2 = 0)
    (h13 : a1 * b3 + a3 * b1 = 0) : False := by
  have e12 : a1 * b2 = -(a2 * b1) := eq_neg_of_add_eq_zero_left h12
  have e23 : a2 * b3 = -(a3 * b2) := eq_neg_of_add_eq_zero_left h23
  have e13 : a3 * b1 = -(a1 * b3) := eq_neg_of_add_eq_zero_right h13
  have hzero : 2 * (a1 * a2 * a3 * b1 * b2 * b3) = 0 := by
    have hprod : (a1 * b2) * (a2 * b3) * (a3 * b1) =
        (-(a2 * b1)) * (-(a3 * b2)) * (-(a1 * b3)) := by
      rw [e12, e23, e13]
    calc
      2 * (a1 * a2 * a3 * b1 * b2 * b3)
        = (a1 * b2) * (a2 * b3) * (a3 * b1) -
            ((-(a2 * b1)) * (-(a3 * b2)) * (-(a1 * b3))) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  have hne : a1 * a2 * a3 * b1 * b2 * b3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 ha2) ha3) hb1) hb2) hb3
  exact (mul_eq_zero.mp hzero).elim h2 hne

private lemma one_ne_zero_of_two_ne_zero {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    (1 : R) ≠ 0 := by
  intro h1
  apply h2
  calc (2 : R) = 1 + 1 := by norm_num
    _ = 0 := by rw [h1, add_zero]

/-- No 1-term Hadamard-determinant identity exists at `n = 3` over any domain with `2 ≠ 0`. -/
theorem no_one_term_hadamardDet_three {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) (A : Fin 1 → Fin 3 → Fin 3 → R) (hA : IsHadamardDet A) : False := by
  have h1 : (1 : R) ≠ 0 := one_ne_zero_of_two_ne_zero h2
  have hentry : ∀ i j : Fin 3, A 0 i j ≠ 0 := by
    intro i j hz
    let σ : Equiv.Perm (Fin 3) := Equiv.swap i j
    have hσ := hA σ
    have hprod : (∏ r : Fin 3, A 0 r (σ r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [σ, hz])
    simp only [Fin.sum_univ_one] at hσ
    rw [hprod] at hσ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · exact h1 (by simpa [hs] using hσ.symm)
    · exact h1 (by
        have : (-1 : R) = 0 := by simpa [hs] using hσ.symm
        simpa using congrArg Neg.neg this)
  have hperm2 : ∀ j₁ j₂ j₃ : Fin 3, j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      A 0 0 j₁ * A 0 1 j₂ + A 0 0 j₂ * A 0 1 j₁ = 0 := by
    intro j₁ j₂ j₃ h12 h13 h23
    have hinj : Function.Injective ![j₁, j₂, j₃] := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all
    let σ₁ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective ![j₁, j₂, j₃] (Finite.injective_iff_bijective.mp hinj)
    let σ₂ : Equiv.Perm (Fin 3) := σ₁ * Equiv.swap 0 1
    have h1eq := hA σ₁
    have h2eq := hA σ₂
    have hsign : ((Equiv.Perm.sign σ₂ : ℤ) : R) = -((Equiv.Perm.sign σ₁ : ℤ) : R) := by
      simp [σ₂, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    have hadd : (∏ r : Fin 3, A 0 r (σ₁ r)) + (∏ r : Fin 3, A 0 r (σ₂ r)) = 0 := by
      simp only [Fin.sum_univ_one] at h1eq h2eq
      rw [h1eq, h2eq, hsign, add_neg_cancel]
    have hσ10 : σ₁ 0 = j₁ := rfl
    have hσ11 : σ₁ 1 = j₂ := rfl
    have hσ12 : σ₁ 2 = j₃ := rfl
    have hσ20 : σ₂ 0 = j₂ := by simp [σ₂, Equiv.Perm.mul_apply, hσ11]
    have hσ21 : σ₂ 1 = j₁ := by simp [σ₂, Equiv.Perm.mul_apply, hσ10]
    have hσ22 : σ₂ 2 = j₃ := by simp [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ12]
    have hfact : (A 0 0 j₁ * A 0 1 j₂ + A 0 0 j₂ * A 0 1 j₁) * A 0 2 j₃ = 0 := by
      rw [Fin.prod_univ_three, Fin.prod_univ_three, hσ10, hσ11, hσ12, hσ20, hσ21, hσ22] at hadd
      linear_combination hadd
    exact (mul_eq_zero.mp hfact).resolve_right (hentry 2 j₃)
  exact no_three_vanishing_2x2_perms h2
    (hentry 0 0) (hentry 0 1) (hentry 0 2) (hentry 1 0) (hentry 1 1) (hentry 1 2)
    (hperm2 0 1 2 (by decide) (by decide) (by decide))
    (hperm2 1 2 0 (by decide) (by decide) (by decide))
    (hperm2 0 2 1 (by decide) (by decide) (by decide))

/-- Every entry of a 2-term Hadamard-determinant identity at `n = 4` is nonzero. -/
theorem two_term_four_full_support {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {A : Fin 2 → Fin 4 → Fin 4 → R} (hA : IsHadamardDet A)
    (k : Fin 2) (i j : Fin 4) : A k i j ≠ 0 := by
  intro hz
  rcases zero_entry_reduces_rank hA k i j hz with ⟨B, hB⟩
  exact no_one_term_hadamardDet_three h2 B hB

/-! ### Section 3: Pure 4-Equation Block Algebra (Shared Vanishing & Complementary Dichotomy) -/

/-- Pure 4-equation shared vanishing for a complementary pair of `2 × 2` blocks. -/
theorem block4_shared_zero {R : Type*} [CommRing R] [IsDomain R]
    {p₁ p₂ q₁ q₂ u₁ v₁ s : R}
    (hv₁ : v₁ ≠ 0)
    (heq1 : p₁ * u₁ + q₁ * v₁ = s)
    (heq2 : p₂ * u₁ + q₂ * v₁ = -s)
    (hp : p₁ + p₂ = 0) : q₁ + q₂ = 0 := by
  have h : (p₁ + p₂) * u₁ + (q₁ + q₂) * v₁ = 0 := by linear_combination heq1 + heq2
  rw [hp, zero_mul, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_right hv₁

/-- Pure 4-equation complementary dichotomy for a pair of `2 × 2` blocks. -/
theorem block4_dichotomy {R : Type*} [CommRing R] [IsDomain R]
    {p₁ p₂ q₁ q₂ u₁ u₂ v₁ v₂ s : R}
    (hs : s * s = 1)
    (heq1 : p₁ * u₁ + q₁ * v₁ = s)
    (heq2 : p₂ * u₁ + q₂ * v₁ = -s)
    (heq3 : p₁ * u₂ + q₁ * v₂ = -s)
    (heq4 : p₂ * u₂ + q₂ * v₂ = s) :
    p₁ + p₂ = 0 ∨ u₁ + u₂ = 0 := by
  have h12 : (p₁ + p₂) * u₁ + (q₁ + q₂) * v₁ = 0 := by linear_combination heq1 + heq2
  have h34 : (p₁ + p₂) * u₂ + (q₁ + q₂) * v₂ = 0 := by linear_combination heq3 + heq4
  have hdet : (p₁ + p₂) * (u₁ * v₂ - u₂ * v₁) = 0 := by
    linear_combination v₂ * h12 - v₁ * h34
  rcases mul_eq_zero.mp hdet with hp | hcross
  · exact Or.inl hp
  · right
    have hsu : s * (u₁ + u₂) = 0 := by
      linear_combination -u₂ * heq1 + u₁ * heq3 - q₁ * hcross
    have hmul : s * (s * (u₁ + u₂)) = 0 := by rw [hsu, mul_zero]
    calc
      u₁ + u₂ = 1 * (u₁ + u₂) := (one_mul _).symm
      _ = (s * s) * (u₁ + u₂) := by rw [hs]
      _ = s * (s * (u₁ + u₂)) := by ring
      _ = 0 := hmul

/-- 2-path algebraic identity: if two `2 × 2` permanents sharing column `a` vanish,
    then the `2 × 2` determinant on the other two columns `{b, c}` vanishes. -/
theorem sharing_col_forces_det_zero {R : Type*} [CommRing R] [IsDomain R]
    {x_a x_b x_c y_a y_b y_c : R}
    (hxa : x_a ≠ 0)
    (hab : x_a * y_b + x_b * y_a = 0)
    (hac : x_a * y_c + x_c * y_a = 0) :
    x_b * y_c = x_c * y_b := by
  have h : x_a * (x_b * y_c - x_c * y_b) = 0 := by
    linear_combination x_b * hac - x_c * hab
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hxa)

/-! ### Section 4: Unconditional `no_two_term_hadamardDet` (n ≥ 4) & 3-Term Full Support (n ≥ 5) -/

/-- Helper: build `Equiv.Perm (Fin 4)` from 4 pairwise distinct columns. -/
private noncomputable def perm4Of (j₁ j₂ j₃ j₄ : Fin 4)
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h14 : j₁ ≠ j₄)
    (h23 : j₂ ≠ j₃) (h24 : j₂ ≠ j₄) (h34 : j₃ ≠ j₄) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![j₁, j₂, j₃, j₄] (Finite.injective_iff_bijective.mp (by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all))

/-- `2 × 2` permanent on rows `(r₀, r₁)` and columns `(c₀, c₁)`. -/
def perm2 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) (r₀ r₁ c₀ c₁ : Fin 4) : R :=
  M r₀ c₀ * M r₁ c₁ + M r₀ c₁ * M r₁ c₀

/-- Shared vanishing and complementary dichotomy on `(0,1) | (2,3)` for any 4 distinct columns. -/
private lemma block4_apply {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {A : Fin 2 → Fin 4 → Fin 4 → R} (hA : IsHadamardDet A)
    {j₁ j₂ j₃ j₄ : Fin 4}
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h14 : j₁ ≠ j₄)
    (h23 : j₂ ≠ j₃) (h24 : j₂ ≠ j₄) (h34 : j₃ ≠ j₄) :
    (perm2 (A 0) 0 1 j₁ j₂ = 0 → perm2 (A 1) 0 1 j₁ j₂ = 0) ∧
    (perm2 (A 0) 2 3 j₃ j₄ = 0 → perm2 (A 1) 2 3 j₃ j₄ = 0) ∧
    (perm2 (A 0) 0 1 j₁ j₂ = 0 ∨ perm2 (A 0) 2 3 j₃ j₄ = 0) := by
  let σ₁ := perm4Of j₁ j₂ j₃ j₄ h12 h13 h14 h23 h24 h34
  let σ₂ := σ₁ * Equiv.swap 0 1
  let σ₃ := σ₁ * Equiv.swap 2 3
  let σ₄ := σ₂ * Equiv.swap 2 3
  have hσ10 : σ₁ 0 = j₁ := rfl
  have hσ11 : σ₁ 1 = j₂ := rfl
  have hσ12 : σ₁ 2 = j₃ := rfl
  have hσ13 : σ₁ 3 = j₄ := rfl
  have hσ20 : σ₂ 0 = j₂ := by simp [σ₂, Equiv.Perm.mul_apply, hσ11]
  have hσ21 : σ₂ 1 = j₁ := by simp [σ₂, Equiv.Perm.mul_apply, hσ10]
  have hσ22 : σ₂ 2 = j₃ := by simp [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ12]
  have hσ23 : σ₂ 3 = j₄ := by simp [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ13]
  have hσ30 : σ₃ 0 = j₁ := by simp [σ₃, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ10]
  have hσ31 : σ₃ 1 = j₂ := by simp [σ₃, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ11]
  have hσ32 : σ₃ 2 = j₄ := by simp [σ₃, Equiv.Perm.mul_apply, hσ13]
  have hσ33 : σ₃ 3 = j₃ := by simp [σ₃, Equiv.Perm.mul_apply, hσ12]
  have hσ40 : σ₄ 0 = j₂ := by simp [σ₄, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ20]
  have hσ41 : σ₄ 1 = j₁ := by simp [σ₄, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ21]
  have hσ42 : σ₄ 2 = j₄ := by simp [σ₄, Equiv.Perm.mul_apply, hσ23]
  have hσ43 : σ₄ 3 = j₃ := by simp [σ₄, Equiv.Perm.mul_apply, hσ22]
  set s : R := ((Equiv.Perm.sign σ₁ : ℤ) : R)
  have hs : s * s = 1 := sign_cast_mul_self σ₁
  have hs2 : ((Equiv.Perm.sign σ₂ : ℤ) : R) = -s := by
    simp [σ₂, s, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  have hs3 : ((Equiv.Perm.sign σ₃ : ℤ) : R) = -s := by
    simp [σ₃, s, map_mul, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  have hs4 : ((Equiv.Perm.sign σ₄ : ℤ) : R) = s := by
    simp [σ₄, σ₂, s, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  have heq1 : (A 0 0 j₁ * A 0 1 j₂) * (A 0 2 j₃ * A 0 3 j₄) +
      (A 1 0 j₁ * A 1 1 j₂) * (A 1 2 j₃ * A 1 3 j₄) = s := by
    have h := hA σ₁
    rw [Fin.sum_univ_two, Fin.prod_univ_four, Fin.prod_univ_four,
      hσ10, hσ11, hσ12, hσ13] at h
    linear_combination h
  have heq2 : (A 0 0 j₂ * A 0 1 j₁) * (A 0 2 j₃ * A 0 3 j₄) +
      (A 1 0 j₂ * A 1 1 j₁) * (A 1 2 j₃ * A 1 3 j₄) = -s := by
    have h := hA σ₂
    rw [hs2, Fin.sum_univ_two, Fin.prod_univ_four, Fin.prod_univ_four,
      hσ20, hσ21, hσ22, hσ23] at h
    linear_combination h
  have heq3 : (A 0 0 j₁ * A 0 1 j₂) * (A 0 2 j₄ * A 0 3 j₃) +
      (A 1 0 j₁ * A 1 1 j₂) * (A 1 2 j₄ * A 1 3 j₃) = -s := by
    have h := hA σ₃
    rw [hs3, Fin.sum_univ_two, Fin.prod_univ_four, Fin.prod_univ_four,
      hσ30, hσ31, hσ32, hσ33] at h
    linear_combination h
  have heq4 : (A 0 0 j₂ * A 0 1 j₁) * (A 0 2 j₄ * A 0 3 j₃) +
      (A 1 0 j₂ * A 1 1 j₁) * (A 1 2 j₄ * A 1 3 j₃) = s := by
    have h := hA σ₄
    rw [hs4, Fin.sum_univ_two, Fin.prod_univ_four, Fin.prod_univ_four,
      hσ40, hσ41, hσ42, hσ43] at h
    linear_combination h
  have hv₁ : A 1 2 j₃ * A 1 3 j₄ ≠ 0 :=
    mul_ne_zero (two_term_four_full_support h2 hA 1 2 j₃) (two_term_four_full_support h2 hA 1 3 j₄)
  have hq₁ : A 1 0 j₁ * A 1 1 j₂ ≠ 0 :=
    mul_ne_zero (two_term_four_full_support h2 hA 1 0 j₁) (two_term_four_full_support h2 hA 1 1 j₂)
  refine ⟨?_, ?_, ?_⟩
  · exact block4_shared_zero hv₁ heq1 heq2
  · intro hu
    have heq1' : (A 0 2 j₃ * A 0 3 j₄) * (A 0 0 j₁ * A 0 1 j₂) +
        (A 1 2 j₃ * A 1 3 j₄) * (A 1 0 j₁ * A 1 1 j₂) = s := by linear_combination heq1
    have heq3' : (A 0 2 j₄ * A 0 3 j₃) * (A 0 0 j₁ * A 0 1 j₂) +
        (A 1 2 j₄ * A 1 3 j₃) * (A 1 0 j₁ * A 1 1 j₂) = -s := by linear_combination heq3
    exact block4_shared_zero hq₁ heq1' heq3' hu
  · exact block4_dichotomy hs heq1 heq2 heq3 heq4

/-- On rows `{0, 1}`, no two vanishing `2 × 2` permanents can share a column `a`. -/
private lemma no_two_vanishing_top {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {A : Fin 2 → Fin 4 → Fin 4 → R} (hA : IsHadamardDet A)
    {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h0ab : perm2 (A 0) 0 1 a b = 0)
    (h0ac : perm2 (A 0) 0 1 a c = 0) : False := by
  have h1ab : perm2 (A 1) 0 1 a b = 0 :=
    (block4_apply h2 hA hab hac had hbc hbd hcd).1 h0ab
  have h1ac : perm2 (A 1) 0 1 a c = 0 :=
    (block4_apply h2 hA hac hab had hbc.symm hcd hbd).1 h0ac
  have hdet0 : A 0 0 b * A 0 1 c = A 0 0 c * A 0 1 b :=
    sharing_col_forces_det_zero (two_term_four_full_support h2 hA 0 0 a) h0ab h0ac
  have hdet1 : A 1 0 b * A 1 1 c = A 1 0 c * A 1 1 b :=
    sharing_col_forces_det_zero (two_term_four_full_support h2 hA 1 0 a) h1ab h1ac
  let σ₁ := perm4Of b c a d hbc hab.symm hbd hac.symm hcd had
  let σ₂ := σ₁ * Equiv.swap 0 1
  have hσ10 : σ₁ 0 = b := rfl
  have hσ11 : σ₁ 1 = c := rfl
  have hσ12 : σ₁ 2 = a := rfl
  have hσ13 : σ₁ 3 = d := rfl
  have hσ20 : σ₂ 0 = c := by simp [σ₂, Equiv.Perm.mul_apply, hσ11]
  have hσ21 : σ₂ 1 = b := by simp [σ₂, Equiv.Perm.mul_apply, hσ10]
  have hσ22 : σ₂ 2 = a := by simp [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ12]
  have hσ23 : σ₂ 3 = d := by simp [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ13]
  have h1 := hA σ₁
  have h2eq := hA σ₂
  have hsign : ((Equiv.Perm.sign σ₂ : ℤ) : R) = -((Equiv.Perm.sign σ₁ : ℤ) : R) := by
    simp [σ₂, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  have heq : (∑ k : Fin 2, ∏ i : Fin 4, A k i (σ₁ i)) =
      (∑ k : Fin 2, ∏ i : Fin 4, A k i (σ₂ i)) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four,
      hσ10, hσ11, hσ12, hσ13, hσ20, hσ21, hσ22, hσ23]
    linear_combination (A 0 2 a * A 0 3 d) * hdet0 + (A 1 2 a * A 1 3 d) * hdet1
  rw [h1, h2eq, hsign] at heq
  have h2s : (2 : R) * ((Equiv.Perm.sign σ₁ : ℤ) : R) = 0 := by linear_combination heq
  have hs : ((Equiv.Perm.sign σ₁ : ℤ) : R) * ((Equiv.Perm.sign σ₁ : ℤ) : R) = 1 :=
    sign_cast_mul_self σ₁
  apply h2
  calc
    (2 : R) = 2 * 1 := (mul_one 2).symm
    _ = 2 * (((Equiv.Perm.sign σ₁ : ℤ) : R) * ((Equiv.Perm.sign σ₁ : ℤ) : R)) := by rw [hs]
    _ = (2 * ((Equiv.Perm.sign σ₁ : ℤ) : R)) * ((Equiv.Perm.sign σ₁ : ℤ) : R) := by ring
    _ = 0 := by rw [h2s, zero_mul]

/-- On rows `{2, 3}`, no two vanishing `2 × 2` permanents can share a column `a`. -/
private lemma no_two_vanishing_bot {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {A : Fin 2 → Fin 4 → Fin 4 → R} (hA : IsHadamardDet A)
    {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h0ab : perm2 (A 0) 2 3 a b = 0)
    (h0ac : perm2 (A 0) 2 3 a c = 0) : False := by
  have h1ab : perm2 (A 1) 2 3 a b = 0 :=
    (block4_apply h2 hA hcd hac.symm hbc.symm had.symm hbd.symm hab).2.1 h0ab
  have h1ac : perm2 (A 1) 2 3 a c = 0 :=
    (block4_apply h2 hA hbd hab.symm hbc had.symm hcd.symm hac).2.1 h0ac
  have hdet0 : A 0 2 b * A 0 3 c = A 0 2 c * A 0 3 b :=
    sharing_col_forces_det_zero (two_term_four_full_support h2 hA 0 2 a) h0ab h0ac
  have hdet1 : A 1 2 b * A 1 3 c = A 1 2 c * A 1 3 b :=
    sharing_col_forces_det_zero (two_term_four_full_support h2 hA 1 2 a) h1ab h1ac
  let σ₁ := perm4Of a d b c had hab hac hbd.symm hcd.symm hbc
  let σ₂ := σ₁ * Equiv.swap 2 3
  have hσ10 : σ₁ 0 = a := rfl
  have hσ11 : σ₁ 1 = d := rfl
  have hσ12 : σ₁ 2 = b := rfl
  have hσ13 : σ₁ 3 = c := rfl
  have hσ20 : σ₂ 0 = a := by simp [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ10]
  have hσ21 : σ₂ 1 = d := by simp [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ11]
  have hσ22 : σ₂ 2 = c := by simp [σ₂, Equiv.Perm.mul_apply, hσ13]
  have hσ23 : σ₂ 3 = b := by simp [σ₂, Equiv.Perm.mul_apply, hσ12]
  have h1 := hA σ₁
  have h2eq := hA σ₂
  have hsign : ((Equiv.Perm.sign σ₂ : ℤ) : R) = -((Equiv.Perm.sign σ₁ : ℤ) : R) := by
    simp [σ₂, map_mul, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  have heq : (∑ k : Fin 2, ∏ i : Fin 4, A k i (σ₁ i)) =
      (∑ k : Fin 2, ∏ i : Fin 4, A k i (σ₂ i)) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four,
      hσ10, hσ11, hσ12, hσ13, hσ20, hσ21, hσ22, hσ23]
    linear_combination (A 0 0 a * A 0 1 d) * hdet0 + (A 1 0 a * A 1 1 d) * hdet1
  rw [h1, h2eq, hsign] at heq
  have h2s : (2 : R) * ((Equiv.Perm.sign σ₁ : ℤ) : R) = 0 := by linear_combination heq
  have hs : ((Equiv.Perm.sign σ₁ : ℤ) : R) * ((Equiv.Perm.sign σ₁ : ℤ) : R) = 1 :=
    sign_cast_mul_self σ₁
  apply h2
  calc
    (2 : R) = 2 * 1 := (mul_one 2).symm
    _ = 2 * (((Equiv.Perm.sign σ₁ : ℤ) : R) * ((Equiv.Perm.sign σ₁ : ℤ) : R)) := by rw [hs]
    _ = (2 * ((Equiv.Perm.sign σ₁ : ℤ) : R)) * ((Equiv.Perm.sign σ₁ : ℤ) : R) := by ring
    _ = 0 := by rw [h2s, zero_mul]

/-- Symmetry of `perm2` in its two column arguments. -/
private lemma perm2_comm {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R)
    (r₀ r₁ c₀ c₁ : Fin 4) : perm2 M r₀ r₁ c₀ c₁ = perm2 M r₀ r₁ c₁ c₀ := by
  unfold perm2
  ring

/-- **Main Theorem 1:** No 2-term Hadamard-determinant identity exists at `n = 4`
    over any integral domain `R` with `(2 : R) ≠ 0`. -/
theorem no_two_term_hadamardDet_four {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) (A : Fin 2 → Fin 4 → Fin 4 → R) (hA : IsHadamardDet A) : False := by
  have d01 : perm2 (A 0) 0 1 0 1 = 0 ∨ perm2 (A 0) 2 3 2 3 = 0 :=
    (block4_apply h2 hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
  have d02 : perm2 (A 0) 0 1 0 2 = 0 ∨ perm2 (A 0) 2 3 1 3 = 0 :=
    (block4_apply h2 hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
  have d03 : perm2 (A 0) 0 1 0 3 = 0 ∨ perm2 (A 0) 2 3 1 2 = 0 :=
    (block4_apply h2 hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
  rcases d01 with t01 | b23
  · rcases d02 with t02 | b13
    · exact no_two_vanishing_top h2 hA (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t01 t02
    · rcases d03 with t03 | b12
      · exact no_two_vanishing_top h2 hA (a := 0) (b := 1) (c := 3) (d := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t01 t03
      · exact no_two_vanishing_bot h2 hA (a := 1) (b := 3) (c := 2) (d := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b13 b12
  · rcases d02 with t02 | b13
    · rcases d03 with t03 | b12
      · exact no_two_vanishing_top h2 hA (a := 0) (b := 2) (c := 3) (d := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t02 t03
      · have b21 : perm2 (A 0) 2 3 2 1 = 0 := by rwa [perm2_comm]
        exact no_two_vanishing_bot h2 hA (a := 2) (b := 3) (c := 1) (d := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b23 b21
    · have b32 : perm2 (A 0) 2 3 3 2 = 0 := by rwa [perm2_comm]
      have b31 : perm2 (A 0) 2 3 3 1 = 0 := by rwa [perm2_comm]
      exact no_two_vanishing_bot h2 hA (a := 3) (b := 2) (c := 1) (d := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b32 b31

/-- **Main Theorem 2:** No 2-term Hadamard-determinant identity exists at any size `n + 4`
    over any integral domain `R` with `(2 : R) ≠ 0`. -/
theorem no_two_term_hadamardDet {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) (n : ℕ) :
    ¬ ∃ A : Fin 2 → Fin (n + 4) → Fin (n + 4) → R, IsHadamardDet A := by
  rintro ⟨A, hA⟩
  have hcast : 3 + n + 1 = n + 4 := by omega
  let A' : Fin 2 → Fin (3 + n + 1) → Fin (3 + n + 1) → R :=
    fun k i j => A k (Fin.cast hcast i) (Fin.cast hcast j)
  have hA' : IsHadamardDet A' := by
    intro σ
    let e : Fin (3 + n + 1) ≃ Fin (n + 4) := finCongr hcast
    let σ' : Equiv.Perm (Fin (n + 4)) := e.permCongr σ
    have h := hA σ'
    have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr e σ
    rw [hsign] at h
    rw [← h]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hcomp : (∏ i : Fin (3 + n + 1), A k (e i) (σ' (e i))) =
        ∏ i : Fin (n + 4), A k i (σ' i) :=
      Equiv.prod_comp e (fun i => A k i (σ' i))
    rw [← hcomp]
    refine Finset.prod_congr rfl ?_
    intro i _
    simp [A', σ', e, Equiv.permCongr_apply]
  rcases IsHadamardDet.restrictSize n ⟨A', hA'⟩ with ⟨B, hB⟩
  exact no_two_term_hadamardDet_four h2 B hB

/-- **Main Theorem 3 (3-Term Full Support):** Every 3-term Hadamard-determinant identity
    at any size `n + 5` over any integral domain `R` with `(2 : R) ≠ 0` has all entries nonzero. -/
theorem three_term_full_support {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {n : ℕ}
    {A : Fin 3 → Fin (n + 5) → Fin (n + 5) → R} (hA : IsHadamardDet A)
    (k : Fin 3) (i j : Fin (n + 5)) : A k i j ≠ 0 := by
  intro hz
  rcases zero_entry_reduces_rank (r := 2) (n := n + 3) hA k i j hz with ⟨B, hB⟩
  exact no_two_term_hadamardDet h2 n ⟨B, hB⟩

/-- Concrete instantiations for `ℂ` and `ℚ`. -/
theorem no_two_term_complex (n : ℕ) :
    ¬ ∃ A : Fin 2 → Fin (n + 4) → Fin (n + 4) → ℂ, IsHadamardDet A :=
  no_two_term_hadamardDet (by norm_num) n

theorem no_two_term_rat (n : ℕ) :
    ¬ ∃ A : Fin 2 → Fin (n + 4) → Fin (n + 4) → ℚ, IsHadamardDet A :=
  no_two_term_hadamardDet (by norm_num) n

theorem three_term_five_complex_full_support
    {A : Fin 3 → Fin 5 → Fin 5 → ℂ} (hA : IsHadamardDet A)
    (k : Fin 3) (i j : Fin 5) : A k i j ≠ 0 :=
  three_term_full_support (n := 0) (by norm_num) hA k i j

theorem three_term_five_rat_full_support
    {A : Fin 3 → Fin 5 → Fin 5 → ℚ} (hA : IsHadamardDet A)
    (k : Fin 3) (i j : Fin 5) : A k i j ≠ 0 :=
  three_term_full_support (n := 0) (by norm_num) hA k i j

/-! ### Section 5: BREAK Tests (Sharpness at `n = 3` over `ZMod 7` and `ℂ`, and at `2 = 0` over `ZMod 2`) -/

/-- General sharpness construction at `n = 3`: whenever `ω^2 + ω + 1 = 0` and
    `u * (ω^2 - ω) = 1` in `R`, a 2-term Hadamard-determinant identity exists at `n = 3`. -/
def threeWitness {R : Type*} [CommRing R] (ω u : R) : Fin 2 → Fin 3 → Fin 3 → R
  | 0 => ![![u, u, u], ![1, ω, ω ^ 2], ![1, ω ^ 2, ω]]
  | 1 => ![![-u, -u, -u], ![1, ω ^ 2, ω], ![1, ω, ω ^ 2]]

theorem two_term_three_of_root {R : Type*} [CommRing R] {ω u : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hu : u * (ω ^ 2 - ω) = 1) :
    IsHadamardDet (threeWitness ω u) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
  intro σ
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x; fin_cases x <;> simp
  rcases hfin3 (σ 0) with h0 | h0 | h0 <;>
  rcases hfin3 (σ 1) with h1 | h1 | h1 <;>
  rcases hfin3 (σ 2) with h2 | h2 | h2
  all_goals try exact absurd (h0.trans h1.symm) h01
  all_goals try exact absurd (h0.trans h2.symm) h02
  all_goals try exact absurd (h1.trans h2.symm) h12
  · have hσ : σ = 1 := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hσ]; simp [Fin.sum_univ_two, Fin.prod_univ_three, threeWitness]
    linear_combination hu - u * hω4
  · have hσ : σ = Equiv.swap 1 2 := by
      ext x; fin_cases x <;> simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne]
    rw [hσ]; simp [Fin.sum_univ_two, Fin.prod_univ_three, threeWitness, Equiv.swap_apply_of_ne_of_ne]
    linear_combination -hu + u * hω4
  · have hσ : σ = Equiv.swap 0 1 := by
      ext x; fin_cases x <;> simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne]
    rw [hσ]; simp [Fin.sum_univ_two, Fin.prod_univ_three, threeWitness, Equiv.swap_apply_of_ne_of_ne]
    linear_combination -hu
  · have hσ : σ = Equiv.swap 0 1 * Equiv.swap 1 2 := by
      ext x; fin_cases x <;> simp [h0, h1, h2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    rw [hσ]; simp [Fin.sum_univ_two, Fin.prod_univ_three, threeWitness, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne]
    linear_combination hu
  · have hσ : σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
      ext x; fin_cases x <;> simp [h0, h1, h2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    rw [hσ]; simp [Fin.sum_univ_two, Fin.prod_univ_three, threeWitness, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne]
    linear_combination hu
  · have hσ : σ = Equiv.swap 0 2 := by
      ext x; fin_cases x <;> simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne]
    rw [hσ]; simp [Fin.sum_univ_two, Fin.prod_univ_three, threeWitness, Equiv.swap_apply_of_ne_of_ne]
    linear_combination -hu

/-- **BREAK 1a:** Over `ZMod 7`, an explicit 2-term identity exists at `n = 3` (`ω = 2, u = 4`). -/
theorem break_two_term_three_zmod7 :
    ∃ A : Fin 2 → Fin 3 → Fin 3 → ZMod 7, IsHadamardDet A :=
  ⟨threeWitness (2 : ZMod 7) (4 : ZMod 7),
    two_term_three_of_root (by decide) (by decide)⟩

/-- **BREAK 1b:** Over `ℂ`, an explicit 2-term identity exists at `n = 3`, proving `n ≥ 4`
    in `no_two_term_complex` is sharp. -/
theorem break_two_term_three_complex :
    ∃ A : Fin 2 → Fin 3 → Fin 3 → ℂ, IsHadamardDet A := by
  let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hω : ω ^ 2 + ω + 1 = 0 := by
    apply Complex.ext
    · simp only [ω, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    · simp only [ω, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have hdiff : ω ^ 2 - ω ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [ω, sq, Complex.sub_im, Complex.mul_im, Complex.zero_im] at him
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨threeWitness ω (ω ^ 2 - ω)⁻¹, two_term_three_of_root hω (inv_mul_cancel₀ hdiff)⟩

/-- **BREAK 2:** Over `ZMod 2` (where `2 = 0`), a 1-term (hence 2-term) identity exists at `n = 4`,
    proving the hypothesis `(2 : R) ≠ 0` is sharp. -/
theorem break_one_term_four_zmod2 :
    ∃ A : Fin 1 → Fin 4 → Fin 4 → ZMod 2, IsHadamardDet A := by
  refine ⟨fun _ _ _ => 1, fun σ => ?_⟩
  simp only [Fin.sum_univ_one, Finset.prod_const_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem break_two_term_four_zmod2 :
    ∃ A : Fin 2 → Fin 4 → Fin 4 → ZMod 2, IsHadamardDet A := by
  refine ⟨fun k _ _ => if k = 0 then 1 else 0, fun σ => ?_⟩
  simp only [Fin.sum_univ_two, Fin.prod_univ_four]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end KBL.PermDetRankThreeObs

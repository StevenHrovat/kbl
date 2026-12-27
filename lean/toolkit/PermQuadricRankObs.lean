import Mathlib

/-!
# KBL Toolkit Brick 2nh: Permanent quadric-product rank invariants, Laplace 6-term upper bound, border reduction for b7b6d652d8db, and separated-block rank-6 break

Supports the permanent quadric-rank family on OpenGoat `pnp` (question `8794080e6e3e`,
parent `45386f20e757`, open 63p L2 t0 certified-cut row `b7b6d652d8db`:
"over Q, perm_4 is not a sum of 5 products of two homogeneous quadrics, so Laplace's 6 is exact").

This brick establishes reusable, Mathlib-only algebraic lemmas over any commutative ring `R`
(and field `K` for the rank lower bound):

1. **Laplace 6-term upper bound (`perm4_eq_laplace_6`):** explicit decomposition of `perm4 R`
   as a sum of 6 products of homogeneous quadrics (`2 × 2` permanents on rows `{0, 1}` times
   complementary `2 × 2` permanents on rows `{2, 3}`), over every commutative ring `R`.
2. **Exact `X_{0,0}`-linearity for `b7b6d652d8db` (`P_eq_linear`, `P_one_sub_P_zero`):**
   for the row's exact polynomial `P t` in `MvPolynomial {z : Fin 4 × Fin 4 // z ≠ (0, 0)} R`,
   `P t = t * minor3 + P 0`, so `P 1 - P 0 = minor3` (the `3 × 3` permanent on `{1,2,3}²`).
3. **Border-killing reduction (`killBorder`, `b7b6_border_reduction`):** the `R`-algebra
   homomorphism killing row 0 and column 0 preserves homogeneity, annihilates `P 0`, maps
   `P 1 - P 0` to `perm3 R`, and reduces any 5-term normal-form witness of `b7b6d652d8db`
   into a homogeneous system in `MvPolynomial (Fin 3 × Fin 3) R`.
4. **Separated-block lower bound = 6 (BREAK: `separated_quadric_rank_ge_six`):** over any
   field `K`, if `perm4 K = ∑ r : Fin k, F r * G r` with every `F r` depending only on rows
   `{0, 1}` and every `G r` depending only on rows `{2, 3}`, then `6 ≤ k`. Hence any
   hypothetical `< 6`-term quadric decomposition of `perm_4` must use cross-row quadrics.

COUNT / WHY-LINKS / TICKS:
- COUNT: 6 Laplace complementary column pairs, exact `X_{0,0}` linear expansion, border-killing
  projection to `Fin 3 × Fin 3`, and `6 × 6` identity-matrix factorization lower bound.
- WHY-LINKS: open 63p row `b7b6d652d8db` (parent `45386f20e757`, question `8794080e6e3e`)
  directly uses `P 1 - P 0` and `P 0` over `ℚ`.
- TICKS: `perm3`, `perm4`, `laplaceTop`, `laplaceBot`, `laplaceTop_isHomogeneous`,
  `laplaceBot_isHomogeneous`, `perm4_eq_laplace_6`, `P_eq_linear`, `P_one_sub_P_zero`,
  `killBorder_isHomogeneous`, `killBorder_P_zero`, `killBorder_P_one_sub_P_zero`,
  `b7b6_border_reduction`, `eval_perm4_pair`, `separated_quadric_rank_ge_six`, and `ℚ`
  specializations.
- BREAK FIRST: `separated_quadric_rank_ge_six` shows that without cross-row quadrics mixing
  rows `{0, 1}` and `{2, 3}`, 5 terms are impossible over any field.
- WHERE doubt sits: closing `b7b6d652d8db` itself (ruling out cross-row quadrics over `ℚ`)
  remains open.

Created with AI assistance (hunt/2026-12-27-0552).
-/

namespace KBL.PermQuadricRankObs

open Finset MvPolynomial

/-- The `3 × 3` permanent polynomial over `R`. -/
noncomputable def perm3 (R : Type*) [CommRing R] : MvPolynomial (Fin 3 × Fin 3) R :=
  ∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, X (i, σ i)

/-- The `4 × 4` permanent polynomial over `R`. -/
noncomputable def perm4 (R : Type*) [CommRing R] : MvPolynomial (Fin 4 × Fin 4) R :=
  ∑ σ : Equiv.Perm (Fin 4), ∏ i : Fin 4, X (i, σ i)

/-- The 6 complementary 2-column pairs of `Fin 4`: `(a, b, c, d)` with `{a, b} ∪ {c, d} = Fin 4`. -/
def colPair : Fin 6 → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1, 2, 3)
  | ⟨1, _⟩ => (0, 2, 1, 3)
  | ⟨2, _⟩ => (0, 3, 1, 2)
  | ⟨3, _⟩ => (1, 2, 0, 3)
  | ⟨4, _⟩ => (1, 3, 0, 2)
  | ⟨5, _⟩ => (2, 3, 0, 1)

/-- Top `2 × 2` permanent quadric on rows `{0, 1}` for column pair `k`. -/
noncomputable def laplaceTop (R : Type*) [CommRing R] (k : Fin 6) :
    MvPolynomial (Fin 4 × Fin 4) R :=
  let (a, b, _, _) := colPair k
  X ((0 : Fin 4), a) * X ((1 : Fin 4), b) + X ((0 : Fin 4), b) * X ((1 : Fin 4), a)

/-- Bottom `2 × 2` permanent quadric on rows `{2, 3}` for column pair `k`. -/
noncomputable def laplaceBot (R : Type*) [CommRing R] (k : Fin 6) :
    MvPolynomial (Fin 4 × Fin 4) R :=
  let (_, _, c, d) := colPair k
  X ((2 : Fin 4), c) * X ((3 : Fin 4), d) + X ((2 : Fin 4), d) * X ((3 : Fin 4), c)

private theorem quad_pair_isHomogeneous {R : Type*} [CommRing R] {σ : Type*}
    (x y z w : σ) :
    (X x * X y + X z * X w : MvPolynomial σ R).IsHomogeneous 2 := by
  have h1 : (X x * X y : MvPolynomial σ R).IsHomogeneous 2 :=
    (isHomogeneous_X R x).mul (isHomogeneous_X R y)
  have h2 : (X z * X w : MvPolynomial σ R).IsHomogeneous 2 :=
    (isHomogeneous_X R z).mul (isHomogeneous_X R w)
  exact h1.add h2

/-- Every top Laplace factor is homogeneous of degree 2. -/
theorem laplaceTop_isHomogeneous (R : Type*) [CommRing R] (k : Fin 6) :
    (laplaceTop R k).IsHomogeneous 2 := by
  fin_cases k <;> exact quad_pair_isHomogeneous _ _ _ _

/-- Every bottom Laplace factor is homogeneous of degree 2. -/
theorem laplaceBot_isHomogeneous (R : Type*) [CommRing R] (k : Fin 6) :
    (laplaceBot R k).IsHomogeneous 2 := by
  fin_cases k <;> exact quad_pair_isHomogeneous _ _ _ _

/-- Construct a permutation of `Fin 4` from `(k, b₁, b₂) : Fin 6 × Bool × Bool`. -/
private def laplacePermFun (x : Fin 6 × Bool × Bool) : Fin 4 → Fin 4 :=
  let (a, b, c, d) := colPair x.1
  let (a', b') := if x.2.1 then (b, a) else (a, b)
  let (c', d') := if x.2.2 then (d, c) else (c, d)
  fun i => match i with
    | ⟨0, _⟩ => a'
    | ⟨1, _⟩ => b'
    | ⟨2, _⟩ => c'
    | ⟨3, _⟩ => d'

private theorem laplacePermFun_bijective (x : Fin 6 × Bool × Bool) :
    Function.Bijective (laplacePermFun x) := by
  rcases x with ⟨k, b₁, b₂⟩
  fin_cases k <;> cases b₁ <;> cases b₂ <;> decide

private noncomputable def laplacePerm (x : Fin 6 × Bool × Bool) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (laplacePermFun x) (laplacePermFun_bijective x)

private def decodeLaplace (σ : Equiv.Perm (Fin 4)) : Fin 6 × Bool × Bool :=
  let u := min (σ 0) (σ 1)
  let v := max (σ 0) (σ 1)
  let k : Fin 6 :=
    if u = 0 ∧ v = 1 then 0
    else if u = 0 ∧ v = 2 then 1
    else if u = 0 ∧ v = 3 then 2
    else if u = 1 ∧ v = 2 then 3
    else if u = 1 ∧ v = 3 then 4
    else 5
  (k, decide (σ 1 < σ 0), decide (σ 3 < σ 2))

private theorem decodeLaplace_left_inv (x : Fin 6 × Bool × Bool) :
    decodeLaplace (laplacePerm x) = x := by
  rcases x with ⟨k, b₁, b₂⟩
  fin_cases k <;> cases b₁ <;> cases b₂ <;>
    simp [decodeLaplace, laplacePerm, laplacePermFun, colPair]

private theorem laplacePerm_bijective : Function.Bijective laplacePerm := by
  have hinj : Function.Injective laplacePerm := Function.LeftInverse.injective decodeLaplace_left_inv
  exact (Fintype.bijective_iff_injective_and_card laplacePerm).2 ⟨hinj, by decide⟩

/-- Laplace's 6-term upper bound: `perm4 R` is a sum of 6 products of homogeneous quadrics
    over every commutative ring `R`. -/
theorem perm4_eq_laplace_6 (R : Type*) [CommRing R] :
    perm4 R = ∑ k : Fin 6, laplaceTop R k * laplaceBot R k := by
  unfold perm4
  rw [← Fintype.sum_equiv (Equiv.ofBijective laplacePerm laplacePerm_bijective)
    (fun x => ∏ i : Fin 4, X (i, laplacePerm x i))
    (fun σ => ∏ i : Fin 4, X (i, σ i)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.prod_univ_four]
  fin_cases k <;>
    · simp only [laplacePerm, Equiv.ofBijective_apply, laplacePermFun, laplaceTop, laplaceBot,
        colPair, ↓reduceIte, Bool.false_eq_true]
      ring

/-! ### Section 2: Exact `b7b6d652d8db` setup and `X_{0,0}`-linearity -/

/-- The 15 variables other than `(0, 0)`, matching `b7b6d652d8db`. -/
abbrev J := {z : Fin 4 × Fin 4 // z ≠ (0, 0)}

/-- The `4 × 4` matrix with `(0, 0)` replaced by `t`, matching `b7b6d652d8db`. -/
noncomputable def Y (R : Type*) [CommRing R] (t : MvPolynomial J R)
    (z : Fin 4 × Fin 4) : MvPolynomial J R :=
  if h : z = (0, 0) then t else X ⟨z, h⟩

/-- The specialized `4 × 4` permanent `P t`, matching `b7b6d652d8db`. -/
noncomputable def P (R : Type*) [CommRing R] (t : MvPolynomial J R) : MvPolynomial J R :=
  ∑ σ : Equiv.Perm (Fin 4), ∏ i : Fin 4, Y R t (i, σ i)

/-- The `(0, 0)`-minor `3 × 3` permanent embedded in `MvPolynomial J R`. -/
noncomputable def minor3 (R : Type*) [CommRing R] : MvPolynomial J R :=
  ∑ τ : Equiv.Perm (Fin 3), ∏ i : Fin 3,
    X ⟨(i.succ, (τ i).succ), by intro h; exact Fin.succ_ne_zero i (congrArg Prod.fst h)⟩

private def liftPerm3 (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun := Fin.cases 0 (fun i => (τ i).succ)
  invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private theorem liftPerm3_succ (τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    liftPerm3 τ i.succ = (τ i).succ := rfl

/-- `P t` is linear in `t`: `P t = t * minor3 + P 0`. -/
theorem P_eq_linear (R : Type*) [CommRing R] (t : MvPolynomial J R) :
    P R t = t * minor3 R + P R 0 := by
  unfold P
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin 4) => σ 0 = 0)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin 4) => σ 0 = 0)
    (f := fun σ => ∏ i : Fin 4, Y R 0 (i, σ i))]
  have hne :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => ¬ σ 0 = 0),
        ∏ i : Fin 4, Y R t (i, σ i)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => ¬ σ 0 = 0),
        ∏ i : Fin 4, Y R 0 (i, σ i) := by
    refine Finset.sum_congr rfl fun σ hσ => Finset.prod_congr rfl fun i _ => ?_
    have hσ0 : σ 0 ≠ 0 := (Finset.mem_filter.mp hσ).2
    have hpair : (i, σ i) ≠ (0, 0) := by
      intro h
      have hi : i = 0 := congrArg Prod.fst h
      have hs : σ i = 0 := congrArg Prod.snd h
      subst hi; exact hσ0 hs
    simp [Y, hpair]
  have hzero :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 0 = 0),
        ∏ i : Fin 4, Y R 0 (i, σ i)) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hσ0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
    rw [Fin.prod_univ_succ, hσ0]
    simp [Y]
  have hfix :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 0 = 0),
        ∏ i : Fin 4, Y R t (i, σ i)) = t * minor3 R := by
    unfold minor3
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun σ hσ =>
      { toFun := fun i => (σ i.succ).pred (by
          intro h0
          have hσ0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
          exact Fin.succ_ne_zero i (σ.injective (h0.trans hσ0.symm)))
        invFun := fun j => (σ.symm j.succ).pred (by
          intro h0
          have hσ0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
          have hsym : σ.symm 0 = 0 := by simpa [hσ0] using σ.symm_apply_apply 0
          exact Fin.succ_ne_zero j (σ.symm.injective (h0.trans hsym.symm)))
        left_inv := fun i => by simp
        right_inv := fun j => by simp }) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro σ₁ h₁ σ₂ h₂ h
      have h10 : σ₁ 0 = 0 := (Finset.mem_filter.mp h₁).2
      have h20 : σ₂ 0 = 0 := (Finset.mem_filter.mp h₂).2
      refine Equiv.ext fun i => ?_
      cases i using Fin.cases with
      | zero => exact h10.trans h20.symm
      | succ k =>
        have hk := congrArg (fun τ : Equiv.Perm (Fin 3) => (τ k).succ) h
        simpa using hk
    · intro τ _
      refine ⟨liftPerm3 τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      refine Equiv.ext fun i => ?_
      simp [liftPerm3_succ]
    · intro σ hσ
      have hσ0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
      rw [Fin.prod_univ_succ]
      have hY0 : Y R t (0, σ 0) = t := by simp [Y, hσ0]
      rw [hY0]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne0 : (i.succ, σ i.succ) ≠ (0, 0) := by
        intro h; exact Fin.succ_ne_zero i (congrArg Prod.fst h)
      simp [Y, hne0]
  rw [hne, hzero, zero_add, hfix]

/-- Exact identification of `P 1 - P 0` in `b7b6d652d8db` as `minor3`. -/
theorem P_one_sub_P_zero (R : Type*) [CommRing R] :
    P R 1 - P R 0 = minor3 R := by
  rw [P_eq_linear R 1, one_mul, add_sub_cancel_right]

/-! ### Section 3: Border-killing projection `killBorder` and reduction of `b7b6d652d8db` -/

/-- Algebra homomorphism killing row 0 and column 0, sending `(i.succ, j.succ)` to `(i, j)`. -/
noncomputable def killBorder (R : Type*) [CommRing R] :
    MvPolynomial J R →ₐ[R] MvPolynomial (Fin 3 × Fin 3) R :=
  aeval fun z : J =>
    if h1 : z.1.1 = 0 then 0
    else if h2 : z.1.2 = 0 then 0
    else X (z.1.1.pred h1, z.1.2.pred h2)

/-- `killBorder` preserves homogeneity of every degree `d`. -/
theorem killBorder_isHomogeneous (R : Type*) [CommRing R] {d : ℕ}
    {p : MvPolynomial J R} (hp : p.IsHomogeneous d) :
    (killBorder R p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hdeg : ∑ x ∈ m.support, m x = d := by
    have := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  have hprod : (∏ x ∈ m.support, (killBorder R (X x)) ^ (m x)).IsHomogeneous
      (∑ x ∈ m.support, m x) := by
    refine IsHomogeneous.prod _ _ _ fun x _ => ?_
    have h1 : (killBorder R (X x)).IsHomogeneous 1 := by
      unfold killBorder
      simp only [aeval_X]
      split_ifs
      · exact isHomogeneous_zero _ _ 1
      · exact isHomogeneous_zero _ _ 1
      · exact isHomogeneous_X R _
    simpa [mul_one] using h1.pow (m x)
  rw [hdeg] at hprod
  have hc : (killBorder R (C (p.coeff m))).IsHomogeneous 0 := by
    unfold killBorder
    rw [aeval_C]
    exact isHomogeneous_C _ _
  have hprod' : (∏ x ∈ m.support, killBorder R (X x ^ m x)).IsHomogeneous d := by
    simpa only [map_pow] using hprod
  simpa [zero_add] using hc.mul hprod'

/-- `killBorder` annihilates `P 0`. -/
theorem killBorder_P_zero (R : Type*) [CommRing R] :
    killBorder R (P R 0) = 0 := by
  unfold P
  rw [map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [map_prod, Fin.prod_univ_succ]
  have h0 : killBorder R (Y R 0 (0, σ 0)) = 0 := by
    unfold Y
    split_ifs with h
    · exact map_zero _
    · unfold killBorder
      simp
  rw [h0, zero_mul]

/-- `killBorder` maps `P 1 - P 0` to `perm3 R`. -/
theorem killBorder_P_one_sub_P_zero (R : Type*) [CommRing R] :
    killBorder R (P R 1 - P R 0) = perm3 R := by
  rw [P_one_sub_P_zero]
  unfold minor3 perm3
  rw [map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold killBorder
  simp [Fin.succ_ne_zero]

/-- Border reduction for `b7b6d652d8db`: any solution to the two equations of `b7b6d652d8db`
    over `R` projects to a homogeneous system for `perm3 R` and `0` in `MvPolynomial (Fin 3 × Fin 3) R`. -/
theorem b7b6_border_reduction (R : Type*) [CommRing R]
    (l q : MvPolynomial J R) (L M Q R_ : Fin 4 → MvPolynomial J R)
    (hl : l.IsHomogeneous 1) (hq : q.IsHomogeneous 2)
    (hH : ∀ i, (L i).IsHomogeneous 1 ∧ (M i).IsHomogeneous 1 ∧
      (Q i).IsHomogeneous 2 ∧ (R_ i).IsHomogeneous 2)
    (h1 : P R 1 - P R 0 = (∑ i, (L i * R_ i + M i * Q i)) - l * (∑ i, L i * M i))
    (h0 : P R 0 = (∑ i, Q i * R_ i) - q * (∑ i, L i * M i)) :
    ∃ (l' q' : MvPolynomial (Fin 3 × Fin 3) R)
      (L' M' Q' R' : Fin 4 → MvPolynomial (Fin 3 × Fin 3) R),
      l'.IsHomogeneous 1 ∧ q'.IsHomogeneous 2 ∧
      (∀ i, (L' i).IsHomogeneous 1 ∧ (M' i).IsHomogeneous 1 ∧
        (Q' i).IsHomogeneous 2 ∧ (R' i).IsHomogeneous 2) ∧
      perm3 R = (∑ i, (L' i * R' i + M' i * Q' i)) - l' * (∑ i, L' i * M' i) ∧
      (0 : MvPolynomial (Fin 3 × Fin 3) R) =
        (∑ i, Q' i * R' i) - q' * (∑ i, L' i * M' i) := by
  refine ⟨killBorder R l, killBorder R q,
    fun i => killBorder R (L i), fun i => killBorder R (M i),
    fun i => killBorder R (Q i), fun i => killBorder R (R_ i),
    killBorder_isHomogeneous R hl, killBorder_isHomogeneous R hq,
    fun i => ⟨killBorder_isHomogeneous R (hH i).1, killBorder_isHomogeneous R (hH i).2.1,
      killBorder_isHomogeneous R (hH i).2.2.1, killBorder_isHomogeneous R (hH i).2.2.2⟩,
    ?_, ?_⟩
  · have := congrArg (killBorder R) h1
    rw [killBorder_P_one_sub_P_zero] at this
    simpa [map_sub, map_sum, map_add, map_mul] using this
  · have := congrArg (killBorder R) h0
    rw [killBorder_P_zero] at this
    simpa [map_sub, map_sum, map_add, map_mul] using this

/-! ### Section 4: Separated-block lower bound = 6 (BREAK theorem) -/

/-- A polynomial depends only on rows `{0, 1}`. -/
def DependsOnTopRows {R : Type*} [CommRing R] (f : MvPolynomial (Fin 4 × Fin 4) R) : Prop :=
  ∀ u v : Fin 4 × Fin 4 → R, (∀ z, z.1.val < 2 → u z = v z) → eval u f = eval v f

/-- A polynomial depends only on rows `{2, 3}`. -/
def DependsOnBotRows {R : Type*} [CommRing R] (g : MvPolynomial (Fin 4 × Fin 4) R) : Prop :=
  ∀ u v : Fin 4 × Fin 4 → R, (∀ z, 2 ≤ z.1.val → u z = v z) → eval u g = eval v g

/-- Evaluation point putting `1` at `(0, a), (1, b)` (from `colPair m`) and `(2, c), (3, d)`
    (from `colPair n`), and `0` elsewhere. -/
def evalPair (R : Type*) [CommRing R] (m n : Fin 6) : Fin 4 × Fin 4 → R :=
  let (a, b, _, _) := colPair m
  let (_, _, c, d) := colPair n
  fun z =>
    if z = (0, a) ∨ z = (1, b) ∨ z = (2, c) ∨ z = (3, d) then 1 else 0

/-- Evaluating `perm4 R` on `evalPair R m n` yields the `6 × 6` identity matrix. -/
theorem eval_perm4_pair (R : Type*) [CommRing R] (m n : Fin 6) :
    eval (evalPair R m n) (perm4 R) = if m = n then 1 else 0 := by
  rw [perm4_eq_laplace_6]
  simp only [map_sum, map_mul]
  fin_cases m <;> fin_cases n <;>
    simp [laplaceTop, laplaceBot, colPair, evalPair, Fin.sum_univ_six]

/-- **BREAK theorem**: Over any field `K`, if `perm4 K = ∑ r : Fin k, F r * G r` with every
    `F r` depending only on rows `{0, 1}` and every `G r` depending only on rows `{2, 3}`,
    then `6 ≤ k`. Thus any `< 6`-term quadric decomposition of `perm_4` must mix rows. -/
theorem separated_quadric_rank_ge_six (K : Type*) [Field K] {k : ℕ}
    (F G : Fin k → MvPolynomial (Fin 4 × Fin 4) K)
    (hTop : ∀ r, DependsOnTopRows (F r))
    (hBot : ∀ r, DependsOnBotRows (G r))
    (hEq : perm4 K = ∑ r : Fin k, F r * G r) : 6 ≤ k := by
  let U : Matrix (Fin 6) (Fin k) K := Matrix.of fun m r => eval (evalPair K m 0) (F r)
  let V : Matrix (Fin k) (Fin 6) K := Matrix.of fun r n => eval (evalPair K 0 n) (G r)
  have hUV : U * V = 1 := by
    ext m n
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hev := congrArg (eval (evalPair K m n)) hEq
    rw [eval_perm4_pair, map_sum] at hev
    rw [hev]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul]
    have hF : eval (evalPair K m 0) (F r) = eval (evalPair K m n) (F r) := by
      apply hTop r
      intro z hz
      unfold evalPair
      rcases z with ⟨i, j⟩
      fin_cases i <;> simp_all
    have hG : eval (evalPair K 0 n) (G r) = eval (evalPair K m n) (G r) := by
      apply hBot r
      intro z hz
      unfold evalPair
      rcases z with ⟨i, j⟩
      fin_cases i <;> simp_all
    simp only [U, V, Matrix.of_apply, hF, hG]
  have hsurj : Function.Surjective (Matrix.mulVecLin U) := by
    intro y
    refine ⟨V.mulVec y, ?_⟩
    change U.mulVec (V.mulVec y) = y
    rw [Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa using hle

/-- Specialization of `b7b6_border_reduction` to `ℚ`. -/
theorem b7b6_border_reduction_rat
    (l q : MvPolynomial J ℚ) (L M Q R_ : Fin 4 → MvPolynomial J ℚ)
    (hl : l.IsHomogeneous 1) (hq : q.IsHomogeneous 2)
    (hH : ∀ i, (L i).IsHomogeneous 1 ∧ (M i).IsHomogeneous 1 ∧
      (Q i).IsHomogeneous 2 ∧ (R_ i).IsHomogeneous 2)
    (h1 : P ℚ 1 - P ℚ 0 = (∑ i, (L i * R_ i + M i * Q i)) - l * (∑ i, L i * M i))
    (h0 : P ℚ 0 = (∑ i, Q i * R_ i) - q * (∑ i, L i * M i)) :
    ∃ (l' q' : MvPolynomial (Fin 3 × Fin 3) ℚ)
      (L' M' Q' R' : Fin 4 → MvPolynomial (Fin 3 × Fin 3) ℚ),
      l'.IsHomogeneous 1 ∧ q'.IsHomogeneous 2 ∧
      (∀ i, (L' i).IsHomogeneous 1 ∧ (M' i).IsHomogeneous 1 ∧
        (Q' i).IsHomogeneous 2 ∧ (R' i).IsHomogeneous 2) ∧
      perm3 ℚ = (∑ i, (L' i * R' i + M' i * Q' i)) - l' * (∑ i, L' i * M' i) ∧
      (0 : MvPolynomial (Fin 3 × Fin 3) ℚ) =
        (∑ i, Q' i * R' i) - q' * (∑ i, L' i * M' i) :=
  b7b6_border_reduction ℚ l q L M Q R_ hl hq hH h1 h0

/-- Specialization of `separated_quadric_rank_ge_six` to `ℚ`. -/
theorem separated_quadric_rank_ge_six_rat {k : ℕ}
    (F G : Fin k → MvPolynomial (Fin 4 × Fin 4) ℚ)
    (hTop : ∀ r, DependsOnTopRows (F r))
    (hBot : ∀ r, DependsOnBotRows (G r))
    (hEq : perm4 ℚ = ∑ r : Fin k, F r * G r) : 6 ≤ k :=
  separated_quadric_rank_ge_six ℚ F G hTop hBot hEq

end KBL.PermQuadricRankObs

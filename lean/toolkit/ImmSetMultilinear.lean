import Mathlib

/-!
# Brick 2ms: Set-Multilinearity of Iterated Matrix Multiplication (IMM_{w,d})

**Target:** OpenGoat `pnp` hub row `1f69dc20ec85` (prove drafted L2 t0 r1 60p,
owner `lead-not-equal`, parent `f366a7d8998c`: "places IMM in the set-multilinear
model the LST measure bounds").

## DMP / PDL IM Frame
- **SAY:** Over any commutative semiring `R`, any matrix width `w`, and any
  duplicate-free list `L : List (Fin d)` of layer indices, every entry `(a, b)`
  of the ordered product `(L.map (layerMat R d w)).prod` is set-multilinear on
  the block set `L.toFinset`: every monomial `m` in its support has total
  degree `1` in block `k` for each `k ∈ L` and `0` for each `k ∉ L`.
  Specializing to `L = List.finRange d`, `w = 3`, `R = ℚ`, entry `(0, 0)`
  settles `1f69dc20ec85`.
- **COUNT:** `d` variable blocks of `w * w` variables each (`Fin d × Fin w × Fin w`);
  `blockDeg m k = ∑ i : Fin w, ∑ j : Fin w, m (k, i, j)`.
- **WHY-LINKS:**
  1. [phase 0, 1.0] `blockDeg` is additive in the exponent `Finsupp` (`blockDeg_add`),
     vanishes on `0` (`blockDeg_zero`), and equals the indicator `1_{k = k₀}` on
     a single variable exponent (`blockDeg_single`).
  2. [phase 0, 1.0] `IsSetMultilinearOn S` is closed under `0`, `+`, `Finset.sum`,
     and disjoint-block multiplication (`isSetMultilinearOn_mul`, via
     `MvPolynomial.support_mul` -> `Finset.mem_add`).
  3. [phase 0, 1.0] Lifting entrywise to `Matrix (Fin w) (Fin w)`, `1` has block set
     `∅`, `layerMat k` has block set `{k}`, and multiplying matrices with disjoint
     block sets takes the union of block sets (`matrixIsSetMultilinearOn_mul`).
  4. [phase 0, 1.0] Induction on `L.Nodup` gives `matrixIsSetMultilinearOn_list_prod`;
     `List.ofFn_eq_map` + `List.nodup_finRange` yields `imm_set_multilinear` and
     exact hub statement `hub_1f69dc20ec85`.
- **TICKS:** Pure algebraic support-preservation; no `sorry`, no `native_decide`,
  standard axioms only.
- **BREAK:**
  1. `break_duplicate_layer_degree_two`: repeating layer `0` (`L = [0, 0]`, violating
     `L.Nodup`) places `Finsupp.single (0, 0, 0) 2` in the support of
     `(layerMat ℚ 1 3 0 * layerMat ℚ 1 3 0) 0 0`, with `blockDeg = 2 ≠ 1`.
  2. `break_zero_degree_empty`: at `d = 0`, `IMM 0 = 1` has support `{0}`.
- Created with AI assistance (pnp/2026-12-26-2141).
-/

namespace KBL.ImmSetMultilinear

open scoped BigOperators

/-- Total degree of a monomial `m` in the `k`-th `w × w` variable block. -/
def blockDeg {d w : ℕ} (m : Fin d × Fin w × Fin w →₀ ℕ) (k : Fin d) : ℕ :=
  ∑ i : Fin w, ∑ j : Fin w, m (k, i, j)

/-- A multivariate polynomial is set-multilinear on block subset `S` if every
monomial in its support has degree `1` in each block `k ∈ S` and `0` outside `S`. -/
def IsSetMultilinearOn {R : Type*} [CommSemiring R] {d w : ℕ}
    (S : Finset (Fin d)) (p : MvPolynomial (Fin d × Fin w × Fin w) R) : Prop :=
  ∀ m ∈ p.support, ∀ k : Fin d, blockDeg m k = if k ∈ S then 1 else 0

/-- Entrywise set-multilinearity of a `w × w` matrix of polynomials on block set `S`. -/
def MatrixIsSetMultilinearOn {R : Type*} [CommSemiring R] {d w : ℕ}
    (S : Finset (Fin d)) (M : Matrix (Fin w) (Fin w) (MvPolynomial (Fin d × Fin w × Fin w) R)) :
    Prop :=
  ∀ i j : Fin w, IsSetMultilinearOn S (M i j)

/-- The `k`-th layer matrix of indeterminates `X (k, i, j)`. -/
noncomputable def layerMat (R : Type*) [CommSemiring R] (d w : ℕ) (k : Fin d) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin d × Fin w × Fin w) R) :=
  Matrix.of (fun i j : Fin w => (MvPolynomial.X (k, i, j) : MvPolynomial (Fin d × Fin w × Fin w) R))

/-- General width-`w`, depth-`d` Iterated Matrix Multiplication matrix product. -/
noncomputable def immMatrix (R : Type*) [CommSemiring R] (d w : ℕ) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin d × Fin w × Fin w) R) :=
  (List.ofFn (fun k : Fin d => layerMat R d w k)).prod

lemma blockDeg_zero {d w : ℕ} (k : Fin d) :
    blockDeg (0 : Fin d × Fin w × Fin w →₀ ℕ) k = 0 := by
  simp [blockDeg]

lemma blockDeg_add {d w : ℕ} (m₁ m₂ : Fin d × Fin w × Fin w →₀ ℕ) (k : Fin d) :
    blockDeg (m₁ + m₂) k = blockDeg m₁ k + blockDeg m₂ k := by
  simp [blockDeg, Finset.sum_add_distrib]

lemma blockDeg_single {d w : ℕ} (k₀ : Fin d) (i₀ j₀ : Fin w) (c : ℕ) (k : Fin d) :
    blockDeg (Finsupp.single (k₀, i₀, j₀) c) k = if k = k₀ then c else 0 := by
  classical
  unfold blockDeg
  by_cases hk : k = k₀
  · subst hk
    simp only [↓reduceIte]
    have hinner : ∀ i : Fin w,
        (∑ j : Fin w, (Finsupp.single (k, i₀, j₀) c) (k, i, j)) = if i = i₀ then c else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have hne : (k, i₀, j₀) ≠ (k, i, j) := by
          intro h
          exact hi ((Prod.mk.inj h).2 |> Prod.mk.inj |>.1).symm
        simp [hne]
    simp_rw [hinner]
    simp
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    have hne : (k₀, i₀, j₀) ≠ (k, i, j) := by
      intro h
      exact hk (Prod.mk.inj h).1.symm
    simp [hne]

lemma isSetMultilinearOn_zero {R : Type*} [CommSemiring R] {d w : ℕ}
    (S : Finset (Fin d)) :
    IsSetMultilinearOn (R := R) (w := w) S 0 := by
  intro m hm
  simp at hm

lemma isSetMultilinearOn_one {R : Type*} [CommSemiring R] {d w : ℕ} :
    IsSetMultilinearOn (R := R) (w := w) (∅ : Finset (Fin d)) 1 := by
  intro m hm k
  have hm0 : m = 0 := by
    have h1 : (1 : MvPolynomial (Fin d × Fin w × Fin w) R) = MvPolynomial.monomial 0 1 := rfl
    rw [h1] at hm
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm0
  simp [blockDeg_zero]

lemma isSetMultilinearOn_add {R : Type*} [CommSemiring R] {d w : ℕ}
    {S : Finset (Fin d)} {p q : MvPolynomial (Fin d × Fin w × Fin w) R}
    (hp : IsSetMultilinearOn S p) (hq : IsSetMultilinearOn S q) :
    IsSetMultilinearOn S (p + q) := by
  intro m hm k
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmp | hmq
  · exact hp m hmp k
  · exact hq m hmq k

lemma isSetMultilinearOn_sum {R : Type*} [CommSemiring R] {d w : ℕ} {ι : Type*}
    (t : Finset ι) (S : Finset (Fin d))
    (f : ι → MvPolynomial (Fin d × Fin w × Fin w) R)
    (hf : ∀ x ∈ t, IsSetMultilinearOn S (f x)) :
    IsSetMultilinearOn S (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using isSetMultilinearOn_zero (R := R) (w := w) S
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSetMultilinearOn_add
      (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma isSetMultilinearOn_X {R : Type*} [CommSemiring R] {d w : ℕ}
    (k₀ : Fin d) (i₀ j₀ : Fin w) :
    IsSetMultilinearOn (R := R) (w := w) ({k₀} : Finset (Fin d))
      (MvPolynomial.X (k₀, i₀, j₀)) := by
  intro m hm k
  have hX : (MvPolynomial.X (k₀, i₀, j₀) : MvPolynomial (Fin d × Fin w × Fin w) R) =
      MvPolynomial.monomial (Finsupp.single (k₀, i₀, j₀) 1) 1 := rfl
  rw [hX] at hm
  have hm1 : m = Finsupp.single (k₀, i₀, j₀) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm1
  simp [blockDeg_single]

lemma isSetMultilinearOn_mul {R : Type*} [CommSemiring R] {d w : ℕ}
    {S T : Finset (Fin d)} (hdisj : Disjoint S T)
    {p q : MvPolynomial (Fin d × Fin w × Fin w) R}
    (hp : IsSetMultilinearOn S p) (hq : IsSetMultilinearOn T q) :
    IsSetMultilinearOn (S ∪ T) (p * q) := by
  classical
  intro m hm k
  have hmem := MvPolynomial.support_mul p q hm
  rcases Finset.mem_add.mp hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [blockDeg_add, hp m₁ hm₁ k, hq m₂ hm₂ k]
  by_cases hkS : k ∈ S
  · have hkT : k ∉ T := Finset.disjoint_left.mp hdisj hkS
    simp [hkS, hkT]
  · by_cases hkT : k ∈ T
    · simp [hkS, hkT]
    · simp [hkS, hkT]

lemma matrixIsSetMultilinearOn_one {R : Type*} [CommSemiring R] {d w : ℕ} :
    MatrixIsSetMultilinearOn (R := R) (d := d) (w := w) ∅ 1 := by
  classical
  intro i j
  by_cases h : i = j
  · subst h
    simpa [Matrix.one_apply] using isSetMultilinearOn_one (R := R) (d := d) (w := w)
  · simpa [Matrix.one_apply, h] using isSetMultilinearOn_zero (R := R) (d := d) (w := w) ∅

lemma matrixIsSetMultilinearOn_layer {R : Type*} [CommSemiring R] {d w : ℕ} (k : Fin d) :
    MatrixIsSetMultilinearOn ({k} : Finset (Fin d)) (layerMat R d w k) := by
  intro i j
  exact isSetMultilinearOn_X k i j

lemma matrixIsSetMultilinearOn_mul {R : Type*} [CommSemiring R] {d w : ℕ}
    {S T : Finset (Fin d)} (hdisj : Disjoint S T)
    {M N : Matrix (Fin w) (Fin w) (MvPolynomial (Fin d × Fin w × Fin w) R)}
    (hM : MatrixIsSetMultilinearOn S M) (hN : MatrixIsSetMultilinearOn T N) :
    MatrixIsSetMultilinearOn (S ∪ T) (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  refine isSetMultilinearOn_sum Finset.univ (S ∪ T) (fun l => M i l * N l j) (fun l _ => ?_)
  exact isSetMultilinearOn_mul hdisj (hM i l) (hN l j)

theorem matrixIsSetMultilinearOn_list_prod {R : Type*} [CommSemiring R] {d w : ℕ} :
    ∀ (L : List (Fin d)), L.Nodup →
      MatrixIsSetMultilinearOn L.toFinset (L.map (layerMat R d w)).prod := by
  classical
  intro L hnodup
  induction L with
  | nil =>
    simpa using matrixIsSetMultilinearOn_one (R := R) (d := d) (w := w)
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnodup with ⟨ha_not_mem, htl_nodup⟩
    have hdisj : Disjoint ({a} : Finset (Fin d)) tl.toFinset := by
      rw [Finset.disjoint_singleton_left, List.mem_toFinset]
      exact ha_not_mem
    have hmul := matrixIsSetMultilinearOn_mul hdisj
      (matrixIsSetMultilinearOn_layer (R := R) (d := d) (w := w) a)
      (ih htl_nodup)
    rw [List.toFinset_cons, Finset.insert_eq, List.map_cons, List.prod_cons]
    exact hmul

/-- Main general theorem: every entry `(a, b)` of `IMM_{w, d}` over any commutative
semiring `R` is set-multilinear across all `d` blocks of `w × w` variables. -/
theorem imm_set_multilinear (R : Type*) [CommSemiring R] (d w : ℕ) (a b : Fin w) :
    ∀ m ∈ (immMatrix R d w a b).support, ∀ k : Fin d, blockDeg m k = 1 := by
  classical
  have hprod :
      MatrixIsSetMultilinearOn (List.finRange d).toFinset
        ((List.finRange d).map (layerMat R d w)).prod :=
    matrixIsSetMultilinearOn_list_prod (List.finRange d) (List.nodup_finRange d)
  have hofFn : immMatrix R d w = ((List.finRange d).map (layerMat R d w)).prod := by
    simp [immMatrix, List.ofFn_eq_map]
  intro m hm k
  rw [hofFn] at hm
  have hdeg := hprod a b m hm k
  have hk : k ∈ (List.finRange d).toFinset := by
    simp
  simpa [hk] using hdeg

/-- Corollary: every monomial in any entry of `IMM_{w, d}` has total block-degree sum `d`. -/
theorem imm_total_blockDeg (R : Type*) [CommSemiring R] (d w : ℕ) (a b : Fin w)
    (m : Fin d × Fin w × Fin w →₀ ℕ) (hm : m ∈ (immMatrix R d w a b).support) :
    (∑ k : Fin d, blockDeg m k) = d := by
  have h : ∀ k : Fin d, blockDeg m k = 1 := imm_set_multilinear R d w a b m hm
  simp [h]

/-- Exact statement of OpenGoat `pnp` hub row `1f69dc20ec85` (60p, `lead-not-equal`). -/
theorem hub_1f69dc20ec85 :
    let IMM : (d : ℕ) → MvPolynomial (Fin d × Fin 3 × Fin 3) ℚ := fun d =>
      (List.ofFn (fun k : Fin d =>
        Matrix.of (fun i j : Fin 3 =>
          (MvPolynomial.X (k, i, j) : MvPolynomial (Fin d × Fin 3 × Fin 3) ℚ)))).prod 0 0
    ∀ (d : ℕ) (m : Fin d × Fin 3 × Fin 3 →₀ ℕ),
      m ∈ (IMM d).support → ∀ k : Fin d, (∑ i : Fin 3, ∑ j : Fin 3, m (k, i, j)) = 1 := by
  intro IMM d m hm k
  exact imm_set_multilinear ℚ d 3 0 0 m hm k

/-! ### Break tests -/

/-- Break test 1: repeating layer `0` (`L = [0, 0]`, violating `L.Nodup`) produces a
monomial in `(layerMat 0 * layerMat 0) 0 0` with `blockDeg = 2 ≠ 1`. -/
theorem break_duplicate_layer_degree_two :
    let k0 : Fin 1 := 0
    let z : Fin 3 := 0
    let M := layerMat ℚ 1 3 k0
    let m : Fin 1 × Fin 3 × Fin 3 →₀ ℕ := Finsupp.single (k0, z, z) 2
    m ∈ ((M * M) z z).support ∧ blockDeg m k0 = 2 := by
  classical
  intro k0 z M m
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, Matrix.mul_apply]
    have hcoeff : ((∑ l : Fin 3, M z l * M l z).coeff m) = 1 := by
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single z]
      · have hmul : M z z * M z z =
            MvPolynomial.monomial (Finsupp.single (k0, z, z) 2) (1 : ℚ) := by
          simp only [M, layerMat, Matrix.of_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            mul_one]
          congr 1
          rw [← Finsupp.single_add]
        rw [hmul, MvPolynomial.coeff_monomial]
        simp [m]
      · intro l _ hl
        have hmul : M z l * M l z =
            MvPolynomial.monomial
              (Finsupp.single (k0, z, l) 1 + Finsupp.single (k0, l, z) 1) (1 : ℚ) := by
          simp only [M, layerMat, Matrix.of_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            mul_one]
        rw [hmul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (k0, z, l) 1 + Finsupp.single (k0, l, z) 1 ≠ m := by
          intro heq
          have hval := DFunLike.congr_fun heq (k0, z, l)
          have hzl : (k0, z, l) ≠ (k0, z, z) := by
            intro h
            exact hl ((Prod.mk.inj h).2 |> Prod.mk.inj |>.2)
          simp [m, hzl.symm] at hval
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hcoeff]
    exact one_ne_zero
  · simpa [m] using blockDeg_single (d := 1) (w := 3) k0 z z 2 k0

/-- Break test 2: at `d = 0`, `IMM_{3,0} = 1`, whose support is `{0}`. -/
theorem break_zero_degree_empty :
    (immMatrix ℚ 0 3 0 0).support = {0} := by
  simp [immMatrix, MvPolynomial.support_one]

end KBL.ImmSetMultilinear

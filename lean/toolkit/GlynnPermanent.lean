import Mathlib

/-!
# Brick 2mc: Glynn's Formula for the Permanent (General `n + 1` over any `CommRing R`)

DMP / PDL IM frame (verbose IM):
- COUNT: for each function `f : Fin (n + 1) → Fin (n + 1)`, the fibre cardinalities
  `c_k(f) = |{j : Fin (n + 1) | f j = k}|` satisfy `∑ k, c_k(f) = n + 1`.
- WHY-LINKS:
  1. [phase 0, 1.0] Express each column factor as `∑ k : Fin (n + 1), eps d k * A k j` where
     `eps d 0 = 1` and `eps d (i.succ) = sgn (d i)`.
  2. [phase 0, 1.0] Expand `∏ j, ∑ k, eps d k * A k j` via `Fintype.prod_sum` into
     `∑ f : Fin (n + 1) → Fin (n + 1), (∏ j, eps d (f j)) * ∏ j, A (f j) j`.
  3. [phase 0, 1.0] Swap `∑ d` and `∑ f` (`Finset.sum_comm`). For fixed `f`, the sign
     coefficient factors over `i : Fin n` as `∏ i : Fin n, (1 + (-1)^(1 + c_{i.succ}(f)))`.
  4. [phase 0, 1.0] Destructive interference: if any `c_{i.succ}(f)` is even, the `i`-th factor
     is `1 + (-1) = 0`, killing the term. If every `c_{i.succ}(f)` is odd, then every
     `c_{i.succ}(f) ≥ 1` and parity of `∑ k, c_k(f) = n + 1` forces `c_0(f)` odd hence `≥ 1`;
     thus `f` is surjective, hence bijective (`Finite.injective_iff_surjective`).
  5. [phase 0, 1.0] Constructive interference: for bijective `f`, every `c_{i.succ}(f) = 1`,
     so the sign sum is `∏ i : Fin n, (1 + 1) = 2^n`. Reindexing bijections via
     `Equiv.Perm (Fin (n + 1))` recovers `2^n * A.permanent`.
- TICKS: `glynn_sign_sum_eq_prod`, `bijective_of_all_succ_fibre_odd`, `glynn_sign_sum_of_not_bijective`,
  `glynn_sign_sum_of_bijective`, `glynn_formula`, `glynn_formula_fin4_mvPoly`.
- BREAK: `break_nonbijective_killed` (constant map `f = 0` has sign sum `0` for `n ≥ 1`),
  `break_glynn_coeff_tight` (`7 * perm I_4 ≠ 8 * perm I_4` over `ℚ`).
- Source: David G. Glynn (2010), "The permanent of a square matrix", European J. Combin. 31(7),
  1887–1891 (formula `2^(n-1) perm(A) = ∑_δ (∏ δ_i) ∏_j ∑_i δ_i A_{i,j}` with `δ_0 = 1`).
  Target hub `pnp` row: `7140bff9d0a3` (`n = 4`, `8 * perm_4` over `MvPolynomial (Fin 4 × Fin 4) ℚ`).
-/

namespace KBL.GlynnPermanent

open scoped BigOperators

/-- Sign bit in a ring: `false ↦ 1`, `true ↦ -1`. -/
def sgn {R : Type*} [Ring R] (b : Bool) : R :=
  if b then -1 else 1

/-- Extended sign vector on `Fin (n + 1)`: `0 ↦ 1`, `i.succ ↦ sgn (d i)`. -/
def extSgn {R : Type*} [Ring R] {n : ℕ} (d : Fin n → Bool) (k : Fin (n + 1)) : R :=
  Fin.cases 1 (fun i => sgn (d i)) k

lemma extSgn_zero {R : Type*} [Ring R] {n : ℕ} (d : Fin n → Bool) :
    extSgn (R := R) d 0 = 1 := rfl

lemma extSgn_succ {R : Type*} [Ring R] {n : ℕ} (d : Fin n → Bool) (i : Fin n) :
    extSgn (R := R) d i.succ = sgn (d i) := rfl

/-- Fibre cardinality of `k` under `f : Fin (n + 1) → Fin (n + 1)`. -/
def fibreCard {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) (k : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun j => f j = k)).card

/-- The sum of all fibre cardinalities equals `n + 1`. -/
lemma sum_fibreCard {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    ∑ k : Fin (n + 1), fibreCard f k = n + 1 := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (t := (Finset.univ : Finset (Fin (n + 1))))
    (f := f) (fun _ _ => Finset.mem_univ _)
  simpa [fibreCard] using h.symm

/-- If every nonzero row index `i.succ` has odd fibre cardinality under `f`,
then `f` is bijective. -/
lemma bijective_of_all_succ_fibre_odd {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (hodd : ∀ i : Fin n, Odd (fibreCard f i.succ)) : Function.Bijective f := by
  have hsurj : Function.Surjective f := by
    intro k
    have hpos : 0 < fibreCard f k := by
      refine Fin.cases ?_ (fun i => ?_) k
      · have hsum : fibreCard f 0 + ∑ i : Fin n, fibreCard f i.succ = n + 1 := by
          have := sum_fibreCard f
          rwa [Fin.sum_univ_succ] at this
        have hsum_mod : (∑ i : Fin n, fibreCard f i.succ) % 2 = n % 2 := by
          have h1 : ∀ i : Fin n, fibreCard f i.succ % 2 = 1 := fun i => Nat.odd_iff.mp (hodd i)
          rw [Finset.sum_nat_mod]
          simp [h1]
        have h0_mod : fibreCard f 0 % 2 = 1 := by
          have := congrArg (· % 2) hsum
          rw [Nat.add_mod, hsum_mod] at this
          omega
        omega
      · obtain ⟨m, hm⟩ := hodd i
        omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  exact ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩

/-- For a fixed `f`, the product of `extSgn d (f j)` over `j` equals the product of
`(sgn (d i)) ^ fibreCard f i.succ` over `i : Fin n`. -/
lemma prod_extSgn_eq_prod_pow {R : Type*} [CommRing R] {n : ℕ}
    (d : Fin n → Bool) (f : Fin (n + 1) → Fin (n + 1)) :
    (∏ j : Fin (n + 1), extSgn (R := R) d (f j)) =
      ∏ i : Fin n, (sgn (R := R) (d i)) ^ fibreCard f i.succ := by
  have h1 : (∏ j : Fin (n + 1), extSgn (R := R) d (f j)) =
      ∏ k : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j => f j = k), extSgn (R := R) d (f j) := by
    simpa using (Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (n + 1))))
      (t := (Finset.univ : Finset (Fin (n + 1))))
      (g := f) (fun _ _ => Finset.mem_univ _)
      (f := fun j => extSgn (R := R) d (f j))).symm
  rw [h1]
  have h2 : ∀ k : Fin (n + 1),
      (∏ j ∈ Finset.univ.filter (fun j => f j = k), extSgn (R := R) d (f j)) =
        (extSgn (R := R) d k) ^ fibreCard f k := by
    intro k
    calc ∏ j ∈ Finset.univ.filter (fun j => f j = k), extSgn (R := R) d (f j)
        = ∏ _j ∈ Finset.univ.filter (fun j => f j = k), extSgn (R := R) d k := by
          refine Finset.prod_congr rfl ?_
          intro j hj
          rw [(Finset.mem_filter.mp hj).2]
      _ = (extSgn (R := R) d k) ^ fibreCard f k := by
          simp [fibreCard]
  simp_rw [h2, Fin.prod_univ_succ, extSgn_zero, one_pow, one_mul, extSgn_succ]

/-- The Glynn sign sum for a function `f` factors as a product over `i : Fin n`. -/
lemma glynn_sign_sum_eq_prod {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1)) :
    (∑ d : Fin n → Bool,
      (∏ i : Fin n, sgn (R := R) (d i)) * ∏ j : Fin (n + 1), extSgn (R := R) d (f j)) =
      ∏ i : Fin n, ((1 : R) + (-1 : R) ^ (1 + fibreCard f i.succ)) := by
  have hrewrite : ∀ d : Fin n → Bool,
      (∏ i : Fin n, sgn (R := R) (d i)) * ∏ j : Fin (n + 1), extSgn (R := R) d (f j) =
        ∏ i : Fin n, (sgn (R := R) (d i)) ^ (1 + fibreCard f i.succ) := by
    intro d
    rw [prod_extSgn_eq_prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [pow_add, pow_one]
  simp_rw [hrewrite]
  have hps := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (sgn (R := R) b) ^ (1 + fibreCard f i.succ))).symm
  rw [hps]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [Fintype.sum_bool]
  simp [sgn, add_comm]

/-- If `f` is not bijective, its Glynn sign sum vanishes. -/
lemma glynn_sign_sum_of_not_bijective {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1)) (hnb : ¬ Function.Bijective f) :
    (∑ d : Fin n → Bool,
      (∏ i : Fin n, sgn (R := R) (d i)) * ∏ j : Fin (n + 1), extSgn (R := R) d (f j)) = 0 := by
  rw [glynn_sign_sum_eq_prod]
  have hex : ∃ i : Fin n, ¬ Odd (fibreCard f i.succ) := by
    by_contra hall
    push Not at hall
    exact hnb (bijective_of_all_succ_fibre_odd f hall)
  obtain ⟨i, hi⟩ := hex
  have heven : Even (fibreCard f i.succ) := Nat.not_odd_iff_even.mp hi
  have hodd1 : Odd (1 + fibreCard f i.succ) := by
    obtain ⟨m, hm⟩ := heven
    exact ⟨m, by omega⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Odd.neg_one_pow hodd1]
  ring

/-- If `f` is bijective, its Glynn sign sum equals `2 ^ n`. -/
lemma glynn_sign_sum_of_bijective {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1)) (hb : Function.Bijective f) :
    (∑ d : Fin n → Bool,
      (∏ i : Fin n, sgn (R := R) (d i)) * ∏ j : Fin (n + 1), extSgn (R := R) d (f j)) =
      (2 : R) ^ n := by
  rw [glynn_sign_sum_eq_prod]
  have hcard : ∀ i : Fin n, fibreCard f i.succ = 1 := by
    intro i
    obtain ⟨j, hj⟩ := hb.2 i.succ
    have hfilt : Finset.univ.filter (fun x => f x = i.succ) = {j} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hx => hb.1 (hx.trans hj.symm), fun hx => hx ▸ hj⟩
    simp [fibreCard, hfilt]
  have hterm : ∀ i : Fin n, ((1 : R) + (-1 : R) ^ (1 + fibreCard f i.succ)) = 2 := by
    intro i
    rw [hcard i]
    norm_num
  simp [hterm]

/-- **Glynn's formula (2010)** for arbitrary `(n + 1) × (n + 1)` matrices over any `CommRing R`. -/
theorem glynn_formula {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (2 : R) ^ n * A.permanent =
      ∑ d : Fin n → Bool,
        (∏ i : Fin n, sgn (R := R) (d i)) *
        ∏ j : Fin (n + 1),
          (A 0 j + ∑ i : Fin n, sgn (R := R) (d i) * A i.succ j) := by
  have hcol : ∀ d : Fin n → Bool, ∀ j : Fin (n + 1),
      A 0 j + ∑ i : Fin n, sgn (R := R) (d i) * A i.succ j =
        ∑ k : Fin (n + 1), extSgn (R := R) d k * A k j := by
    intro d j
    rw [Fin.sum_univ_succ]
    simp [extSgn_zero, extSgn_succ]
  simp_rw [hcol]
  have hexp :
      (∑ d : Fin n → Bool,
        (∏ i : Fin n, sgn (R := R) (d i)) *
        ∏ j : Fin (n + 1), ∑ k : Fin (n + 1), extSgn (R := R) d k * A k j) =
      ∑ f : Fin (n + 1) → Fin (n + 1),
        (∑ d : Fin n → Bool,
          (∏ i : Fin n, sgn (R := R) (d i)) * ∏ j : Fin (n + 1), extSgn (R := R) d (f j)) *
        ∏ j : Fin (n + 1), A (f j) j := by
    calc (∑ d : Fin n → Bool,
          (∏ i : Fin n, sgn (R := R) (d i)) *
          ∏ j : Fin (n + 1), ∑ k : Fin (n + 1), extSgn (R := R) d k * A k j)
        = ∑ d : Fin n → Bool,
          ∑ f : Fin (n + 1) → Fin (n + 1),
            ((∏ i : Fin n, sgn (R := R) (d i)) * ∏ j : Fin (n + 1), extSgn (R := R) d (f j)) *
            ∏ j : Fin (n + 1), A (f j) j := by
          refine Finset.sum_congr rfl ?_
          intro d _
          rw [Fintype.prod_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro f _
          rw [Finset.prod_mul_distrib, mul_assoc]
      _ = ∑ f : Fin (n + 1) → Fin (n + 1),
          ∑ d : Fin n → Bool,
            ((∏ i : Fin n, sgn (R := R) (d i)) * ∏ j : Fin (n + 1), extSgn (R := R) d (f j)) *
            ∏ j : Fin (n + 1), A (f j) j := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl ?_
          intro f _
          rw [← Finset.sum_mul]
  rw [hexp]
  classical
  let bijSet : Finset (Fin (n + 1) → Fin (n + 1)) :=
    Finset.univ.filter (fun f => Function.Bijective f)
  have hfilter :
      (∑ f : Fin (n + 1) → Fin (n + 1),
        (∑ d : Fin n → Bool,
          (∏ i : Fin n, sgn (R := R) (d i)) * ∏ j : Fin (n + 1), extSgn (R := R) d (f j)) *
        ∏ j : Fin (n + 1), A (f j) j) =
      ∑ f ∈ bijSet, (2 : R) ^ n * ∏ j : Fin (n + 1), A (f j) j := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun f => Function.Bijective f) Finset.univ)]
    · refine Finset.sum_congr rfl ?_
      intro f hf
      rw [glynn_sign_sum_of_bijective f (Finset.mem_filter.mp hf).2]
    · intro f _ hnot
      have hnb : ¬ Function.Bijective f := by
        intro hb
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      rw [glynn_sign_sum_of_not_bijective f hnb, zero_mul]
  rw [hfilter, ← Finset.mul_sum]
  congr 1
  rw [Matrix.permanent]
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin (n + 1))) _ => (σ : Fin (n + 1) → Fin (n + 1)))
    ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ₁ _ σ₂ _ h
    exact Equiv.coe_fn_injective h
  · intro f hf
    have hb := (Finset.mem_filter.mp hf).2
    exact ⟨Equiv.ofBijective f hb, Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl

/-- Exact specialization to `n = 3` (4×4 matrices) matching hub `pnp` row `7140bff9d0a3`. -/
theorem glynn_formula_fin4_mvPoly :
    open MvPolynomial in
    (8 : MvPolynomial (Fin 4 × Fin 4) ℚ) *
      Matrix.permanent (Matrix.of (fun i j : Fin 4 => (X (i, j) : MvPolynomial (Fin 4 × Fin 4) ℚ))) =
    ∑ d : Fin 3 → Bool,
      (if d 0 then -1 else 1) * (if d 1 then -1 else 1) * (if d 2 then -1 else 1) *
      ∏ j : Fin 4,
        (X (0, j) + (if d 0 then -1 else 1) * X (1, j) +
         (if d 1 then -1 else 1) * X (2, j) + (if d 2 then -1 else 1) * X (3, j)) := by
  have h := glynn_formula 3
    (Matrix.of (fun i j : Fin 4 => (MvPolynomial.X (i, j) : MvPolynomial (Fin 4 × Fin 4) ℚ)))
  have h2 : ((2 : MvPolynomial (Fin 4 × Fin 4) ℚ) ^ 3) = 8 := by
    norm_cast
  rw [h2] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro d _
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, sgn, Matrix.of_apply]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [hs0, hs1, hs2, ← add_assoc]

/-- BREAK test 1: the constant-zero function on `Fin (n + 1)` has Glynn sign sum `0` for `n ≥ 1`. -/
theorem break_nonbijective_killed (n : ℕ) (hn : 1 ≤ n) :
    (∑ d : Fin n → Bool,
      (∏ i : Fin n, sgn (R := ℚ) (d i)) *
      ∏ _j : Fin (n + 1), extSgn (R := ℚ) d 0) = 0 := by
  have hnb : ¬ Function.Bijective (fun _ : Fin (n + 1) => (0 : Fin (n + 1))) := by
    intro hb
    have h01 : (0 : Fin (n + 1)) = ⟨1, by omega⟩ := hb.1 rfl
    have hval := congrArg Fin.val h01
    simp at hval
  simpa using glynn_sign_sum_of_not_bijective (R := ℚ) (fun _ => (0 : Fin (n + 1))) hnb

/-- BREAK test 2: the factor `2 ^ 3 = 8` in `glynn_formula` at `n = 4` is tight (fails for `7`). -/
theorem break_glynn_coeff_tight :
    (7 : ℚ) * (1 : Matrix (Fin 4) (Fin 4) ℚ).permanent ≠
      (8 : ℚ) * (1 : Matrix (Fin 4) (Fin 4) ℚ).permanent := by
  have hperm : (1 : Matrix (Fin 4) (Fin 4) ℚ).permanent = 1 := by
    rw [Matrix.permanent_one]
  rw [hperm]
  norm_num

end KBL.GlynnPermanent

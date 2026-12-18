import Mathlib

/-!
# ROABP Division Lemma over ZMod 3 (Row 47100d6a312c)

Every width-(w + 1) ROABP P over ZMod 3 in variable order 0..n-1 that vanishes on
(Fin n → ZMod 3) decomposes as ∑ i, h i * (X i ^ 3 - X i), where each h i is a
width-(w + 1) ROABP in the same variable order.

Route (DMP tick-by-tick layer telescoping):
1. Divide each layer matrix M i entrywise by the monic cubic g = X^3 - X in
   Polynomial (ZMod 3): M i = Q i * g + R i, with natDegree (R i a b) < 3.
2. Telescope the matrix product over Fin n:
   ∏ lift(M) - ∏ lift(R) = ∑ i, (X_i^3 - X_i) • ∏ (R before i, Q at i, M after i).
   Pulling (X_i^3 - X_i) out of the product yields h i with HasROABP n w (h i).
3. The remainder P_rem = (∏ lift(R)) 0 0 vanishes on (Fin n → ZMod 3) (since
   a^3 - a = 0 in ZMod 3) and has degreeOf k ≤ 2 for every k : Fin n (each
   layer j ≠ k contributes degree 0 in X_k, layer k contributes ≤ 2).
4. By induction on n via finSuccEquiv and 3-point Vandermonde over ZMod 3,
   any polynomial with ∀ k, degreeOf k ≤ 2 vanishing everywhere on ZMod 3^n is 0.
-/

namespace ROABPDivisionZMod3

private lemma monic_X_cube_sub_X :
    ((Polynomial.X : Polynomial (ZMod 3)) ^ 3 - Polynomial.X).Monic := by
  have hdeg : (Polynomial.X : Polynomial (ZMod 3)).natDegree <
      ((Polynomial.X : Polynomial (ZMod 3)) ^ 3).natDegree := by
    simp
  have hX3 : ((Polynomial.X : Polynomial (ZMod 3)) ^ 3).Monic := Polynomial.monic_X_pow 3
  exact hX3.sub_of_left (Polynomial.degree_lt_degree hdeg)

private lemma natDegree_X_cube_sub_X :
    ((Polynomial.X : Polynomial (ZMod 3)) ^ 3 - Polynomial.X).natDegree = 3 := by
  have hdeg : (Polynomial.X : Polynomial (ZMod 3)).natDegree <
      ((Polynomial.X : Polynomial (ZMod 3)) ^ 3).natDegree := by
    simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg]
  simp

private lemma zmod3_quad_zero {c0 c1 c2 : ZMod 3}
    (h0 : c0 = 0)
    (h1 : c0 + c1 * 1 + c2 * 1 ^ 2 = 0)
    (h2 : c0 + c1 * 2 + c2 * 2 ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
  have hc1 : c1 = 0 := by
    have hsub : (c0 + c1 * 2 + c2 * 2 ^ 2) - (c0 + c1 * 1 + c2 * 1 ^ 2) = 0 := by
      rw [h1, h2, sub_self]
    rw [h4] at hsub
    have hsimp : (c0 + c1 * 2 + c2 * 1) - (c0 + c1 * 1 + c2 * 1 ^ 2) = c1 := by ring
    rw [hsimp] at hsub
    exact hsub
  have hc2 : c2 = 0 := by
    rw [h0, hc1] at h1
    simpa using h1
  exact ⟨h0, hc1, hc2⟩

private lemma finSuccEquiv_eval_eq (n : ℕ) (p : MvPolynomial (Fin (n + 1)) (ZMod 3))
    (a : ZMod 3) (y : Fin n → ZMod 3) :
    Polynomial.eval a ((MvPolynomial.finSuccEquiv (ZMod 3) n p).map (MvPolynomial.eval y)) =
      MvPolynomial.eval (Fin.cons a y) p := by
  simpa using (MvPolynomial.eval_eq_eval_mv_eval' y a p).symm

private lemma degreeOf_finSuccEquiv_coeff_le (n : ℕ) (p : MvPolynomial (Fin (n + 1)) (ZMod 3))
    (d : ℕ) (j : Fin n) :
    ((MvPolynomial.finSuccEquiv (ZMod 3) n p).coeff d).degreeOf j ≤ p.degreeOf j.succ := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hmem : m ∈ ((MvPolynomial.finSuccEquiv (ZMod 3) n p).coeff d).support := hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.finSuccEquiv_coeff_coeff] at hmem
  have hsupp : Finsupp.cons d m ∈ p.support := MvPolynomial.mem_support_iff.mpr hmem
  have hle : (Finsupp.cons d m) j.succ ≤ p.degreeOf j.succ :=
    (MvPolynomial.degreeOf_le_iff.mp le_rfl) (Finsupp.cons d m) hsupp
  simpa using hle

private lemma natDegree_finSuccEquiv_le (n : ℕ) (p : MvPolynomial (Fin (n + 1)) (ZMod 3))
    (h0 : p.degreeOf 0 ≤ 2) :
    (MvPolynomial.finSuccEquiv (ZMod 3) n p).natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  change p.coeff (Finsupp.cons d m) = 0
  by_contra hne
  have hsupp : Finsupp.cons d m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (Finsupp.cons d m) (0 : Fin (n + 1)) ≤ 2 :=
    (MvPolynomial.degreeOf_le_iff.mp h0) (Finsupp.cons d m) hsupp
  simp at hle
  omega

private lemma eq_zero_of_eval_eq_zero_of_degreeOf_le_two :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) (ZMod 3)),
      (∀ i : Fin n, p.degreeOf i ≤ 2) →
      (∀ x : Fin n → ZMod 3, MvPolynomial.eval x p = 0) →
      p = 0
  | 0, p, _, hf => by
    have hconst : p = MvPolynomial.C (MvPolynomial.constantCoeff p) :=
      MvPolynomial.eq_C_of_isEmpty p
    have hc0 : MvPolynomial.constantCoeff p = 0 := by
      have h := hf Fin.elim0
      rw [hconst, MvPolynomial.eval_C] at h
      exact h
    rw [hconst, hc0, map_zero]
  | n + 1, p, hdeg, hf => by
    set g := MvPolynomial.finSuccEquiv (ZMod 3) n p
    have hdg : g.natDegree ≤ 2 := natDegree_finSuccEquiv_le n p (hdeg 0)
    have hg_eq : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X +
        Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 := by
      ext d
      match d with
      | 0 => simp [Polynomial.coeff_C]
      | 1 => simp [Polynomial.coeff_C]
      | 2 => simp [Polynomial.coeff_X, pow_two, Polynomial.coeff_mul_X]
      | d + 3 =>
        have hgt : g.natDegree < d + 3 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp [Polynomial.coeff_X, pow_two, Polynomial.coeff_mul_X]
    have hcoeff_vanish : ∀ y : Fin n → ZMod 3,
        MvPolynomial.eval y (g.coeff 0) = 0 ∧
        MvPolynomial.eval y (g.coeff 1) = 0 ∧
        MvPolynomial.eval y (g.coeff 2) = 0 := by
      intro y
      have heval : ∀ a : ZMod 3,
          MvPolynomial.eval y (g.coeff 0) + MvPolynomial.eval y (g.coeff 1) * a +
            MvPolynomial.eval y (g.coeff 2) * a ^ 2 = 0 := by
        intro a
        have h1 := hf (Fin.cons a y)
        rw [← finSuccEquiv_eval_eq n p a y] at h1
        change Polynomial.eval a (g.map (MvPolynomial.eval y)) = 0 at h1
        rw [hg_eq] at h1
        simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_X] using h1
      have h0 := heval 0
      simp at h0
      exact zmod3_quad_zero h0 (heval 1) (heval 2)
    have h0 : g.coeff 0 = 0 := eq_zero_of_eval_eq_zero_of_degreeOf_le_two n (g.coeff 0)
      (fun j => le_trans (degreeOf_finSuccEquiv_coeff_le n p 0 j) (hdeg j.succ))
      (fun y => (hcoeff_vanish y).1)
    have h1 : g.coeff 1 = 0 := eq_zero_of_eval_eq_zero_of_degreeOf_le_two n (g.coeff 1)
      (fun j => le_trans (degreeOf_finSuccEquiv_coeff_le n p 1 j) (hdeg j.succ))
      (fun y => (hcoeff_vanish y).2.1)
    have h2 : g.coeff 2 = 0 := eq_zero_of_eval_eq_zero_of_degreeOf_le_two n (g.coeff 2)
      (fun j => le_trans (degreeOf_finSuccEquiv_coeff_le n p 2 j) (hdeg j.succ))
      (fun y => (hcoeff_vanish y).2.2)
    have hg0 : g = 0 := by rw [hg_eq, h0, h1, h2]; simp
    exact (MvPolynomial.finSuccEquiv (ZMod 3) n).injective (by simpa [g] using hg0)

private lemma degreeOf_aeval_X_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (q : Polynomial (ZMod 3)) :
    (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)) q).degreeOf k = 0 := by
  induction q using Polynomial.induction_on' with
  | add p1 p2 hp1 hp2 =>
    rw [map_add]
    have hle := MvPolynomial.degreeOf_add_le k
      (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)) p1)
      (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)) p2)
    omega
  | monomial d c =>
    rw [Polynomial.aeval_monomial]
    have hC : (algebraMap (ZMod 3) (MvPolynomial (Fin n) (ZMod 3)) c).degreeOf k = 0 := by
      rw [MvPolynomial.algebraMap_eq]
      simp
    have hX : ((MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)) ^ d).degreeOf k = 0 := by
      have hle : ((MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)) ^ d).degreeOf k ≤
          d * (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)).degreeOf k :=
        MvPolynomial.degreeOf_pow_le k _ d
      have hXj : (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)).degreeOf k = 0 := by
        rw [MvPolynomial.degreeOf_X]
        simp [hjk.symm]
      rw [hXj, mul_zero] at hle
      omega
    have hle := MvPolynomial.degreeOf_mul_le k
      (algebraMap (ZMod 3) (MvPolynomial (Fin n) (ZMod 3)) c)
      ((MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)) ^ d)
    omega

private lemma degreeOf_finset_sum_le {n : ℕ} {ι : Type*} (k : Fin n) (d : ℕ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) (ZMod 3))
    (hf : ∀ i ∈ s, (f i).degreeOf k ≤ d) :
    (∑ i ∈ s, f i).degreeOf k ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := MvPolynomial.degreeOf_add_le k (f a) (∑ i ∈ s, f i)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact le_trans h1 (max_le hfa hfs)

private lemma degreeOf_aeval_X_le {n : ℕ} (k : Fin n) (q : Polynomial (ZMod 3)) :
    (Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) q).degreeOf k ≤
      q.natDegree := by
  have hsum : Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) q =
      ∑ d ∈ Finset.range (q.natDegree + 1),
        MvPolynomial.C (q.coeff d) * (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) ^ d := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp [MvPolynomial.algebraMap_eq]
  rw [hsum]
  apply degreeOf_finset_sum_le
  intro d hd
  have hd_le : d ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h1 := MvPolynomial.degreeOf_mul_le k
    (MvPolynomial.C (q.coeff d) : MvPolynomial (Fin n) (ZMod 3))
    ((MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) ^ d)
  have hC : (MvPolynomial.C (q.coeff d) : MvPolynomial (Fin n) (ZMod 3)).degreeOf k = 0 :=
    MvPolynomial.degreeOf_C (q.coeff d) k
  have hX : ((MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) ^ d).degreeOf k ≤ d := by
    have h2 := MvPolynomial.degreeOf_pow_le k (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) d
    have h3 : (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)).degreeOf k ≤ 1 := by
      rw [MvPolynomial.degreeOf_X]; simp
    calc ((MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) ^ d).degreeOf k
        ≤ d * (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)).degreeOf k := h2
      _ ≤ d * 1 := Nat.mul_le_mul_left d h3
      _ = d := mul_one d
  calc (MvPolynomial.C (q.coeff d) * (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) ^ d).degreeOf k
      ≤ (MvPolynomial.C (q.coeff d) : MvPolynomial (Fin n) (ZMod 3)).degreeOf k +
          ((MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) ^ d).degreeOf k := h1
    _ = ((MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 3)) ^ d).degreeOf k := by rw [hC, zero_add]
    _ ≤ d := hX
    _ ≤ q.natDegree := hd_le

private lemma matrix_mul_degreeOf_le {n w : ℕ} (k : Fin n)
    (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) (MvPolynomial (Fin n) (ZMod 3)))
    {d1 d2 : ℕ}
    (hA : ∀ a b, (A a b).degreeOf k ≤ d1)
    (hB : ∀ a b, (B a b).degreeOf k ≤ d2) :
    ∀ a b, ((A * B) a b).degreeOf k ≤ d1 + d2 := by
  intro a b
  rw [Matrix.mul_apply]
  apply degreeOf_finset_sum_le
  intro c _
  have h := MvPolynomial.degreeOf_mul_le k (A a c) (B c b)
  have ha := hA a c
  have hb := hB c b
  omega

private lemma matrix_list_prod_degreeOf_zero {n w : ℕ} (k : Fin n)
    (L : List (Matrix (Fin (w + 1)) (Fin (w + 1)) (MvPolynomial (Fin n) (ZMod 3))))
    (hL : ∀ A ∈ L, ∀ a b, (A a b).degreeOf k = 0) :
    ∀ a b, (L.prod a b).degreeOf k = 0 := by
  induction L with
  | nil =>
    intro a b
    simp only [List.prod_nil, Matrix.one_apply]
    split_ifs <;> simp
  | cons A L ih =>
    intro a b
    rw [List.prod_cons]
    have hA : ∀ x y, (A x y).degreeOf k ≤ 0 := fun x y => le_of_eq (hL A List.mem_cons_self x y)
    have hrest : ∀ x y, (L.prod x y).degreeOf k ≤ 0 :=
      fun x y => le_of_eq (ih (fun B hB => hL B (List.mem_cons_of_mem A hB)) x y)
    have h := matrix_mul_degreeOf_le k A L.prod hA hrest a b
    omega

private lemma list_ofFn_prod_sub {R : Type*} [Ring R] :
    ∀ {n : ℕ} (A B : Fin n → R),
      (List.ofFn A).prod - (List.ofFn B).prod =
        ∑ i : Fin n, (List.ofFn fun j : Fin n =>
          if j < i then B j else if j = i then A i - B i else A j).prod
  | 0, A, B => by simp
  | n + 1, A, B => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ]
    have h0 : (List.ofFn fun j : Fin (n + 1) =>
        if j < (0 : Fin (n + 1)) then B j else if j = 0 then A 0 - B 0 else A j).prod =
        (A 0 - B 0) * (List.ofFn (fun j : Fin n => A j.succ)).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      have hhead : (if (0 : Fin (n + 1)) < 0 then B 0 else if (0 : Fin (n + 1)) = 0 then A 0 - B 0 else A 0) =
          A 0 - B 0 := by simp
      have htail : (fun j : Fin n =>
          if j.succ < (0 : Fin (n + 1)) then B j.succ else if j.succ = 0 then A 0 - B 0 else A j.succ) =
          (fun j : Fin n => A j.succ) := by
        funext j
        have hne : j.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero j
        have hnotlt : ¬ (j.succ < (0 : Fin (n + 1))) := Fin.not_lt_zero j.succ
        simp [hne, hnotlt]
      rw [hhead, htail]
    have hrest : ∀ i : Fin n,
        (List.ofFn fun j : Fin (n + 1) =>
          if j < i.succ then B j else if j = i.succ then A i.succ - B i.succ else A j).prod =
        B 0 * (List.ofFn fun j : Fin n =>
          if j < i then B j.succ else if j = i then A i.succ - B i.succ else A j.succ).prod := by
      intro i
      rw [List.ofFn_succ, List.prod_cons]
      have hhead : (if (0 : Fin (n + 1)) < i.succ then B 0
          else if (0 : Fin (n + 1)) = i.succ then A i.succ - B i.succ else A 0) = B 0 := by
        simp
      have htail : (fun j : Fin n =>
          if j.succ < i.succ then B j.succ
          else if j.succ = i.succ then A i.succ - B i.succ else A j.succ) =
          (fun j : Fin n =>
          if j < i then B j.succ else if j = i then A i.succ - B i.succ else A j.succ) := by
        funext j
        simp [Fin.succ_lt_succ_iff, Fin.succ_inj]
      rw [hhead, htail]
    rw [h0]
    simp_rw [hrest, ← Finset.mul_sum]
    have ih := list_ofFn_prod_sub (fun j : Fin n => A j.succ) (fun j : Fin n => B j.succ)
    rw [← ih]
    rw [sub_mul, mul_sub]
    abel

private lemma list_ofFn_prod_smul_at {R M : Type*} [CommRing R] [Ring M] [Algebra R M] :
    ∀ {n : ℕ} (c : R) (i : Fin n) (F : Fin n → M),
      (List.ofFn fun j : Fin n => if j = i then c • F i else F j).prod =
        c • (List.ofFn F).prod
  | 0, _, i, _ => i.elim0
  | n + 1, c, i, F => by
    refine Fin.cases ?_ ?_ i
    · rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      have htail : (fun j : Fin n => if j.succ = 0 then c • F 0 else F j.succ) =
          (fun j : Fin n => F j.succ) := by
        funext j
        simp [Fin.succ_ne_zero]
      rw [htail]
      simp
    · intro i'
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      have h0 : ¬ ((0 : Fin (n + 1)) = i'.succ) := (Fin.succ_ne_zero i').symm
      simp only [h0, ↓reduceIte]
      have htail : (fun j : Fin n =>
            if j.succ = i'.succ then c • F i'.succ else F j.succ) =
          (fun j : Fin n => if j = i' then c • F i'.succ else F j.succ) := by
        funext j
        simp [Fin.succ_inj]
      rw [htail, list_ofFn_prod_smul_at c i' (fun j : Fin n => F j.succ), mul_smul_comm]

theorem roabp_division_zmod3 :
    let HasROABP : (n w : ℕ) → MvPolynomial (Fin n) (ZMod 3) → Prop :=
      fun n w p ↦ ∃ M : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)),
        p = (List.ofFn fun i ↦ (M i).map (fun q ↦ Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) q)).prod 0 0;
    ∀ (n w : ℕ) (P : MvPolynomial (Fin n) (ZMod 3)),
      HasROABP n w P →
      (∀ x : Fin n → ZMod 3, MvPolynomial.eval x P = 0) →
      ∃ h : Fin n → MvPolynomial (Fin n) (ZMod 3),
        (∀ i, HasROABP n w (h i)) ∧ P = ∑ i, h i * (MvPolynomial.X i ^ 3 - MvPolynomial.X i) := by
  dsimp only
  intro n w P ⟨M, hP⟩ hvanish
  set g : Polynomial (ZMod 3) := Polynomial.X ^ 3 - Polynomial.X
  have hg_monic : g.Monic := monic_X_cube_sub_X
  have hg_deg : g.natDegree = 3 := natDegree_X_cube_sub_X
  set Q : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)) :=
    fun i => (M i).map (fun q => q /ₘ g)
  set R : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)) :=
    fun i => (M i).map (fun q => q %ₘ g)
  set lift : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)) →
      Matrix (Fin (w + 1)) (Fin (w + 1)) (MvPolynomial (Fin n) (ZMod 3)) :=
    fun i A => A.map (fun q => Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) q)
  set A : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (MvPolynomial (Fin n) (ZMod 3)) :=
    fun i => lift i (M i)
  set B : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (MvPolynomial (Fin n) (ZMod 3)) :=
    fun i => lift i (R i)
  have hsub : ∀ i : Fin n,
      A i - B i = (MvPolynomial.X i ^ 3 - MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) •
        lift i (Q i) := by
    intro i
    ext a b
    simp only [A, B, lift, Q, R, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    have hdiv := Polynomial.modByMonic_add_div (M i a b) g
    have h1 : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) (M i a b) =
        Polynomial.aeval (MvPolynomial.X i) (M i a b %ₘ g) +
        Polynomial.aeval (MvPolynomial.X i) g *
          Polynomial.aeval (MvPolynomial.X i) (M i a b /ₘ g) := by
      rw [← map_mul, ← map_add, hdiv]
    have hg_eval : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) g =
        MvPolynomial.X i ^ 3 - MvPolynomial.X i := by
      simp [g]
    rw [h1, hg_eval, add_sub_cancel_left]
  set M_i : Fin n → Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)) :=
    fun i j => if j < i then R j else if j = i then Q i else M j
  set h : Fin n → MvPolynomial (Fin n) (ZMod 3) :=
    fun i => (List.ofFn fun j => lift j (M_i i j)).prod 0 0
  have h_roabp : ∀ i, ∃ N : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)),
      h i = (List.ofFn fun j ↦ (N j).map (fun q ↦ Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)) q)).prod 0 0 :=
    fun i => ⟨M_i i, rfl⟩
  have htelescope : P - (List.ofFn B).prod 0 0 =
      ∑ i : Fin n, h i * (MvPolynomial.X i ^ 3 - MvPolynomial.X i) := by
    have hmat := list_ofFn_prod_sub A B
    have hentry : (List.ofFn A).prod 0 0 - (List.ofFn B).prod 0 0 =
        ∑ i : Fin n, (List.ofFn fun j : Fin n =>
          if j < i then B j else if j = i then A i - B i else A j).prod 0 0 := by
      have h00 := congrArg (fun X => X 0 0) hmat
      simpa [Matrix.sub_apply, Matrix.sum_apply] using h00
    rw [hP]
    change (List.ofFn A).prod 0 0 - (List.ofFn B).prod 0 0 = _
    rw [hentry]
    apply Finset.sum_congr rfl
    intro i _
    have hfun : (fun j : Fin n => if j < i then B j else if j = i then A i - B i else A j) =
        (fun j : Fin n => if j = i then
          (MvPolynomial.X i ^ 3 - MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) •
            lift i (M_i i i)
          else lift j (M_i i j)) := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp [M_i, hsub]
      · by_cases hlt : j < i
        · simp [hji, hlt, M_i, B]
        · simp [hji, hlt, M_i, A]
    rw [hfun, list_ofFn_prod_smul_at (MvPolynomial.X i ^ 3 - MvPolynomial.X i) i (fun j => lift j (M_i i j))]
    simp [h, Matrix.smul_apply, smul_eq_mul, mul_comm]
  set Prem := (List.ofFn B).prod 0 0
  have hPrem_vanish : ∀ x : Fin n → ZMod 3, MvPolynomial.eval x Prem = 0 := by
    intro x
    have h1 := congrArg (MvPolynomial.eval x) htelescope
    rw [map_sub, hvanish x, map_sum] at h1
    have hsum0 : ∑ i : Fin n, MvPolynomial.eval x (h i * (MvPolynomial.X i ^ 3 - MvPolynomial.X i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [map_mul, map_sub, map_pow]
    rw [hsum0] at h1
    simpa [Prem] using h1
  have hPrem_deg : ∀ k : Fin n, Prem.degreeOf k ≤ 2 := by
    intro k
    have hsplit : List.ofFn B =
        (List.ofFn B).take k.val ++ [B k] ++ (List.ofFn B).drop (k.val + 1) := by
      have hk : k.val < (List.ofFn B).length := by simp
      have htake : (List.ofFn B).take (k.val + 1) = (List.ofFn B).take k.val ++ [B k] := by
        rw [List.take_succ_eq_append_getElem hk]
        simp
      rw [← htake, List.take_append_drop]
    have hB_deg_ne : ∀ j : Fin n, j ≠ k → ∀ a b, (B j a b).degreeOf k = 0 := by
      intro j hjk a b
      exact degreeOf_aeval_X_ne hjk (R j a b)
    have hB_deg_k : ∀ a b, (B k a b).degreeOf k ≤ 2 := by
      intro a b
      have h1 : (B k a b).degreeOf k ≤ (R k a b).natDegree := by
        simpa [B, lift] using degreeOf_aeval_X_le k (R k a b)
      have hlt : (R k a b).natDegree < 3 := by
        have hlt_deg : (M k a b %ₘ g).degree < g.degree :=
          Polynomial.degree_modByMonic_lt (M k a b) hg_monic
        by_cases h0 : M k a b %ₘ g = 0
        · simp [R, h0]
        · have := Polynomial.natDegree_lt_natDegree h0 hlt_deg
          simpa [R, hg_deg] using this
      omega
    have htake_deg : ∀ a b, (((List.ofFn B).take k.val).prod a b).degreeOf k = 0 := by
      apply matrix_list_prod_degreeOf_zero k
      intro X hX
      rw [List.mem_iff_getElem] at hX
      obtain ⟨idx, hidx, rfl⟩ := hX
      have hidx_lt : idx < k.val := by
        have hlen : ((List.ofFn B).take k.val).length = min k.val n := by simp
        omega
      have hidx_n : idx < n := lt_trans hidx_lt k.isLt
      have hget : ((List.ofFn B).take k.val)[idx]'hidx = B ⟨idx, hidx_n⟩ := by
        simp [List.getElem_take]
      rw [hget]
      exact hB_deg_ne ⟨idx, hidx_n⟩ (fun h => by
        have hv : idx = k.val := congrArg Fin.val h
        omega)
    have hdrop_deg : ∀ a b, (((List.ofFn B).drop (k.val + 1)).prod a b).degreeOf k = 0 := by
      apply matrix_list_prod_degreeOf_zero k
      intro X hX
      rw [List.mem_iff_getElem] at hX
      obtain ⟨idx, hidx, rfl⟩ := hX
      have hsum_lt : k.val + 1 + idx < n := by
        simp only [List.length_drop, List.length_ofFn] at hidx
        omega
      have hget : ((List.ofFn B).drop (k.val + 1))[idx]'hidx = B ⟨k.val + 1 + idx, hsum_lt⟩ := by
        simp [List.getElem_drop]
      rw [hget]
      exact hB_deg_ne ⟨k.val + 1 + idx, hsum_lt⟩ (fun h => by
        have hv : k.val + 1 + idx = k.val := congrArg Fin.val h
        omega)
    have hprod_eq : (List.ofFn B).prod =
        ((List.ofFn B).take k.val).prod * B k * ((List.ofFn B).drop (k.val + 1)).prod := by
      conv_lhs => rw [hsplit]
      rw [List.prod_append, List.prod_append, List.prod_singleton]
    have h12 := matrix_mul_degreeOf_le k ((List.ofFn B).take k.val).prod (B k)
      (fun a b => le_of_eq (htake_deg a b)) hB_deg_k
    have h123 := matrix_mul_degreeOf_le k (((List.ofFn B).take k.val).prod * B k)
      ((List.ofFn B).drop (k.val + 1)).prod h12 (fun a b => le_of_eq (hdrop_deg a b))
    have hres := h123 0 0
    rw [← hprod_eq] at hres
    simpa [Prem] using hres
  have hPrem0 : Prem = 0 := eq_zero_of_eval_eq_zero_of_degreeOf_le_two n Prem hPrem_deg hPrem_vanish
  refine ⟨h, h_roabp, ?_⟩
  rw [hPrem0, sub_zero] at htelescope
  exact htelescope

end ROABPDivisionZMod3

theorem t_47100d6a312c :
    let HasROABP : (n w : ℕ) → MvPolynomial (Fin n) (ZMod 3) → Prop :=
      fun n w p ↦ ∃ M : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)),
        p = (List.ofFn fun i ↦ (M i).map (fun q ↦ Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) q)).prod 0 0;
    ∀ (n w : ℕ) (P : MvPolynomial (Fin n) (ZMod 3)),
      HasROABP n w P →
      (∀ x : Fin n → ZMod 3, MvPolynomial.eval x P = 0) →
      ∃ h : Fin n → MvPolynomial (Fin n) (ZMod 3),
        (∀ i, HasROABP n w (h i)) ∧ P = ∑ i, h i * (MvPolynomial.X i ^ 3 - MvPolynomial.X i) :=
  ROABPDivisionZMod3.roabp_division_zmod3

#print axioms t_47100d6a312c

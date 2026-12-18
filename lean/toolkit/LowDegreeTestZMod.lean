import Mathlib

/-!
# LowDegreeTestZMod: D3 low-degree testing over ZMod p (Rubinfeld-Sudan / Friedl-Sudan / GLRSW)

Built in council session hunt/2026-12-18-2133 (Celestia), landing pnp certified-cut piece 2 of 2
`73cc683c30a7` (`og check` PASS, receipt `48ae3d64cfcd`). Created with AI assistance.

English first.
Given a prime `p`, degree `d` with `d + 2 ≤ p`, `d + 1` distinct nonzero nodes `a : Fin (d + 1) → ZMod p`,
and the Lagrange self-corrector `sc f x h = ∑ j, lam j * f (x + a j • h)`:
* (`sum_lam_mul_eval`, `sum_lam_mul_pow_ne_zero`) Lagrange interpolation at `0` on degree `≤ d`
  polynomials, and `∑ j, lam j * (a j) ^ (d + 1) ≠ 0` via `W(X) = ∏ j, (X - a j)`.
* (`mvPoly_eq_zero_of_eval_eq_zero`, `interpPoly`, `redExp`) Reduced multivariate polynomial
  interpolation (`deg_{X_i} < p`) and uniqueness on `Fin n` and `Fin m ⊕ Fin m`.
* (`univ_deg_le_of_sc`, `interpPoly_totalDegree_le`) Univariate degree `≤ d` via `C(r, d + 1) ≢ 0 (mod p)`
  and multivariate `totalDegree ≤ d` extraction via reduced-in-`t` expansion of `P(x + t • h)`.
* (`low_degree_test_zmod`) Plurality `g`, distance `p^m * #{x | f x ≠ g x} ≤ 2 * R`, pointwise
  2-line collision GLRSW bound `p^m * #{h | sc f x h ≠ g x} ≤ 2 * (d + 1) * R`, 2D grid union bound
  for everywhere self-correction `sc g x h = g x` under `(2*(d+1)^2 + 3*(d+1)) * R < (p^m)^2`, and
  extraction of `P : MvPolynomial (Fin m) (ZMod p)` with `P.totalDegree ≤ d`.

No sorry, no new axioms (standard Lean axioms only).
-/
namespace LowDegreeTestZMod

open Classical Finset

section Lagrange

variable {p d : ℕ} [Fact (Nat.Prime p)]

lemma lam_eq_eval_basis (a : Fin (d + 1) → ZMod p) (j : Fin (d + 1)) :
    (∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹) =
      (Lagrange.basis univ a j).eval 0 := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Lagrange.basisDivisor, mul_comm]

lemma sum_lam_mul_eval {a : Fin (d + 1) → ZMod p} (ha_inj : Function.Injective a)
    (Q : Polynomial (ZMod p)) (hQ : Q.natDegree ≤ d) :
    (∑ j : Fin (d + 1), (∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹) * Q.eval (a j)) =
      Q.eval 0 := by
  have hdeg : Q.degree < (univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (Nat.lt_succ_of_le hQ))
  have hinterp : Lagrange.interpolate univ a (fun j => Q.eval (a j)) = Q :=
    (Lagrange.eq_interpolate (Set.injOn_of_injective ha_inj) hdeg).symm
  have h0 := congrArg (Polynomial.evalRingHom (0 : ZMod p)) hinterp
  rw [Lagrange.interpolate_apply, map_sum] at h0
  simp only [Polynomial.coe_evalRingHom] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, lam_eq_eval_basis]

lemma sum_lam_mul_pow_ne_zero {a : Fin (d + 1) → ZMod p}
    (ha_inj : Function.Injective a) (ha_ne0 : ∀ j, a j ≠ 0) :
    (∑ j : Fin (d + 1), (∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹) * (a j) ^ (d + 1)) ≠ 0 := by
  let W : Polynomial (ZMod p) := ∏ j : Fin (d + 1), (Polynomial.X - Polynomial.C (a j))
  have hW_monic : W.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (a j)
  have hW_deg : W.natDegree = d + 1 := by
    have h1 := Polynomial.natDegree_prod_of_monic (s := (univ : Finset (Fin (d + 1))))
      (f := fun j => Polynomial.X - Polynomial.C (a j)) (fun j _ => Polynomial.monic_X_sub_C (a j))
    simp [W, h1]
  let Q : Polynomial (ZMod p) := Polynomial.X ^ (d + 1) - W
  have hQ_deg : Q.natDegree ≤ d := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hlt : Q.natDegree < d + 1 := by
        have hle : Q.natDegree ≤ d + 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          simp [hW_deg]
        refine lt_of_le_of_ne hle fun heq => ?_
        have hcoeff : Q.coeff (d + 1) = 0 := by
          simp [Q, Polynomial.coeff_X_pow, ← hW_deg, hW_monic.coeff_natDegree]
        have hne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
        rw [heq] at hne
        exact hne hcoeff
      omega
  have hQ_eval : ∀ j : Fin (d + 1), Q.eval (a j) = (a j) ^ (d + 1) := fun j => by
    have hWj : W.eval (a j) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    simp [Q, hWj]
  have hsum : (∑ j : Fin (d + 1), (∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹) * (a j) ^ (d + 1)) =
      Q.eval 0 := by
    rw [← sum_lam_mul_eval ha_inj Q hQ_deg]
    refine Finset.sum_congr rfl fun j _ => by rw [hQ_eval j]
  rw [hsum]
  have hW0 : W.eval 0 = ∏ j : Fin (d + 1), (-a j) := by
    simp [W, Polynomial.eval_prod]
  have hQ0 : Q.eval 0 = -∏ j : Fin (d + 1), (-a j) := by
    simp [Q, hW0]
  rw [hQ0]
  refine neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (ha_ne0 j))

end Lagrange

section ReducedPoly

variable {p : ℕ} [Fact (Nat.Prime p)]

lemma hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
lemma hp_two : 2 ≤ p := (Fact.out : Nat.Prime p).two_le

lemma totalDegree_sum_le {ι R : Type*} [CommSemiring R] {α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι R) (B : ℕ) (h : ∀ a ∈ s, (f a).totalDegree ≤ B) :
    (∑ a ∈ s, f a).totalDegree ≤ B := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

lemma poly_eval_finset_sum {R α : Type*} [CommSemiring R] (s : Finset α)
    (f : α → Polynomial R) (t : R) :
    (∑ a ∈ s, f a).eval t = ∑ a ∈ s, (f a).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

lemma poly_coeff_finset_sum {R α : Type*} [Semiring R] (s : Finset α)
    (f : α → Polynomial R) (k : ℕ) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  simp

/-- Reduced zero lemma on Fin n variables over ZMod p. -/
lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod p)),
      (∀ s ∈ Q.support, ∀ i : Fin n, s i < p) →
      (∀ x : Fin n → ZMod p, MvPolynomial.eval x Q = 0) →
      Q = 0
  | 0, Q, _, heval => by
    have h1 : Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
      rw [MvPolynomial.eq_C_of_isEmpty Q]
      simp
    rw [h1, heval Fin.elim0, map_zero]
  | n + 1, Q, hdeg, heval => by
    let P := MvPolynomial.finSuccEquiv (ZMod p) n Q
    have hP0 : P = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun r => ?_)
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      apply mvPoly_eq_zero_of_eval_eq_zero (P.coeff r)
      · intro s hs i
        have hmem : Finsupp.cons r s ∈ Q.support := by
          rw [MvPolynomial.mem_support_iff] at hs ⊢
          rwa [← MvPolynomial.finSuccEquiv_coeff_coeff]
        simpa [Finsupp.cons_succ] using hdeg (Finsupp.cons r s) hmem i.succ
      · intro x'
        let q : Polynomial (ZMod p) := P.map (MvPolynomial.eval x')
        have hq_eval : ∀ t : ZMod p, q.eval t = 0 := fun t => by
          have h := heval (Fin.cons t x')
          have h2 : MvPolynomial.eval (Fin.cons t x') Q = q.eval t := by
            simp only [q, P, MvPolynomial.eval_eq_eval_mv_eval']
          rw [← h2, h]
        have hq_deg : ∀ k, p ≤ k → q.coeff k = 0 := fun k hk => by
          rw [Polynomial.coeff_map]
          have hPk : P.coeff k = 0 := by
            ext s
            rw [MvPolynomial.finSuccEquiv_coeff_coeff]
            simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_contra hne
            have hmem : Finsupp.cons k s ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
            have hlt := hdeg (Finsupp.cons k s) hmem 0
            simp only [Finsupp.cons_zero] at hlt
            omega
          simp [hPk]
        have hq0 : q = 0 := by
          by_contra hne
          have hnat : q.natDegree < p := by
            by_contra hge
            push Not at hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hne (hq_deg q.natDegree hge)
          have hroots : (univ : Finset (ZMod p)).val ≤ q.roots := by
            rw [Multiset.le_iff_subset (univ : Finset (ZMod p)).nodup]
            intro t _
            rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
            exact hq_eval t
          have hcard : p ≤ q.roots.card := by
            calc p = Fintype.card (ZMod p) := (ZMod.card p).symm
              _ = (univ : Finset (ZMod p)).val.card := rfl
              _ ≤ q.roots.card := Multiset.card_le_card hroots
          have hle := Polynomial.card_roots' q
          omega
        have := congrArg (fun f : Polynomial (ZMod p) => f.coeff r) hq0
        simpa [q] using this
    exact (MvPolynomial.finSuccEquiv (ZMod p) n).injective (by simpa [P] using hP0)

/-- Reduced zero lemma on Fin m + Fin m via finSumFinEquiv. -/
lemma mvPoly_sum_eq_zero_of_eval_eq_zero {m : ℕ}
    (Q : MvPolynomial (Fin m ⊕ Fin m) (ZMod p))
    (hdeg : ∀ s ∈ Q.support, ∀ i, s i < p)
    (heval : ∀ x : Fin m ⊕ Fin m → ZMod p, MvPolynomial.eval x Q = 0) :
    Q = 0 := by
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let Q' : MvPolynomial (Fin (m + m)) (ZMod p) := MvPolynomial.rename e Q
  have hQ'0 : Q' = 0 := by
    apply mvPoly_eq_zero_of_eval_eq_zero Q'
    · intro s hs i
      have hmem : s ∈ (MvPolynomial.rename e Q).support := hs
      rw [MvPolynomial.support_rename_of_injective e.injective] at hmem
      rcases Finset.mem_image.mp hmem with ⟨t, ht, rfl⟩
      simpa [Finsupp.mapDomain_equiv_apply] using hdeg t ht (e.symm i)
    · intro x
      simpa [Q', MvPolynomial.eval_rename] using heval (x ∘ e)
  exact MvPolynomial.rename_injective e e.injective (by simpa [Q'] using hQ'0)

/-- Interpolation of any function (Fin m -> ZMod p) -> ZMod p by a reduced MvPolynomial. -/
noncomputable def interpPoly {m : ℕ} (g : (Fin m → ZMod p) → ZMod p) :
    MvPolynomial (Fin m) (ZMod p) :=
  ∑ u : Fin m → ZMod p,
    MvPolynomial.C (g u) * ∏ i : Fin m, (1 - (MvPolynomial.X i - MvPolynomial.C (u i)) ^ (p - 1))

lemma eval_interpPoly {m : ℕ} (g : (Fin m → ZMod p) → ZMod p) (x : Fin m → ZMod p) :
    MvPolynomial.eval x (interpPoly g) = g x := by
  have hp1 : p - 1 ≠ 0 := by have := hp_two (p := p); omega
  simp only [interpPoly, map_sum, map_mul, map_prod, map_sub, map_one, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [Finset.sum_eq_single x]
  · simp [zero_pow hp1]
  · intro u _ hux
    have hex : ∃ i : Fin m, x i ≠ u i := by
      by_contra h
      push Not at h
      exact hux (funext h).symm
    rcases hex with ⟨i, hi⟩
    have hsub : x i - u i ≠ 0 := sub_ne_zero.mpr hi
    have hpow : (x i - u i) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hsub
    have hprod : (∏ j : Fin m, (1 - (x j - u j) ^ (p - 1))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hpow, sub_self])
    rw [hprod, mul_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

lemma interpPoly_deg_lt {m : ℕ} (g : (Fin m → ZMod p) → ZMod p) :
    ∀ s ∈ (interpPoly g).support, ∀ i : Fin m, s i < p := by
  intro s hs i
  have hle : (interpPoly g).degreeOf i ≤ p - 1 := by
    refine le_trans (MvPolynomial.degreeOf_sum_le i _ _) ?_
    rw [Finset.sup_le_iff]
    intro u _
    refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    refine le_trans (MvPolynomial.degreeOf_prod_le i _ _) ?_
    have hterm : ∀ j : Fin m,
        (1 - (MvPolynomial.X j - MvPolynomial.C (u j)) ^ (p - 1) : MvPolynomial (Fin m) (ZMod p)).degreeOf i
          ≤ if j = i then p - 1 else 0 := fun j => by
      refine le_trans (MvPolynomial.degreeOf_sub_le i _ _) ?_
      rw [MvPolynomial.degreeOf_one, max_eq_right (Nat.zero_le _)]
      refine le_trans (MvPolynomial.degreeOf_pow_le i _ _) ?_
      have hxj : (MvPolynomial.X j - MvPolynomial.C (u j) : MvPolynomial (Fin m) (ZMod p)).degreeOf i
          ≤ if j = i then 1 else 0 := by
        refine le_trans (MvPolynomial.degreeOf_sub_le i _ _) ?_
        rw [MvPolynomial.degreeOf_C, max_eq_left (Nat.zero_le _), MvPolynomial.degreeOf_X]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte] at hxj ⊢
        calc (p - 1) * _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ hxj
          _ = p - 1 := mul_one _
      · simp only [hji, ↓reduceIte] at hxj ⊢
        calc (p - 1) * _ ≤ (p - 1) * 0 := Nat.mul_le_mul_left _ hxj
          _ = 0 := mul_zero _
    calc ∑ j : Fin m, _ ≤ ∑ j : Fin m, (if j = i then p - 1 else 0) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = p - 1 := by simp
  have hsi : s i ≤ (interpPoly g).degreeOf i := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun m => m i) hs
  have hp0 := hp_pos (p := p)
  omega

/-- Reduced exponent mod p - 1 (keeping 0 at 0 and positive integers in 1 .. p - 1). -/
def redExp (p n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) % (p - 1) + 1

lemma redExp_lt (n : ℕ) : redExp p n < p := by
  have hp2 := hp_two (p := p)
  unfold redExp
  split_ifs with h
  · omega
  · have hmod := Nat.mod_lt (n - 1) (by omega : 0 < p - 1)
    omega

omit [Fact (Nat.Prime p)] in
lemma redExp_eq_self {n : ℕ} (hn : n < p) : redExp p n = n := by
  unfold redExp
  split_ifs with h
  · exact h.symm
  · have hlt : n - 1 < p - 1 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

lemma pow_eq_pow_redExp (t : ZMod p) (n : ℕ) : t ^ n = t ^ (redExp p n) := by
  by_cases hn : n = 0
  · subst hn; simp [redExp]
  · by_cases ht : t = 0
    · subst ht
      have hr : redExp p n ≠ 0 := by simp [redExp, hn]
      rw [zero_pow hn, zero_pow hr]
    · have hp1 : 0 < p - 1 := by have := hp_two (p := p); omega
      have hdiv : n = (p - 1) * ((n - 1) / (p - 1)) + ((n - 1) % (p - 1) + 1) := by
        have h := Nat.div_add_mod (n - 1) (p - 1)
        omega
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      have h1 : t ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht
      rw [h1, one_pow, one_mul]
      simp [redExp, hn]

lemma nat_choose_ne_zero_zmod {r k : ℕ} (hk : k ≤ r) (hr : r < p) :
    ((r.choose k : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  have hp : Nat.Prime p := Fact.out
  intro hdvd
  have h1 : r.choose k * k.factorial * (r - k).factorial = r.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have h2 : p ∣ r.factorial := by
    rw [← h1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have h3 := (hp.dvd_factorial).mp h2
  omega

/-- Univariate self-correction implies univariate degree <= d. -/
lemma univ_deg_le_of_sc {d : ℕ} (_hd : d + 2 ≤ p)
    {a : Fin (d + 1) → ZMod p} (ha_inj : Function.Injective a) (ha_ne0 : ∀ j, a j ≠ 0)
    (q : Polynomial (ZMod p)) (hq_deg : q.natDegree < p)
    (hsc : ∀ t s : ZMod p,
      (∑ j : Fin (d + 1), (∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹) * q.eval (t + a j * s)) =
        q.eval t) :
    q.natDegree ≤ d := by
  by_contra hgt
  push Not at hgt
  set r := q.natDegree
  have hr_ge : d + 1 ≤ r := hgt
  have hq_ne : q ≠ 0 := by
    intro h0
    simp [r, h0] at hr_ge
  have hqr_ne : q.coeff r ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  let lam : Fin (d + 1) → ZMod p := fun j => ∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹
  let H : MvPolynomial (Fin 2) (ZMod p) :=
    (∑ j : Fin (d + 1), MvPolynomial.C (lam j) *
      ∑ k ∈ range (r + 1), MvPolynomial.C (q.coeff k) *
        (MvPolynomial.X 0 + MvPolynomial.C (a j) * MvPolynomial.X 1) ^ k) -
    ∑ k ∈ range (r + 1), MvPolynomial.C (q.coeff k) * (MvPolynomial.X 0) ^ k
  have hH_eval : ∀ y : Fin 2 → ZMod p, MvPolynomial.eval y H = 0 := fun y => by
    have hq_eq : ∀ u : ZMod p, (∑ k ∈ range (r + 1), q.coeff k * u ^ k) = q.eval u := fun u =>
      (Polynomial.eval_eq_sum_range (p := q) u).symm
    simp only [H, map_sub, map_sum, map_mul, map_add, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, hq_eq]
    exact sub_eq_zero.mpr (hsc (y 0) (y 1))
  have hH_deg : ∀ s ∈ H.support, ∀ i : Fin 2, s i < p := by
    intro s hs i
    have hle : H.totalDegree ≤ r := by
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · refine totalDegree_sum_le _ _ _ fun j _ => ?_
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine totalDegree_sum_le _ _ _ fun k hk => ?_
        rw [Finset.mem_range] at hk
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
        have hlin : (MvPolynomial.X 0 + MvPolynomial.C (a j) * MvPolynomial.X 1 :
            MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · simp [MvPolynomial.totalDegree_X]
          · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        calc k * _ ≤ k * 1 := Nat.mul_le_mul_left k hlin
          _ = k := mul_one k
          _ ≤ r := Nat.lt_succ_iff.mp hk
      · refine totalDegree_sum_le _ _ _ fun k hk => ?_
        rw [Finset.mem_range] at hk
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
        simp [MvPolynomial.totalDegree_X]
        omega
    have hsi : s i ≤ s.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have htd : s.sum (fun _ k => k) ≤ H.totalDegree := MvPolynomial.le_totalDegree hs
    omega
  have hH0 : H = 0 := mvPoly_eq_zero_of_eval_eq_zero H hH_deg hH_eval
  let mon : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (r - (d + 1)) + Finsupp.single (1 : Fin 2) (d + 1)
  have hcoeff0 : H.coeff mon = 0 := by rw [hH0]; simp
  have hsub_zero : (∑ k ∈ range (r + 1),
      MvPolynomial.C (q.coeff k) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ k).coeff mon = 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (0 : Fin 2) k ≠ mon := by
      intro heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp [mon] at h1
    simp [hne]
  have hterm_mon : ∀ (c : ZMod p) (m1 m2 : ℕ) (n : ℕ),
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ m1 *
        (MvPolynomial.C c * MvPolynomial.X 1) ^ m2 * (n : MvPolynomial (Fin 2) (ZMod p))) =
      MvPolynomial.C (c ^ m2 * (n : ZMod p)) *
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) m1 + Finsupp.single (1 : Fin 2) m2) 1 :=
    fun c m1 m2 n => by
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        ← map_natCast MvPolynomial.C]
      calc MvPolynomial.monomial (Finsupp.single (0 : Fin 2) m1) (1 : ZMod p) *
            (MvPolynomial.C (c ^ m2) * MvPolynomial.monomial (Finsupp.single (1 : Fin 2) m2) 1) *
            MvPolynomial.C (n : ZMod p)
          = (MvPolynomial.C (c ^ m2) * MvPolynomial.C (n : ZMod p)) *
            (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) m1) (1 : ZMod p) *
              MvPolynomial.monomial (Finsupp.single (1 : Fin 2) m2) 1) := by ring
        _ = MvPolynomial.C (c ^ m2 * (n : ZMod p)) *
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) m1 + Finsupp.single (1 : Fin 2) m2) 1 := by
            rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  have hpow_coeff : ∀ (j : Fin (d + 1)) (k : ℕ), k ∈ range (r + 1) →
      ((MvPolynomial.X 0 + MvPolynomial.C (a j) * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) (ZMod p)) ^ k).coeff mon =
        if k = r then ((r.choose (d + 1) : ℕ) : ZMod p) * (a j) ^ (d + 1) else 0 := fun j k hk => by
    rw [add_pow, MvPolynomial.coeff_sum]
    by_cases hkr : k = r
    · subst hkr
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (r - (d + 1))]
      · have hsub : r - (r - (d + 1)) = d + 1 := by omega
        rw [hsub, hterm_mon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        have hchoose : r.choose (r - (d + 1)) = r.choose (d + 1) := Nat.choose_symm hr_ge
        simp only [mon, ↓reduceIte, hchoose, one_mul, mul_comm]
      · intro m _ hm
        rw [hterm_mon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) (r - m) ≠ mon := by
          intro heq
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp [mon] at h0
          exact hm h0
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · simp only [hkr, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm hk
      rw [hterm_mon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) (k - m) ≠ mon := by
        intro heq
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp [mon] at h0 h1
        omega
      simp only [hne, ↓reduceIte, mul_zero]
  have hmain : H.coeff mon =
      q.coeff r * ((r.choose (d + 1) : ℕ) : ZMod p) *
        (∑ j : Fin (d + 1), lam j * (a j) ^ (d + 1)) := by
    simp only [H, MvPolynomial.coeff_sub, hsub_zero, sub_zero, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_C_mul]
    have hinner : ∀ j : Fin (d + 1),
        (∑ k ∈ range (r + 1), q.coeff k *
          ((MvPolynomial.X 0 + MvPolynomial.C (a j) * MvPolynomial.X 1 :
            MvPolynomial (Fin 2) (ZMod p)) ^ k).coeff mon) =
        q.coeff r * (((r.choose (d + 1) : ℕ) : ZMod p) * (a j) ^ (d + 1)) := fun j => by
      rw [Finset.sum_eq_single r]
      · rw [hpow_coeff j r (Finset.mem_range.mpr (Nat.lt_succ_self r))]
        simp
      · intro k hk hkr
        rw [hpow_coeff j k hk]
        simp [hkr]
      · intro hr'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr'
    simp_rw [hinner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmain] at hcoeff0
  have hch_ne : ((r.choose (d + 1) : ℕ) : ZMod p) ≠ 0 := nat_choose_ne_zero_zmod hr_ge hq_deg
  have hlam_ne : (∑ j : Fin (d + 1), lam j * (a j) ^ (d + 1)) ≠ 0 :=
    sum_lam_mul_pow_ne_zero ha_inj ha_ne0
  exact mul_ne_zero (mul_ne_zero hqr_ne hch_ne) hlam_ne hcoeff0

/-- Helper: every s : Fin m ->₀ ℕ with k <= sum s has a sub-multiindex β <= s of weight k. -/
lemma exists_sub_finsupp_sum_eq {m : ℕ} (s : Fin m →₀ ℕ) :
    ∀ k ≤ s.sum (fun _ v => v), ∃ β : Fin m →₀ ℕ, β ≤ s ∧ β.sum (fun _ v => v) = k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ k ih =>
    intro hle
    obtain ⟨β, hβs, hβsum⟩ := ih (Nat.le_of_succ_le hle)
    have hlt : β.sum (fun _ v => v) < s.sum (fun _ v => v) := by omega
    have hex : ∃ i : Fin m, β i < s i := by
      by_contra h
      push Not at h
      have hge : s.sum (fun _ v => v) ≤ β.sum (fun _ v => v) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_le_sum fun i _ => h i
      omega
    rcases hex with ⟨i, hi⟩
    refine ⟨β + Finsupp.single i 1, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [Ne.symm hji]; exact hβs j
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, hβsum]

/-- Multivariate degree extraction: if g is everywhere self-correcting, then interpPoly g has
totalDegree <= d. -/
lemma interpPoly_totalDegree_le {m d : ℕ} (hd : d + 2 ≤ p)
    {a : Fin (d + 1) → ZMod p} (ha_inj : Function.Injective a) (ha_ne0 : ∀ j, a j ≠ 0)
    (g : (Fin m → ZMod p) → ZMod p)
    (hg_sc : ∀ x h : Fin m → ZMod p,
      (∑ j : Fin (d + 1), (∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹) * g (x + a j • h)) = g x) :
    (interpPoly g).totalDegree ≤ d := by
  let P := interpPoly g
  have hP_eval : ∀ x, MvPolynomial.eval x P = g x := eval_interpPoly g
  have hP_deg : ∀ s ∈ P.support, ∀ i, s i < p := interpPoly_deg_lt g
  have hline : ∀ (x h : Fin m → ZMod p) (q : Polynomial (ZMod p)),
      q.natDegree < p → (∀ t : ZMod p, q.eval t = g (x + t • h)) → q.natDegree ≤ d := by
    intro x h q hq_deg hq_eq
    apply univ_deg_le_of_sc hd ha_inj ha_ne0 q hq_deg
    intro t s
    have h1 : ∀ j, q.eval (t + a j * s) = g ((x + t • h) + a j • (s • h)) := fun j => by
      rw [hq_eq, add_smul, mul_smul, add_assoc]
    simp_rw [h1, hq_eq]
    exact hg_sc (x + t • h) (s • h)
  -- Individual degree of P in every variable i is <= d.
  have hP_indiv : ∀ s ∈ P.support, ∀ i : Fin m, s i ≤ d := by
    intro s hs i
    by_contra hgt
    push Not at hgt
    let r := s i
    let Qr : MvPolynomial (Fin m) (ZMod p) :=
      ∑ γ ∈ P.support.filter (fun γ => γ i = r),
        MvPolynomial.monomial (γ - Finsupp.single i r) (P.coeff γ)
    have hQr_deg : ∀ u ∈ Qr.support, ∀ j, u j < p := by
      intro u hu j
      have hu' := Finset.mem_of_subset MvPolynomial.support_sum hu
      rw [Finset.mem_biUnion] at hu'
      rcases hu' with ⟨γ, hγ, huγ⟩
      rw [Finset.mem_filter] at hγ
      have heq : u = γ - Finsupp.single i r := by
        have := Finset.mem_of_subset MvPolynomial.support_monomial_subset huγ
        simpa using this
      rw [heq]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (hP_deg γ hγ.1 j)
    have hQr_eval : ∀ x : Fin m → ZMod p, MvPolynomial.eval x Qr = 0 := by
      intro x
      let x0 : Fin m → ZMod p := Function.update x i 0
      let ei : Fin m → ZMod p := Pi.single i 1
      let q : Polynomial (ZMod p) :=
        ∑ k ∈ range p, Polynomial.C
          (∑ γ ∈ P.support.filter (fun γ => γ i = k),
            P.coeff γ * ∏ j ∈ univ.erase i, (x j) ^ (γ j)) * Polynomial.X ^ k
      have hq_deg : q.natDegree < p := by
        have hle : q.natDegree ≤ p - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
          rw [Finset.mem_range] at hk
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          simp; omega
        have := hp_pos (p := p); omega
      have hq_eq : ∀ t : ZMod p, q.eval t = g (x0 + t • ei) := fun t => by
        rw [← hP_eval, MvPolynomial.eval_eq']
        have hupd : ∀ j : Fin m, (x0 + t • ei) j = if j = i then t else x j := fun j => by
          by_cases hji : j = i
          · subst hji; simp [x0, ei]
          · simp [x0, ei, hji]
        simp_rw [hupd]
        have hterm : ∀ γ ∈ P.support,
            (∏ j : Fin m, (if j = i then t else x j) ^ (γ j)) =
              (∏ j ∈ univ.erase i, (x j) ^ (γ j)) * t ^ (γ i) := fun γ _ => by
          rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i), mul_comm]
          have hp : (∏ j ∈ univ.erase i, (if j = i then t else x j) ^ (γ j)) =
              ∏ j ∈ univ.erase i, (x j) ^ (γ j) :=
            Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
          rw [hp]
          simp
        calc q.eval t
            = ∑ k ∈ range p, (∑ γ ∈ P.support.filter (fun γ => γ i = k),
                P.coeff γ * (∏ j ∈ univ.erase i, (x j) ^ (γ j))) * t ^ k := by
              rw [poly_eval_finset_sum]
              refine Finset.sum_congr rfl fun k _ => by
                rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          _ = ∑ k ∈ range p, ∑ γ ∈ P.support.filter (fun γ => γ i = k),
                P.coeff γ * ((∏ j ∈ univ.erase i, (x j) ^ (γ j)) * t ^ (γ i)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun γ hγ => ?_
              rw [Finset.mem_filter] at hγ
              rw [hγ.2, mul_assoc]
          _ = ∑ γ ∈ P.support, P.coeff γ * ((∏ j ∈ univ.erase i, (x j) ^ (γ j)) * t ^ (γ i)) := by
              exact Finset.sum_fiberwise_of_maps_to (s := P.support) (t := range p)
                (g := fun γ => γ i) (fun γ hγ => Finset.mem_range.mpr (hP_deg γ hγ i)) _
          _ = ∑ γ ∈ P.support, P.coeff γ * ∏ j : Fin m, (if j = i then t else x j) ^ (γ j) := by
              refine Finset.sum_congr rfl fun γ hγ => by rw [hterm γ hγ]
      have hq_le : q.natDegree ≤ d := hline x0 ei q hq_deg hq_eq
      have hqr0 : q.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hqr_eq : q.coeff r = MvPolynomial.eval x Qr := by
        have hr_lt : r < p := hP_deg s hs i
        rw [poly_coeff_finset_sum]
        rw [Finset.sum_eq_single r]
        · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
          simp only [Qr, map_sum, MvPolynomial.eval_monomial]
          refine Finset.sum_congr rfl fun γ hγ => ?_
          rw [Finset.mem_filter] at hγ
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
          have hi0 : (γ - Finsupp.single i r) i = 0 := by simp [hγ.2]
          rw [hi0, pow_zero, one_mul]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [Ne.symm hji]
        · intro k _ hkr
          simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm hkr, ↓reduceIte]
        · intro hmem; exact absurd (Finset.mem_range.mpr hr_lt) hmem
      rw [← hqr_eq, hqr0]
    have hQr0 : Qr = 0 := mvPoly_eq_zero_of_eval_eq_zero Qr hQr_deg hQr_eval
    have hscoeff : Qr.coeff (s - Finsupp.single i r) = P.coeff s := by
      simp only [Qr, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single s]
      · simp
      · intro γ hγ hγs
        rw [Finset.mem_filter] at hγ
        have hne : γ - Finsupp.single i r ≠ s - Finsupp.single i r := by
          intro heq
          apply hγs
          ext j
          by_cases hji : j = i
          · subst hji; exact hγ.2
          · have hsub := congrArg (fun f : Fin m →₀ ℕ => f j) heq
            simpa [Finsupp.single_apply, Ne.symm hji] using hsub
        simp [hne]
      · intro hsm; exact absurd (Finset.mem_filter.mpr ⟨hs, (rfl : s i = r)⟩) hsm
    rw [hQr0] at hscoeff
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hscoeff
    exact (MvPolynomial.mem_support_iff.mp hs) hscoeff.symm
  -- Total degree of P is <= d via reduced-in-t expansion of P(x + t • h).
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  by_contra hgt
  push Not at hgt
  obtain ⟨β, hβs, hβsum⟩ := exists_sub_finsupp_sum_eq s (d + 1) hgt
  let subSet (γ : Fin m →₀ ℕ) : Finset (Fin m →₀ ℕ) :=
    (Fintype.piFinset fun i : Fin m => range (γ i + 1)).image (Finsupp.equivFunOnFinite.symm)
  have hmem_subSet : ∀ (γ u : Fin m →₀ ℕ), u ∈ subSet γ ↔ u ≤ γ := fun γ u => by
    simp only [subSet, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨f, hf, rfl⟩ i
      exact Nat.lt_succ_iff.mp (hf i)
    · intro hle
      exact ⟨u, fun i => Nat.lt_succ_of_le (hle i), by simp⟩
  let binomProd (γ u : Fin m →₀ ℕ) : ZMod p :=
    ∏ i : Fin m, (((γ i).choose (u i) : ℕ) : ZMod p)
  let mkMon (u1 u2 : Fin m →₀ ℕ) : Fin m ⊕ Fin m →₀ ℕ :=
    Finsupp.mapDomain Sum.inl u1 + Finsupp.mapDomain Sum.inr u2
  have hmkMon_inl : ∀ u1 u2 i, mkMon u1 u2 (Sum.inl i) = u1 i := fun u1 u2 i => by
    simp only [mkMon, Finsupp.add_apply]
    have h1 : (Finsupp.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m) u1) (Sum.inl i) = u1 i := by
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : (Finsupp.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m) u2) (Sum.inl i) = 0 := by
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_eq_zero fun j _ => by simp
    rw [h1, h2, add_zero]
  have hmkMon_inr : ∀ u1 u2 i, mkMon u1 u2 (Sum.inr i) = u2 i := fun u1 u2 i => by
    simp only [mkMon, Finsupp.add_apply]
    have h1 : (Finsupp.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m) u1) (Sum.inr i) = 0 := by
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_eq_zero fun j _ => by simp
    have h2 : (Finsupp.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m) u2) (Sum.inr i) = u2 i := by
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2, zero_add]
  let A (r : ℕ) : MvPolynomial (Fin m ⊕ Fin m) (ZMod p) :=
    ∑ γ ∈ P.support, ∑ u ∈ (subSet γ).filter (fun u => redExp p (u.sum fun _ v => v) = r),
      MvPolynomial.monomial (mkMon (γ - u) u) (P.coeff γ * binomProd γ u)
  have hA_eval_d1 : ∀ xh : Fin m ⊕ Fin m → ZMod p, MvPolynomial.eval xh (A (d + 1)) = 0 := by
    intro xh
    let x : Fin m → ZMod p := fun i => xh (Sum.inl i)
    let h : Fin m → ZMod p := fun i => xh (Sum.inr i)
    let q : Polynomial (ZMod p) :=
      ∑ r ∈ range p, Polynomial.C (MvPolynomial.eval xh (A r)) * Polynomial.X ^ r
    have hq_deg : q.natDegree < p := by
      have hle : q.natDegree ≤ p - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
        rw [Finset.mem_range] at hr
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        simp; omega
      have := hp_pos (p := p); omega
    have hq_eq : ∀ t : ZMod p, q.eval t = g (x + t • h) := fun t => by
      rw [← hP_eval, MvPolynomial.eval_eq']
      have hexp : ∀ γ : Fin m →₀ ℕ,
          (∏ i : Fin m, (x i + t * h i) ^ (γ i)) =
            ∑ u ∈ subSet γ, binomProd γ u *
              (∏ i : Fin m, (x i) ^ ((γ - u) i)) *
              (∏ i : Fin m, (h i) ^ (u i)) *
              t ^ (redExp p (u.sum fun _ v => v)) := fun γ => by
        have h1 : (∏ i : Fin m, (x i + t * h i) ^ (γ i)) =
            ∏ i : Fin m, ∑ k ∈ range (γ i + 1),
              ((x i) ^ (γ i - k) * ((h i) ^ k * (((γ i).choose k : ℕ) : ZMod p) * t ^ k)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [add_comm, add_pow]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow]
          ring
        rw [h1, Finset.prod_univ_sum]
        rw [show (Fintype.piFinset fun i : Fin m => range (γ i + 1)).sum _ =
            (subSet γ).sum (fun u => ∏ i : Fin m,
              ((x i) ^ (γ i - u i) * ((h i) ^ (u i) * (((γ i).choose (u i) : ℕ) : ZMod p) * t ^ (u i)))) from by
          rw [Finset.sum_image]
          · rfl
          · intro f1 _ f2 _ h; exact Finsupp.equivFunOnFinite.symm.injective h]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Finset.prod_mul_distrib, binomProd]
        rw [Finset.prod_pow_eq_pow_sum, pow_eq_pow_redExp t]
        have hsum_eq : (∑ i : Fin m, u i) = u.sum (fun _ v => v) :=
          (Finsupp.sum_fintype u (fun _ v => v) (fun _ => rfl)).symm
        rw [hsum_eq]
        have hsub : (∏ i : Fin m, (x i) ^ (γ i - u i)) = ∏ i : Fin m, (x i) ^ ((γ - u) i) :=
          Finset.prod_congr rfl fun i _ => rfl
        rw [hsub]
        ring
      have hmon_eval : ∀ (γ u : Fin m →₀ ℕ),
          MvPolynomial.eval xh (MvPolynomial.monomial (mkMon (γ - u) u) (P.coeff γ * binomProd γ u)) =
          P.coeff γ * binomProd γ u * (∏ i : Fin m, (x i) ^ ((γ - u) i)) *
            (∏ i : Fin m, (h i) ^ (u i)) := fun γ u => by
        rw [MvPolynomial.eval_monomial,
          Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [x, h, mul_assoc]
      calc q.eval t
          = ∑ r ∈ range p, MvPolynomial.eval xh (A r) * t ^ r := by
            rw [poly_eval_finset_sum]
            refine Finset.sum_congr rfl fun r _ => by simp
        _ = ∑ r ∈ range p, ∑ γ ∈ P.support,
              ∑ u ∈ (subSet γ).filter (fun u => redExp p (u.sum fun _ v => v) = r),
                (P.coeff γ * binomProd γ u * (∏ i : Fin m, (x i) ^ ((γ - u) i)) *
                  (∏ i : Fin m, (h i) ^ (u i))) * t ^ r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [A, map_sum, hmon_eval, Finset.sum_mul]
        _ = ∑ γ ∈ P.support, ∑ r ∈ range p,
              ∑ u ∈ (subSet γ).filter (fun u => redExp p (u.sum fun _ v => v) = r),
                (P.coeff γ * binomProd γ u * (∏ i : Fin m, (x i) ^ ((γ - u) i)) *
                  (∏ i : Fin m, (h i) ^ (u i))) * t ^ (redExp p (u.sum fun _ v => v)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun u hu => by
                rw [(Finset.mem_filter.mp hu).2]
        _ = ∑ γ ∈ P.support, ∑ u ∈ subSet γ,
              (P.coeff γ * binomProd γ u * (∏ i : Fin m, (x i) ^ ((γ - u) i)) *
                (∏ i : Fin m, (h i) ^ (u i))) * t ^ (redExp p (u.sum fun _ v => v)) := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            exact Finset.sum_fiberwise_of_maps_to (s := subSet γ) (t := range p)
              (g := fun u => redExp p (u.sum fun _ v => v))
              (fun u _ => Finset.mem_range.mpr (redExp_lt (p := p) _)) _
        _ = ∑ γ ∈ P.support, P.coeff γ * ∏ i : Fin m, (x i + t * h i) ^ (γ i) := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [hexp γ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ γ ∈ P.support, P.coeff γ * ∏ i : Fin m, (x + t • h) i ^ (γ i) := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hq_le : q.natDegree ≤ d := hline x h q hq_deg hq_eq
    have hqd1 : q.coeff (d + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hqd1_eq : q.coeff (d + 1) = MvPolynomial.eval xh (A (d + 1)) := by
      rw [poly_coeff_finset_sum]
      rw [Finset.sum_eq_single (d + 1)]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      · intro r _ hr; simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm hr, ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [← hqd1_eq, hqd1]
  have hA_deg : ∀ v ∈ (A (d + 1)).support, ∀ idx, v idx < p := by
    intro v hv idx
    have hv1 := Finset.mem_of_subset MvPolynomial.support_sum hv
    rw [Finset.mem_biUnion] at hv1
    rcases hv1 with ⟨γ, hγ, hv2⟩
    have hv3 := Finset.mem_of_subset MvPolynomial.support_sum hv2
    rw [Finset.mem_biUnion] at hv3
    rcases hv3 with ⟨u, hu, hv4⟩
    rw [Finset.mem_filter, hmem_subSet] at hu
    have heq : v = mkMon (γ - u) u := by
      have := Finset.mem_of_subset MvPolynomial.support_monomial_subset hv4
      simpa using this
    rw [heq]
    cases idx with
    | inl i =>
      rw [hmkMon_inl]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (hP_deg γ hγ i)
    | inr i =>
      rw [hmkMon_inr]
      exact lt_of_le_of_lt (hu.1 i) (hP_deg γ hγ i)
  have hA0 : A (d + 1) = 0 := mvPoly_sum_eq_zero_of_eval_eq_zero (A (d + 1)) hA_deg hA_eval_d1
  let targetMon : Fin m ⊕ Fin m →₀ ℕ := mkMon (s - β) β
  have hcoeff0 : (A (d + 1)).coeff targetMon = 0 := by rw [hA0]; simp
  have hmon_eq : ∀ (γ u : Fin m →₀ ℕ), u ≤ γ →
      mkMon (γ - u) u = targetMon → γ = s ∧ u = β := fun γ u huγ heq => by
    have hu : u = β := by
      ext i
      have h1 := congrArg (fun f : Fin m ⊕ Fin m →₀ ℕ => f (Sum.inr i)) heq
      simpa [targetMon, hmkMon_inr] using h1
    subst hu
    refine ⟨?_, rfl⟩
    ext i
    have h1 := congrArg (fun f : Fin m ⊕ Fin m →₀ ℕ => f (Sum.inl i)) heq
    have hsub : γ i - u i = s i - u i := by
      simpa [targetMon, hmkMon_inl] using h1
    have hle1 : u i ≤ γ i := huγ i
    have hle2 : u i ≤ s i := hβs i
    omega
  have hcoeff_val : (A (d + 1)).coeff targetMon = P.coeff s * binomProd s β := by
    simp only [A, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single β]
      · simp [targetMon]
      · intro u hu huβ
        rw [Finset.mem_filter, hmem_subSet] at hu
        have hne : mkMon (s - u) u ≠ targetMon :=
          fun heq => huβ (hmon_eq s u hu.1 heq).2
        simp [hne]
      · intro hmem
        have hred : redExp p (β.sum fun _ v => v) = d + 1 := by
          rw [hβsum]
          exact redExp_eq_self (by omega)
        exact absurd (Finset.mem_filter.mpr ⟨(hmem_subSet s β).mpr hβs, hred⟩) hmem
    · intro γ hγ hγs
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.mem_filter, hmem_subSet] at hu
      have hne : mkMon (γ - u) u ≠ targetMon :=
        fun heq => hγs (hmon_eq γ u hu.1 heq).1
      simp [hne]
    · intro hsm; exact absurd hs hsm
  rw [hcoeff_val] at hcoeff0
  have hPs_ne : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hbin_ne : binomProd s β ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact nat_choose_ne_zero_zmod (hβs i) (lt_of_le_of_lt (hP_indiv s hs i) (by omega))
  exact mul_ne_zero hPs_ne hbin_ne hcoeff0

end ReducedPoly

end LowDegreeTestZMod

set_option linter.unusedVariables false in
theorem low_degree_test_zmod :
open Classical Finset in
∀ {p m d : ℕ} [Fact (Nat.Prime p)] (hd : d + 2 ≤ p)
  (a : Fin (d + 1) → ZMod p) (ha_inj : Function.Injective a) (ha_ne0 : ∀ j, a j ≠ 0),
  let lam (j : Fin (d + 1)) : ZMod p := ∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹
  let sc (f : (Fin m → ZMod p) → ZMod p) (x h : Fin m → ZMod p) : ZMod p :=
    ∑ j : Fin (d + 1), lam j * f (x + a j • h)
  (∀ (f : (Fin m → ZMod p) → ZMod p),
    let R := #{xh : (Fin m → ZMod p) × (Fin m → ZMod p) | f xh.1 ≠ sc f xh.1 xh.2}
    (2 * (d + 1) ^ 2 + 3 * (d + 1)) * R < (p ^ m) ^ 2 →
    ¬ (d = 0) → ∃ P : MvPolynomial (Fin m) (ZMod p), P.totalDegree ≤ d ∧
      p ^ m * #{x : Fin m → ZMod p | f x ≠ MvPolynomial.eval x P} ≤ 2 * R ∧
      ∀ x : Fin m → ZMod p,
        p ^ m * #{h : Fin m → ZMod p | sc f x h ≠ MvPolynomial.eval x P} ≤ 2 * (d + 1) * R) := by
  open Classical Finset in
  intro p m d _ hd a ha_inj ha_ne0 lam sc f R hR _hd0
  let V := Fin m → ZMod p
  have hcardV : Fintype.card V = p ^ m := by
    simp [V, ZMod.card]
  have hcardV2 : Fintype.card (V × V) = (p ^ m) ^ 2 := by
    rw [Fintype.card_prod, hcardV, sq]
  have hmax : ∀ x : V, ∃ v : ZMod p, ∀ w : ZMod p,
      #{h : V | sc f x h = w} ≤ #{h : V | sc f x h = v} := fun x => by
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image (univ : Finset (ZMod p))
      (fun w => #{h : V | sc f x h = w}) ⟨0, Finset.mem_univ 0⟩
    exact ⟨v, fun w => hv w (Finset.mem_univ w)⟩
  let g : V → ZMod p := fun x => Classical.choose (hmax x)
  have hg_max : ∀ x w, #{h : V | sc f x h = w} ≤ #{h : V | sc f x h = g x} :=
    fun x => Classical.choose_spec (hmax x)
  have hdist : p ^ m * #{x : V | f x ≠ g x} ≤ 2 * R := by
    have hpt : ∀ x ∈ (univ : Finset V).filter (fun x => f x ≠ g x),
        p ^ m ≤ 2 * #{h : V | f x ≠ sc f x h} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hdisj : Disjoint ((univ : Finset V).filter fun h => sc f x h = f x)
          ((univ : Finset V).filter fun h => sc f x h = g x) := by
        rw [Finset.disjoint_filter]
        intro h _ h1 h2
        exact hx.2 (h1.symm.trans h2)
      have hsum_le : #{h : V | sc f x h = f x} + #{h : V | sc f x h = g x} ≤ p ^ m := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hcardV]
        exact Finset.card_le_univ _
      have hle : #{h : V | sc f x h = f x} ≤ #{h : V | sc f x h = g x} := hg_max x (f x)
      have hcomp : #{h : V | sc f x h = f x} + #{h : V | f x ≠ sc f x h} = p ^ m := by
        have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
          (p := fun h => f x = sc f x h)
        rw [Finset.card_univ, hcardV] at h
        have h1 : #{h : V | sc f x h = f x} = #{h : V | f x = sc f x h} :=
          congrArg Finset.card (Finset.filter_congr fun _ _ => eq_comm)
        rw [h1]; exact h
      omega
    have hR_sum : R = ∑ x : V, #{h : V | f x ≠ sc f x h} := by
      simp only [R, Finset.card_filter]
      exact Fintype.sum_prod_type _
    calc p ^ m * #{x : V | f x ≠ g x}
        = ∑ _x ∈ (univ : Finset V).filter (fun x => f x ≠ g x), p ^ m := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ (univ : Finset V).filter (fun x => f x ≠ g x), 2 * #{h : V | f x ≠ sc f x h} :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ x : V, 2 * #{h : V | f x ≠ sc f x h} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * R := by rw [← Finset.mul_sum, hR_sum]
  have hbij_card : ∀ (e : V × V ≃ V × V) (P : V × V → Prop),
      #{q : V × V | P (e q)} = #{q : V × V | P q} := fun e P => by
    refine Finset.card_bij (fun q _ => e q) ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, hq.2⟩
    · intro q1 _ q2 _ h; exact e.injective h
    · intro q hq; rw [Finset.mem_filter] at hq
      exact ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hq.2⟩, e.apply_symm_apply q⟩
  have hglrsw : ∀ x : V, p ^ m * #{h : V | sc f x h ≠ g x} ≤ 2 * (d + 1) * R := by
    intro x
    let B1 (j : Fin (d + 1)) : Finset (V × V) :=
      (univ : Finset (V × V)).filter fun q => f (x + a j • q.1) ≠ sc f (x + a j • q.1) q.2
    let B2 (k : Fin (d + 1)) : Finset (V × V) :=
      (univ : Finset (V × V)).filter fun q => f (x + a k • q.2) ≠ sc f (x + a k • q.2) q.1
    have hB1 : ∀ j, (B1 j).card = R := fun j => by
      let e : V × V ≃ V × V :=
        { toFun := fun q => (x + a j • q.1, q.2)
          invFun := fun q => ((a j)⁻¹ • (q.1 - x), q.2)
          left_inv := fun ⟨h1, h2⟩ => by
            ext1 <;> simp [smul_smul, inv_mul_cancel₀ (ha_ne0 j)]
          right_inv := fun ⟨u, v⟩ => by
            ext1 <;> simp [smul_smul, mul_inv_cancel₀ (ha_ne0 j)] }
      simpa [B1, R, e] using hbij_card e (fun q => f q.1 ≠ sc f q.1 q.2)
    have hB2 : ∀ k, (B2 k).card = R := fun k => by
      let e : V × V ≃ V × V :=
        { toFun := fun q => (x + a k • q.2, q.1)
          invFun := fun q => (q.2, (a k)⁻¹ • (q.1 - x))
          left_inv := fun ⟨h1, h2⟩ => by
            ext1 <;> simp [smul_smul, inv_mul_cancel₀ (ha_ne0 k)]
          right_inv := fun ⟨u, v⟩ => by
            ext1 <;> simp [smul_smul, mul_inv_cancel₀ (ha_ne0 k)] }
      simpa [B2, R, e] using hbij_card e (fun q => f q.1 ≠ sc f q.1 q.2)
    have hsub : ((univ : Finset (V × V)).filter fun q => sc f x q.1 ≠ sc f x q.2) ⊆
        (univ.biUnion B1) ∪ (univ.biUnion B2) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      by_contra hnot
      rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hnot
      push Not at hnot
      have h1 : ∀ j, f (x + a j • q.1) = sc f (x + a j • q.1) q.2 := fun j => by
        have h := hnot.1 j (Finset.mem_univ j)
        simpa [B1] using h
      have h2 : ∀ k, f (x + a k • q.2) = sc f (x + a k • q.2) q.1 := fun k => by
        have h := hnot.2 k (Finset.mem_univ k)
        simpa [B2] using h
      apply hq.2
      calc sc f x q.1
          = ∑ j : Fin (d + 1), lam j * sc f (x + a j • q.1) q.2 := by
            refine Finset.sum_congr rfl fun j _ => by rw [h1 j]
        _ = ∑ j : Fin (d + 1), ∑ k : Fin (d + 1), lam j * (lam k * f (x + a j • q.1 + a k • q.2)) := by
            refine Finset.sum_congr rfl fun j _ => by simp [sc, Finset.mul_sum]
        _ = ∑ k : Fin (d + 1), ∑ j : Fin (d + 1), lam k * (lam j * f (x + a k • q.2 + a j • q.1)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
              rw [add_right_comm, mul_left_comm]
        _ = ∑ k : Fin (d + 1), lam k * sc f (x + a k • q.2) q.1 := by
            refine Finset.sum_congr rfl fun k _ => by simp [sc, Finset.mul_sum]
        _ = sc f x q.2 := by
            refine Finset.sum_congr rfl fun k _ => by rw [h2 k]
    have hcoll : #{q : V × V | sc f x q.1 ≠ sc f x q.2} ≤ 2 * (d + 1) * R := by
      calc #{q : V × V | sc f x q.1 ≠ sc f x q.2}
          ≤ ((univ.biUnion B1) ∪ (univ.biUnion B2)).card := Finset.card_le_card hsub
        _ ≤ (univ.biUnion B1).card + (univ.biUnion B2).card := Finset.card_union_le _ _
        _ ≤ (∑ j : Fin (d + 1), (B1 j).card) + (∑ k : Fin (d + 1), (B2 k).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ = (d + 1) * R + (d + 1) * R := by simp [hB1, hB2]
        _ = 2 * (d + 1) * R := by ring
    have heq_pairs : #{q : V × V | sc f x q.1 = sc f x q.2} =
        ∑ v : ZMod p, #{h : V | sc f x h = v} * #{h : V | sc f x h = v} := by
      have h1_eq : ∀ h1 : V, #{h2 : V | sc f x h1 = sc f x h2} =
          #{h2 : V | sc f x h2 = sc f x h1} := fun h1 =>
        congrArg Finset.card (Finset.filter_congr fun _ _ => eq_comm)
      calc #{q : V × V | sc f x q.1 = sc f x q.2}
          = ∑ h1 : V, #{h2 : V | sc f x h1 = sc f x h2} := by
            simp only [Finset.card_filter]
            exact Fintype.sum_prod_type _
        _ = ∑ h1 : V, #{h2 : V | sc f x h2 = sc f x h1} :=
            Finset.sum_congr rfl fun h1 _ => h1_eq h1
        _ = ∑ v : ZMod p, ∑ h1 ∈ (univ : Finset V).filter (fun h => sc f x h = v),
              #{h2 : V | sc f x h2 = sc f x h1} := by
            rw [Finset.sum_fiberwise_of_maps_to (g := fun h1 => sc f x h1) (t := univ)]
            intro _ _; exact Finset.mem_univ _
        _ = ∑ v : ZMod p, #{h : V | sc f x h = v} * #{h : V | sc f x h = v} := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have : ∀ h1 ∈ (univ : Finset V).filter (fun h => sc f x h = v),
                #{h2 : V | sc f x h2 = sc f x h1} = #{h2 : V | sc f x h2 = v} := fun h1 hh1 => by
              rw [(Finset.mem_filter.mp hh1).2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hsum_counts : (∑ v : ZMod p, #{h : V | sc f x h = v}) = p ^ m := by
      rw [← hcardV, ← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := fun h => sc f x h)
        (fun _ _ => Finset.mem_univ _)).symm
    have heq_le : #{q : V × V | sc f x q.1 = sc f x q.2} ≤ #{h : V | sc f x h = g x} * p ^ m := by
      rw [heq_pairs, ← hsum_counts, Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hg_max x v)
    have hcomp_pairs : #{q : V × V | sc f x q.1 = sc f x q.2} +
        #{q : V × V | sc f x q.1 ≠ sc f x q.2} = (p ^ m) ^ 2 := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (V × V)))
        (p := fun q => sc f x q.1 = sc f x q.2)
      rw [Finset.card_univ, hcardV2] at h
      exact h
    have hcomp_h : #{h : V | sc f x h = g x} + #{h : V | sc f x h ≠ g x} = p ^ m := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
        (p := fun h => sc f x h = g x)
      rw [Finset.card_univ, hcardV] at h
      exact h
    have hmul : p ^ m * #{h : V | sc f x h = g x} + p ^ m * #{h : V | sc f x h ≠ g x} = (p ^ m) ^ 2 := by
      rw [← mul_add, hcomp_h, sq]
    nlinarith
  have hprod_fst_card : ∀ (P : V → Prop),
      #{q : V × V | P q.1} = p ^ m * #{h1 : V | P h1} := fun P => by
    have h1 : #{q : V × V | P q.1} = ∑ x : V, ∑ _y : V, if P x then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul, ← Finset.mul_sum,
      ← Finset.card_filter]
  have hg_sc : ∀ x h : V, sc g x h = g x := by
    intro x h
    let E0 : Finset (V × V) := (univ : Finset (V × V)).filter fun q => sc f x q.1 ≠ g x
    let E1 (j : Fin (d + 1)) : Finset (V × V) :=
      (univ : Finset (V × V)).filter fun q =>
        sc f (x + a j • h) (q.1 + a j • q.2) ≠ g (x + a j • h)
    let E2 (k : Fin (d + 1)) : Finset (V × V) :=
      (univ : Finset (V × V)).filter fun q =>
        f (x + a k • q.1) ≠ sc f (x + a k • q.1) (h + a k • q.2)
    have hE0 : E0.card ≤ 2 * (d + 1) * R := by
      have h1 : E0.card = p ^ m * #{h1 : V | sc f x h1 ≠ g x} := by
        convert hprod_fst_card (fun h1 => sc f x h1 ≠ g x)
      rw [h1]; exact hglrsw x
    have hE1 : ∀ j, (E1 j).card ≤ 2 * (d + 1) * R := fun j => by
      let e : V × V ≃ V × V :=
        { toFun := fun q => (q.1 + a j • q.2, q.2)
          invFun := fun q => (q.1 - a j • q.2, q.2)
          left_inv := fun ⟨h1, h2⟩ => by ext1 <;> simp
          right_inv := fun ⟨u, v⟩ => by ext1 <;> simp }
      have h1 : (E1 j).card = #{q : V × V | sc f (x + a j • h) q.1 ≠ g (x + a j • h)} := by
        simpa [E1, e] using hbij_card e (fun q => sc f (x + a j • h) q.1 ≠ g (x + a j • h))
      have h2 : #{q : V × V | sc f (x + a j • h) q.1 ≠ g (x + a j • h)} =
          p ^ m * #{u : V | sc f (x + a j • h) u ≠ g (x + a j • h)} := by
        convert hprod_fst_card (fun u => sc f (x + a j • h) u ≠ g (x + a j • h))
      rw [h1, h2]; exact hglrsw (x + a j • h)
    have hE2 : ∀ k, (E2 k).card = R := fun k => by
      let e : V × V ≃ V × V :=
        { toFun := fun q => (x + a k • q.1, h + a k • q.2)
          invFun := fun q => ((a k)⁻¹ • (q.1 - x), (a k)⁻¹ • (q.2 - h))
          left_inv := fun ⟨h1, h2⟩ => by
            ext1 <;> simp [smul_smul, inv_mul_cancel₀ (ha_ne0 k)]
          right_inv := fun ⟨u, v⟩ => by
            ext1 <;> simp [smul_smul, mul_inv_cancel₀ (ha_ne0 k)] }
      simpa [E2, R, e] using hbij_card e (fun q => f q.1 ≠ sc f q.1 q.2)
    let bad : Finset (V × V) := E0 ∪ (univ.biUnion E1) ∪ (univ.biUnion E2)
    have hbad_lt : bad.card < (univ : Finset (V × V)).card := by
      rw [Finset.card_univ, hcardV2]
      have hle : bad.card ≤ (2 * (d + 1) ^ 2 + 3 * (d + 1)) * R := by
        calc bad.card
            ≤ (E0 ∪ univ.biUnion E1).card + (univ.biUnion E2).card := Finset.card_union_le _ _
          _ ≤ E0.card + (univ.biUnion E1).card + (univ.biUnion E2).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 2 * (d + 1) * R + (∑ j : Fin (d + 1), (E1 j).card) + (∑ k : Fin (d + 1), (E2 k).card) :=
              Nat.add_le_add (Nat.add_le_add hE0 Finset.card_biUnion_le) Finset.card_biUnion_le
          _ ≤ 2 * (d + 1) * R + (∑ _j : Fin (d + 1), 2 * (d + 1) * R) + (∑ _k : Fin (d + 1), R) := by
              refine Nat.add_le_add (Nat.add_le_add le_rfl (Finset.sum_le_sum fun j _ => hE1 j))
                (le_of_eq (Finset.sum_congr rfl fun k _ => hE2 k))
          _ = 2 * (d + 1) * R + (d + 1) * (2 * (d + 1) * R) + (d + 1) * R := by simp
          _ = (2 * (d + 1) ^ 2 + 3 * (d + 1)) * R := by ring
      exact lt_of_le_of_lt hle hR
    have hex : ∃ q : V × V, q ∉ bad := by
      by_contra hall
      push Not at hall
      have hsub : (univ : Finset (V × V)) ⊆ bad := fun q _ => hall q
      exact not_lt_of_ge (Finset.card_le_card hsub) hbad_lt
    rcases hex with ⟨⟨h1, h2⟩, hnot⟩
    simp only [bad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hnot
    push Not at hnot
    have hg0 : sc f x h1 = g x := by simpa [E0] using hnot.1.1
    have hg1 : ∀ j, sc f (x + a j • h) (h1 + a j • h2) = g (x + a j • h) := fun j => by
      simpa [E1] using hnot.1.2 j
    have hg2 : ∀ k, f (x + a k • h1) = sc f (x + a k • h1) (h + a k • h2) := fun k => by
      simpa [E2] using hnot.2 k
    calc sc g x h
        = ∑ j : Fin (d + 1), lam j * sc f (x + a j • h) (h1 + a j • h2) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hg1 j]
      _ = ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
            lam j * (lam k * f ((x + a j • h) + a k • (h1 + a j • h2))) := by
          refine Finset.sum_congr rfl fun j _ => by simp [sc, Finset.mul_sum]
      _ = ∑ k : Fin (d + 1), ∑ j : Fin (d + 1),
            lam k * (lam j * f ((x + a k • h1) + a j • (h + a k • h2))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [mul_left_comm]
          have hvec : (x + a j • h) + a k • (h1 + a j • h2) =
              (x + a k • h1) + a j • (h + a k • h2) := by
            simp only [smul_add, smul_smul, mul_comm (a k) (a j)]
            abel
          rw [hvec]
      _ = ∑ k : Fin (d + 1), lam k * sc f (x + a k • h1) (h + a k • h2) := by
          refine Finset.sum_congr rfl fun k _ => by simp [sc, Finset.mul_sum]
      _ = ∑ k : Fin (d + 1), lam k * f (x + a k • h1) := by
          refine Finset.sum_congr rfl fun k _ => by rw [← hg2 k]
      _ = g x := hg0
  refine ⟨LowDegreeTestZMod.interpPoly g,
    LowDegreeTestZMod.interpPoly_totalDegree_le hd ha_inj ha_ne0 g hg_sc, ?_, ?_⟩
  · convert hdist using 2
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [LowDegreeTestZMod.eval_interpPoly]
  · intro x
    convert hglrsw x using 2
    refine congrArg Finset.card (Finset.filter_congr fun h _ => ?_)
    rw [LowDegreeTestZMod.eval_interpPoly]

#print axioms low_degree_test_zmod

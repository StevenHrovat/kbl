import Mathlib

/-!
# GF(5) MRRW1 linear-code bound `243 * M ≤ 100 * R` (Navon–Samorodnitsky spectral proof)

Proves pnp certified-cut row `ac360770372a` (piece 4 of 4 of `084c9c130138`, L2 t2 r1 30p,
defs `none`): over any finite field `F` of cardinality 5, there exists `M0 : ℕ` such that
every GF(5)-linear `[R, M, ≥ M]` code with `M0 ≤ M` satisfies `243 * M ≤ 100 * R`.

Proof structure (DMP / Navon–Samorodnitsky spectral brick over `GF(5)`):
1. Any field `F` of cardinality 5 has `CharP F 5` and a ring isomorphism `F ≃+* ZMod 5`,
   giving a nontrivial additive character `ψ : F → ℂ` with `ψ(a + b) = ψ a * ψ b`,
   `star (ψ a) = ψ (-a)`, and character orthogonality on `Fin R → F`.
2. Dual-code size `|C⊥| * 5^M = 5^R` and indicator orthogonality for `range enc`.
3. Parseval and Hamming-graph adjacency eigenvalue identity
   `∑ y, (4 * R - 5 * wt y) * normSq (fhat y) = 5^R * ∑ x, f x * (adj f) x`.
4. Explicit rational parabolic-tent radial test function
   `g(w) = (12/55)^w * (r + 1 - w) * (w + 5001 - r)`
   supported on `[r - 5000, r]` with `r = 4 * R / 25`, giving pointwise
   `(adj f) x ≥ (472/243 + 1/1000) * R * f x` for all `R ≥ 100_000_000`.
5. Pure-rational Chernoff ball-volume bound with `t = 1/21` and `5^278 ≤ 21^147`
   (`72/175 < 100/243` since `17496 < 17500`).

Created with AI assistance.
-/

namespace GF5MRRW1

section Char

lemma charP_five {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 5) : CharP F 5 := by
  have h5zero : (5 : F) = 0 := by
    have hcard : Fintype.card F • (1 : F) = 0 := card_nsmul_eq_zero
    rw [hF, nsmul_eq_mul, mul_one] at hcard
    exact_mod_cast hcard
  have hdvd : ringChar F ∣ 5 := (ringChar.spec F 5).mp h5zero
  have hne1 : ringChar F ≠ 1 := by
    intro h1
    have := (ringChar.spec F 1).mpr (by rw [h1])
    simp at this
  have hne0 : ringChar F ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (by norm_num)
  have hp : Nat.Prime 5 := by norm_num
  rcases hp.eq_one_or_self_of_dvd (ringChar F) hdvd with h1 | h5
  · exact absurd h1 hne1
  · exact ringChar.of_eq h5

noncomputable def toZMod {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 5) : F ≃+* ZMod 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : CharP F 5 := charP_five hF
  let φ : ZMod 5 →+* F := ZMod.castHom (dvd_refl 5) F
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, by rw [ZMod.card, hF]⟩
  exact (RingEquiv.ofBijective φ hbij).symm

noncomputable def psi {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 5) (a : F) : ℂ :=
  Complex.exp ((((2 * Real.pi * (((toZMod hF a).val : ℕ) : ℝ) / 5 : ℝ) : ℂ)) * Complex.I)

lemma psi_zero {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 5) : psi hF (0 : F) = 1 := by
  unfold psi
  rw [map_zero, ZMod.val_zero]
  simp

lemma psi_add {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 5) (a b : F) :
    psi hF (a + b) = psi hF a * psi hF b := by
  unfold psi
  rw [← Complex.exp_add, map_add]
  set x := toZMod hF a
  set y := toZMod hF b
  have hval : (x + y).val = (x.val + y.val) % 5 := ZMod.val_add x y
  set q := (x.val + y.val) / 5
  have hdiv : x.val + y.val = (x + y).val + 5 * q := by
    rw [hval]
    exact (Nat.mod_add_div (x.val + y.val) 5).symm
  have hcast : ((x.val : ℂ) + (y.val : ℂ)) = (((x + y).val : ℕ) : ℂ) + 5 * (q : ℂ) := by
    exact_mod_cast hdiv
  have harg :
      (((2 * Real.pi * ((x.val : ℕ) : ℝ) / 5 : ℝ) : ℂ)) * Complex.I +
      (((2 * Real.pi * ((y.val : ℕ) : ℝ) / 5 : ℝ) : ℂ)) * Complex.I =
      (((2 * Real.pi * (((x + y).val : ℕ) : ℝ) / 5 : ℝ) : ℂ)) * Complex.I +
      (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    calc _ = 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / 5 := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((((x + y).val : ℕ) : ℂ) + 5 * (q : ℂ)) / 5 := by rw [hcast]
      _ = _ := by ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma psi_sum {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 5) {ι : Type*} (s : Finset ι) (f : ι → F) :
    psi hF (∑ i ∈ s, f i) = ∏ i ∈ s, psi hF (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psi_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, psi_add hF, ih]

lemma psi_conj {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 5) (a : F) :
    starRingEnd ℂ (psi hF a) = psi hF (-a) := by
  have hmul : psi hF a * psi hF (-a) = 1 := by
    rw [← psi_add hF, add_neg_cancel, psi_zero]
  have hnorm : psi hF a * starRingEnd ℂ (psi hF a) = 1 := by
    unfold psi
    rw [← Complex.exp_conj, ← Complex.exp_add]
    set r : ℝ := 2 * Real.pi * (((toZMod hF a).val : ℕ) : ℝ) / 5
    have hconj : starRingEnd ℂ ((r : ℂ) * Complex.I) = -((r : ℂ) * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [hconj, add_neg_cancel, Complex.exp_zero]
  have hne : psi hF a ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hnorm.trans hmul.symm)

lemma psi_one_ne_one {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 5) : psi hF (1 : F) ≠ 1 := by
  unfold psi
  rw [map_one]
  have hval1 : ((1 : ZMod 5).val : ℕ) = 1 := rfl
  rw [hval1]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI
  have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 5) =
      (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
    calc _ = (((2 * Real.pi * ((1 : ℕ) : ℝ) / 5 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = _ := by ring
  have h2 : (1 : ℂ) / 5 = (n : ℂ) := mul_left_cancel₀ h2piI h1
  have h3 : (1 : ℂ) = 5 * (n : ℂ) := by
    calc (1 : ℂ) = 5 * ((1 : ℂ) / 5) := by ring
      _ = 5 * (n : ℂ) := by rw [h2]
  have h4 : (1 : ℤ) = 5 * n := by exact_mod_cast h3
  omega

lemma sum_psi_univ {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 5) : ∑ c : F, psi hF c = 0 := by
  have hshift : ∑ c : F, psi hF c = ∑ c : F, psi hF (c + 1) :=
    (Fintype.sum_equiv (Equiv.addRight (1 : F)) _ _ (fun _ => rfl)).symm
  have hmul : ∑ c : F, psi hF (c + 1) = psi hF 1 * ∑ c : F, psi hF c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [psi_add hF, mul_comm]
  rw [hmul] at hshift
  have h0 : (psi hF 1 - 1) * ∑ c : F, psi hF c = 0 := by
    calc (psi hF 1 - 1) * ∑ c : F, psi hF c
        = psi hF 1 * ∑ c : F, psi hF c - ∑ c : F, psi hF c := by ring
      _ = 0 := sub_eq_zero.mpr hshift.symm
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) (psi_one_ne_one hF)
  · exact h2

lemma sum_psi_mul {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 5) (a : F) :
    ∑ b : F, psi hF (a * b) = if a = 0 then (5 : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [psi_zero, hF]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
    have heq : ∑ b : F, psi hF (a * b) = ∑ c : F, psi hF c :=
      Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ => rfl)
    rw [heq, sum_psi_univ hF]

lemma sum_psi_mul_ne_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 5) (a : F) :
    ∑ c ∈ Finset.univ.filter (fun x : F => x ≠ 0), psi hF (c * a) =
      if a = 0 then (4 : ℂ) else -1 := by
  have hfilt : Finset.univ.filter (fun x : F => x ≠ 0) = (Finset.univ : Finset F).erase 0 := by
    ext x; simp
  have hadd := Finset.add_sum_erase (Finset.univ : Finset F) (fun c : F => psi hF (c * a))
    (Finset.mem_univ (0 : F))
  have hcomm : ∑ c : F, psi hF (c * a) = ∑ c : F, psi hF (a * c) :=
    Finset.sum_congr rfl fun c _ => by rw [mul_comm]
  have h0 : psi hF (0 * a) = 1 := by rw [zero_mul, psi_zero]
  rw [← hfilt, h0, hcomm, sum_psi_mul hF] at hadd
  set S : ℂ := ∑ c ∈ Finset.univ.filter (fun x : F => x ≠ 0), psi hF (c * a)
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte] at hadd ⊢
    calc S = (1 + S) - 1 := by ring
      _ = (5 : ℂ) - 1 := by rw [hadd]
      _ = 4 := by norm_num
  · simp only [ha, ↓reduceIte] at hadd ⊢
    calc S = (1 + S) - 1 := by ring
      _ = (0 : ℂ) - 1 := by rw [hadd]
      _ = -1 := by norm_num

lemma five_pow_re (n : ℕ) : ((5 : ℂ) ^ n).re = (5 : ℝ) ^ n := by
  rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]

def dot {F : Type} [Field F] {n : ℕ} (x y : Fin n → F) : F := ∑ i : Fin n, x i * y i

lemma dot_comm {F : Type} [Field F] {n : ℕ} (x y : Fin n → F) : dot x y = dot y x := by
  unfold dot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_add_left {F : Type} [Field F] {n : ℕ} (x y z : Fin n → F) :
    dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_neg_left {F : Type} [Field F] {n : ℕ} (x y : Fin n → F) :
    dot (-x) y = -dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma sum_psi_dot {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 5) {n : ℕ} (a : Fin n → F) :
    ∑ x : Fin n → F, psi hF (dot a x) = if a = 0 then (5 : ℂ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → F, psi hF (dot a x) = ∏ i : Fin n, psi hF (a i * x i) := fun x =>
    psi_sum hF Finset.univ (fun i => a i * x i)
  simp_rw [h1]
  have h2 : (∏ i : Fin n, ∑ b : F, psi hF (a i * b)) =
      ∑ x : Fin n → F, ∏ i : Fin n, psi hF (a i * x i) :=
    Fintype.prod_sum (fun i b => psi hF (a i * b))
  rw [← h2]
  simp_rw [sum_psi_mul hF]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
    have hex : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (funext hall)
    rcases hex with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

def wt {F : Type} [Field F] [DecidableEq F] {n : ℕ} (x : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card

lemma sum_psi_adj_eigenvalue {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 5) {n : ℕ} (y : Fin n → F) :
    ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (fun x : F => x ≠ 0), psi hF (c * y i) =
      ((4 * (n : ℝ) - 5 * (wt y : ℝ) : ℝ) : ℂ) := by
  simp_rw [sum_psi_mul_ne_zero hF]
  have hterm : ∀ i : Fin n,
      (if y i = 0 then (4 : ℂ) else -1) = 4 - 5 * (if y i ≠ 0 then (1 : ℂ) else 0) := by
    intro i; by_cases h : y i = 0 <;> simp [h]
    norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole]
  unfold wt
  push_cast
  ring

end Char

section Fourier

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def fhat (hF : Fintype.card F = 5) {R : ℕ}
    (f : (Fin R → F) → ℚ) (y : Fin R → F) : ℂ :=
  ∑ x : Fin R → F, ((f x : ℝ) : ℂ) * psi hF (dot x y)

def adj {R : ℕ} (f : (Fin R → F) → ℚ) (x : Fin R → F) : ℚ :=
  ∑ l : Fin R, ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0), f (Function.update x l (x l + c))

lemma normSq_eq_mul_conj (z : ℂ) : (Complex.normSq z : ℂ) = z * starRingEnd ℂ z := by
  exact (Complex.mul_conj z).symm

lemma parseval (hF : Fintype.card F = 5) {R : ℕ} (f : (Fin R → F) → ℚ) :
    ∑ y : Fin R → F, Complex.normSq (fhat hF f y) =
      (5 : ℝ) ^ R * ∑ x : Fin R → F, ((f x : ℝ) ^ 2) := by
  have hC : (∑ y : Fin R → F, (Complex.normSq (fhat hF f y) : ℂ)) =
      ((5 : ℂ) ^ R) * ∑ x : Fin R → F, (((f x : ℝ) : ℂ) ^ 2) := by
    have hsq : ∀ y : Fin R → F, (Complex.normSq (fhat hF f y) : ℂ) =
        ∑ x : Fin R → F, ∑ z : Fin R → F,
          ((f x : ℝ) : ℂ) * ((f z : ℝ) : ℂ) * psi hF (dot (x - z) y) := by
      intro y
      rw [normSq_eq_mul_conj, fhat, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_mul, Complex.conj_ofReal, psi_conj hF, ← dot_neg_left,
        show x - z = x + (-z) from sub_eq_add_neg x z, dot_add_left, psi_add hF]
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    trans ∑ x : Fin R → F, ∑ z : Fin R → F,
        ((f x : ℝ) : ℂ) * ((f z : ℝ) : ℂ) * ∑ y : Fin R → F, psi hF (dot (x - z) y)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
    · simp_rw [sum_psi_dot hF]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hzx : ∀ z : Fin R → F, x - z = 0 ↔ z = x := by
        intro z; constructor <;> intro h
        · exact (sub_eq_zero.mp h).symm
        · rw [h, sub_self]
      simp_rw [hzx, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  have hre := congrArg Complex.re hC
  simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, five_pow_re, sq] using hre

lemma adj_fourier (hF : Fintype.card F = 5) {R : ℕ} (f : (Fin R → F) → ℚ) :
    ∑ y : Fin R → F, (4 * (R : ℝ) - 5 * (wt y : ℝ)) * Complex.normSq (fhat hF f y) =
      (5 : ℝ) ^ R * ∑ x : Fin R → F, (f x : ℝ) * (adj f x : ℝ) := by
  let nz : Finset F := Finset.univ.filter (fun a : F => a ≠ 0)
  have hC :
      ∑ y : Fin R → F, ((4 * (R : ℝ) - 5 * (wt y : ℝ) : ℝ) : ℂ) * (Complex.normSq (fhat hF f y) : ℂ) =
      (5 : ℂ) ^ R * ∑ x : Fin R → F, ((f x : ℝ) : ℂ) * ((adj f x : ℝ) : ℂ) := by
    have h1 : ∀ y : Fin R → F,
        ((4 * (R : ℝ) - 5 * (wt y : ℝ) : ℝ) : ℂ) * (Complex.normSq (fhat hF f y) : ℂ) =
        ∑ l : Fin R, ∑ c ∈ nz, ∑ x : Fin R → F, ∑ z : Fin R → F,
          ((f x : ℝ) : ℂ) * ((f z : ℝ) : ℂ) * psi hF (dot (x - z + Pi.single l c) y) := by
      intro y
      rw [← sum_psi_adj_eigenvalue hF y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [normSq_eq_mul_conj, fhat, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hdot : dot (x - z + Pi.single l c) y = dot x y + dot (-z) y + c * y l := by
        rw [dot_add_left, show x - z = x + (-z) from sub_eq_add_neg x z, dot_add_left]
        congr 1
        unfold dot
        have hterm : ∀ i : Fin R,
            (Pi.single l c : Fin R → F) i * y i = if i = l then c * y l else 0 := by
          intro i
          by_cases hil : i = l
          · subst hil; simp
          · simp [hil]
        simp_rw [hterm]
        simp
      rw [map_mul, Complex.conj_ofReal, psi_conj hF, ← dot_neg_left,
        hdot, psi_add hF, psi_add hF]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    trans ∑ l : Fin R, ∑ c ∈ nz, ∑ x : Fin R → F, ∑ z : Fin R → F,
        ((f x : ℝ) : ℂ) * ((f z : ℝ) : ℂ) * ∑ y : Fin R → F, psi hF (dot (x - z + Pi.single l c) y)
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
    · simp_rw [sum_psi_dot hF]
      have hzx : ∀ (l : Fin R) (c : F) (x z : Fin R → F),
          x - z + Pi.single l c = 0 ↔ z = Function.update x l (x l + c) := by
        intro l c x z
        constructor
        · intro h
          funext i
          have hi := congrFun h i
          dsimp at hi
          by_cases hil : i = l
          · subst hil
            simp only [Function.update_self, Pi.single_eq_same] at hi ⊢
            exact eq_of_sub_eq_zero (by linear_combination -hi)
          · simp only [Function.update_of_ne hil, Pi.single_eq_of_ne hil, add_zero] at hi ⊢
            exact (sub_eq_zero.mp hi).symm
        · intro h
          rw [h]
          funext i
          dsimp
          by_cases hil : i = l
          · subst hil
            simp only [Function.update_self, Pi.single_eq_same]
            ring
          · simp only [Function.update_of_ne hil, Pi.single_eq_of_ne hil, add_zero]
            ring
      simp_rw [hzx]
      have hstep : ∀ (l : Fin R) (c : F),
          (∑ x : Fin R → F, ∑ z : Fin R → F,
            ((f x : ℝ) : ℂ) * ((f z : ℝ) : ℂ) *
              if z = Function.update x l (x l + c) then (5 : ℂ) ^ R else 0) =
          (5 : ℂ) ^ R * ∑ x : Fin R → F,
            ((f x : ℝ) : ℂ) * ((f (Function.update x l (x l + c)) : ℝ) : ℂ) := by
        intro l c
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [mul_comm]
      simp_rw [hstep, ← Finset.mul_sum]
      congr 1
      calc ∑ l : Fin R, ∑ c ∈ nz, ∑ x : Fin R → F,
              ((f x : ℝ) : ℂ) * ((f (Function.update x l (x l + c)) : ℝ) : ℂ)
          = ∑ l : Fin R, ∑ x : Fin R → F, ∑ c ∈ nz,
              ((f x : ℝ) : ℂ) * ((f (Function.update x l (x l + c)) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ x : Fin R → F, ∑ l : Fin R, ∑ c ∈ nz,
              ((f x : ℝ) : ℂ) * ((f (Function.update x l (x l + c)) : ℝ) : ℂ) :=
            Finset.sum_comm
        _ = ∑ x : Fin R → F, ((f x : ℝ) : ℂ) * ((adj f x : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [adj]
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
  have hre := congrArg Complex.re hC
  simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, five_pow_re] using hre

end Fourier

section CodeDuality

def enc {F : Type} [Field F] {R M : ℕ} (A : Fin R → Fin M → F) (x : Fin M → F) : Fin R → F :=
  fun l => ∑ i : Fin M, A l i * x i

def dualSet {F : Type} [Field F] [Fintype F] [DecidableEq F] {R M : ℕ}
    (A : Fin R → Fin M → F) : Finset (Fin R → F) :=
  Finset.univ.filter (fun u => ∀ i : Fin M, ∑ l : Fin R, A l i * u l = 0)

lemma dot_enc {F : Type} [Field F] {R M : ℕ} (A : Fin R → Fin M → F)
    (u : Fin R → F) (x : Fin M → F) :
    dot u (enc A x) = ∑ i : Fin M, (∑ l : Fin R, A l i * u l) * x i := by
  simp only [dot, enc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma dualSet_card {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 5) {R M : ℕ} (A : Fin R → Fin M → F)
    (hinj : ∀ x : Fin M → F, enc A x = 0 → x = 0) :
    ((dualSet A).card : ℝ) * (5 : ℝ) ^ M = (5 : ℝ) ^ R := by
  have h1 : ∑ u : Fin R → F, ∑ x : Fin M → F, psi hF (dot u (enc A x)) = (5 : ℂ) ^ R := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin M → F,
        ∑ u : Fin R → F, psi hF (dot u (enc A x)) = if enc A x = 0 then (5 : ℂ) ^ R else 0 := by
      intro x
      simp_rw [dot_comm _ (enc A x)]
      exact sum_psi_dot hF (enc A x)
    simp_rw [hinner]
    have hiff : ∀ x : Fin M → F, enc A x = 0 ↔ x = 0 := fun x =>
      ⟨hinj x, fun hx => by subst hx; funext l; simp [enc]⟩
    simp_rw [hiff]
    simp
  have h2 : ∑ u : Fin R → F, ∑ x : Fin M → F, psi hF (dot u (enc A x)) =
      ((dualSet A).card : ℂ) * (5 : ℂ) ^ M := by
    have hinner : ∀ u : Fin R → F,
        ∑ x : Fin M → F, psi hF (dot u (enc A x)) =
          if u ∈ dualSet A then (5 : ℂ) ^ M else 0 := by
      intro u
      simp_rw [dot_enc]
      have hdot := sum_psi_dot hF (fun i : Fin M => ∑ l : Fin R, A l i * u l)
      simpa [dot, dualSet, funext_iff] using hdot
    simp_rw [hinner]
    simp
  have hC : ((dualSet A).card : ℂ) * (5 : ℂ) ^ M = (5 : ℂ) ^ R := h2.symm.trans h1
  have hre := congrArg Complex.re hC
  simpa [five_pow_re] using hre

lemma dualSet_zero_mem {F : Type} [Field F] [Fintype F] [DecidableEq F] {R M : ℕ}
    (A : Fin R → Fin M → F) : (0 : Fin R → F) ∈ dualSet A := by
  simp [dualSet]

lemma sum_dual_psi_eq_zero_of_not_in_range {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 5) {R M : ℕ}
    (A : Fin R → Fin M → F) (hinj : ∀ x : Fin M → F, enc A x = 0 → x = 0)
    (y : Fin R → F) (hy : ∀ x : Fin M → F, enc A x ≠ y) :
    ∑ u ∈ dualSet A, psi hF (dot u y) = 0 := by
  have htotal : ∑ z : Fin R → F, Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) =
      (5 : ℝ) ^ R * ((dualSet A).card : ℝ) := by
    have hC : ∑ z : Fin R → F, (Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) : ℂ) =
        (5 : ℂ) ^ R * ((dualSet A).card : ℂ) := by
      have hsq : ∀ z : Fin R → F, (Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) : ℂ) =
          ∑ u ∈ dualSet A, ∑ v ∈ dualSet A, psi hF (dot (u - v) z) := by
        intro z
        rw [normSq_eq_mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [psi_conj hF, ← dot_neg_left, show u - v = u + (-v) from sub_eq_add_neg u v,
          dot_add_left, psi_add hF]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      trans ∑ u ∈ dualSet A, ∑ v ∈ dualSet A, ∑ z : Fin R → F, psi hF (dot (u - v) z)
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      · simp_rw [sum_psi_dot hF]
        have hvu : ∀ u v : Fin R → F, u - v = 0 ↔ v = u := by
          intro u v; constructor <;> intro h
          · exact (sub_eq_zero.mp h).symm
          · rw [h, sub_self]
        simp_rw [hvu]
        have hinner : ∀ u ∈ dualSet A,
            ∑ v ∈ dualSet A, (if v = u then (5 : ℂ) ^ R else 0) = (5 : ℂ) ^ R := by
          intro u hu; simp [hu]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hre := congrArg Complex.re hC
    simpa [Complex.ofReal_sum, five_pow_re] using hre
  let codeSet : Finset (Fin R → F) := Finset.univ.image (enc A)
  have hcode_inj : Function.Injective (enc A) := by
    intro x₁ x₂ hx
    have hdiff : enc A (x₁ - x₂) = 0 := by
      funext l
      have hl := congrFun hx l
      simp only [enc, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
      exact sub_eq_zero.mpr hl
    exact sub_eq_zero.mp (hinj (x₁ - x₂) hdiff)
  have hcode_card : (codeSet.card : ℝ) = (5 : ℝ) ^ M := by
    have hc : codeSet.card = Fintype.card (Fin M → F) := by
      rw [Finset.card_image_of_injective _ hcode_inj, Finset.card_univ]
    rw [hc, Fintype.card_fun, hF, Fintype.card_fin]
    push_cast
    rfl
  have hcode_sum : ∑ z ∈ codeSet, Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) =
      (5 : ℝ) ^ R * ((dualSet A).card : ℝ) := by
    have hval : ∀ z ∈ codeSet, Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) =
        ((dualSet A).card : ℝ) ^ 2 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      have h1 : ∀ u ∈ dualSet A, psi hF (dot u (enc A x)) = 1 := by
        intro u hu
        rw [dot_enc]
        have hu' : ∀ i : Fin M, ∑ l : Fin R, A l i * u l = 0 := (Finset.mem_filter.mp hu).2
        simp [hu', psi_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hnat : ((dualSet A).card : ℂ) = (((dualSet A).card : ℝ) : ℂ) := by push_cast; rfl
      rw [hnat, Complex.normSq_ofReal, sq]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hcode_card]
    have hdc := dualSet_card hF A hinj
    nlinarith
  have hrest : ∑ z ∈ (Finset.univ : Finset (Fin R → F)) \ codeSet,
      Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) = 0 := by
    have hsplit : ∑ z ∈ codeSet, Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) +
        ∑ z ∈ (Finset.univ : Finset (Fin R → F)) \ codeSet,
          Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) =
        ∑ z : Fin R → F, Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) :=
      by rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ codeSet)
    linarith
  have hy_mem : y ∈ (Finset.univ : Finset (Fin R → F)) \ codeSet := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ y, ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
    exact hy x hx
  have hsq0 : Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u y)) = 0 := by
    have hle : Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u y)) ≤
        ∑ z ∈ (Finset.univ : Finset (Fin R → F)) \ codeSet,
          Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)) :=
      Finset.single_le_sum
        (f := fun z => Complex.normSq (∑ u ∈ dualSet A, psi hF (dot u z)))
        (fun _ _ => Complex.normSq_nonneg _) hy_mem
    linarith [Complex.normSq_nonneg (∑ u ∈ dualSet A, psi hF (dot u y))]
  exact Complex.normSq_eq_zero.mp hsq0

end CodeDuality

section TestFunction

def alpha_q : ℚ := 12 / 55

def tentG (R : ℕ) (w : ℕ) : ℚ :=
  if (4 * R) / 25 - 5000 ≤ w ∧ w ≤ (4 * R) / 25 then
    alpha_q ^ w * (((4 * R) / 25 + 1 - w : ℕ) : ℚ) * ((w + 5001 - (4 * R) / 25 : ℕ) : ℚ)
  else 0

lemma tentG_nonneg (R w : ℕ) : 0 ≤ tentG R w := by
  unfold tentG
  split_ifs
  · unfold alpha_q; positivity
  · exact le_refl 0

lemma tentG_pos_at_r {R : ℕ} (hR : 100000000 ≤ R) : 0 < tentG R ((4 * R) / 25) := by
  unfold tentG
  rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, le_refl _⟩ h)]
  have h1 : (0 : ℚ) < alpha_q ^ ((4 * R) / 25) := by unfold alpha_q; positivity
  have h2 : (0 : ℚ) < (((4 * R) / 25 + 1 - (4 * R) / 25 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < (4 * R) / 25 + 1 - (4 * R) / 25)
  have h3 : (0 : ℚ) < (((4 * R) / 25 + 5001 - (4 * R) / 25 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < (4 * R) / 25 + 5001 - (4 * R) / 25)
  positivity

lemma tentG_eq_zero_of_gt {R w : ℕ} (hw : (4 * R) / 25 < w) : tentG R w = 0 := by
  unfold tentG
  rw [ite_eq_right_iff.mpr (fun h => by omega)]

lemma tentG_eigen_ineq {R w : ℕ} (hR : 100000000 ≤ R) (hwR : w ≤ R) :
    ((472 : ℚ) / 243 + 1 / 1000) * (R : ℚ) * tentG R w ≤
      (w : ℚ) * tentG R (w - 1) + 3 * (w : ℚ) * tentG R w +
      4 * ((R - w : ℕ) : ℚ) * tentG R (w + 1) := by
  set r := (4 * R) / 25 with hr_def
  have hr_ge : 16000000 ≤ r := by omega
  by_cases hwin : r - 5000 ≤ w ∧ w ≤ r
  · rcases hwin with ⟨hw_lo, hw_hi⟩
    set u := r - w with hu_def
    have hu_le : u ≤ 5000 := by omega
    have hPw : ((r + 1 - w : ℕ) : ℚ) * ((w + 5001 - r : ℕ) : ℚ) =
        ((u : ℚ) + 1) * ((5001 : ℚ) - (u : ℚ)) := by
      have h1 : (r + 1 - w : ℕ) = u + 1 := by omega
      have h2 : (w + 5001 - r : ℕ) = 5001 - u := by omega
      rw [h1, h2]
      push_cast [show u ≤ 5001 by omega]
      ring
    have hgw : tentG R w = alpha_q ^ w * (((u : ℚ) + 1) * ((5001 : ℚ) - (u : ℚ))) := by
      unfold tentG
      rw [← hr_def, ite_eq_left_iff.mpr (fun h => absurd ⟨hw_lo, hw_hi⟩ h), mul_assoc, hPw]
    have hgm1 : tentG R (w - 1) =
        alpha_q ^ (w - 1) * (((u : ℚ) + 2) * ((5000 : ℚ) - (u : ℚ))) := by
      unfold tentG
      rw [← hr_def]
      by_cases huL : u = 5000
      · rw [ite_eq_right_iff.mpr (fun h => by omega)]
        rw [huL]
        push_cast
        ring
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
        have h1 : (r + 1 - (w - 1) : ℕ) = u + 2 := by omega
        have h2 : (w - 1 + 5001 - r : ℕ) = 5000 - u := by omega
        rw [mul_assoc, h1, h2]
        push_cast [hu_le]
        ring
    have hgp1 : tentG R (w + 1) =
        alpha_q ^ (w + 1) * ((u : ℚ) * ((5002 : ℚ) - (u : ℚ))) := by
      unfold tentG
      rw [← hr_def]
      by_cases hu0 : u = 0
      · rw [ite_eq_right_iff.mpr (fun h => by omega)]
        rw [hu0]
        push_cast
        ring
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
        have h1 : (r + 1 - (w + 1) : ℕ) = u := by omega
        have h2 : (w + 1 + 5001 - r : ℕ) = 5002 - u := by omega
        rw [mul_assoc, h1, h2]
        push_cast [show u ≤ 5002 by omega]
        ring
    rw [hgw, hgm1, hgp1]
    have hw_pos : 1 ≤ w := by omega
    have hpow_m1 : alpha_q ^ (w - 1) = alpha_q ^ w * alpha_q⁻¹ := by
      have hw1 : w = (w - 1) + 1 := by omega
      conv_rhs => rw [hw1, pow_succ]
      have ha : alpha_q ≠ 0 := by unfold alpha_q; norm_num
      field_simp [ha]
    have hpow_p1 : alpha_q ^ (w + 1) = alpha_q ^ w * alpha_q := by rw [pow_succ]
    rw [hpow_m1, hpow_p1]
    have hαpos : (0 : ℚ) < alpha_q ^ w := by unfold alpha_q; positivity
    suffices hsuff :
        ((472 : ℚ) / 243 + 1 / 1000) * (R : ℚ) * (((u : ℚ) + 1) * ((5001 : ℚ) - (u : ℚ))) ≤
        (w : ℚ) * alpha_q⁻¹ * (((u : ℚ) + 2) * ((5000 : ℚ) - (u : ℚ))) +
        3 * (w : ℚ) * (((u : ℚ) + 1) * ((5001 : ℚ) - (u : ℚ))) +
        4 * ((R - w : ℕ) : ℚ) * alpha_q * ((u : ℚ) * ((5002 : ℚ) - (u : ℚ))) by
      calc ((472 : ℚ) / 243 + 1 / 1000) * (R : ℚ) *
              (alpha_q ^ w * (((u : ℚ) + 1) * ((5001 : ℚ) - (u : ℚ))))
          = alpha_q ^ w * (((472 : ℚ) / 243 + 1 / 1000) * (R : ℚ) *
              (((u : ℚ) + 1) * ((5001 : ℚ) - (u : ℚ)))) := by ring
        _ ≤ alpha_q ^ w * ((w : ℚ) * alpha_q⁻¹ * (((u : ℚ) + 2) * ((5000 : ℚ) - (u : ℚ))) +
              3 * (w : ℚ) * (((u : ℚ) + 1) * ((5001 : ℚ) - (u : ℚ))) +
              4 * ((R - w : ℕ) : ℚ) * alpha_q * ((u : ℚ) * ((5002 : ℚ) - (u : ℚ)))) :=
            mul_le_mul_of_nonneg_left hsuff hαpos.le
        _ = (w : ℚ) * (alpha_q ^ w * alpha_q⁻¹ * (((u : ℚ) + 2) * ((5000 : ℚ) - (u : ℚ)))) +
              3 * (w : ℚ) * (alpha_q ^ w * (((u : ℚ) + 1) * ((5001 : ℚ) - (u : ℚ)))) +
              4 * ((R - w : ℕ) : ℚ) * (alpha_q ^ w * alpha_q * ((u : ℚ) * ((5002 : ℚ) - (u : ℚ)))) := by ring
    rw [Nat.cast_sub hwR]
    set P : ℚ := ((u : ℚ) + 1) * ((5001 : ℚ) - (u : ℚ))
    set D : ℚ := (4999 : ℚ) - 2 * (u : ℚ)
    have hu_q_nn : (0 : ℚ) ≤ (u : ℚ) := Nat.cast_nonneg u
    have hu_q_le : (u : ℚ) ≤ 5000 := by exact_mod_cast hu_le
    have hP_ge : (5001 : ℚ) ≤ P := by
      have h1 : (0 : ℚ) ≤ (u : ℚ) * (5000 - (u : ℚ)) := mul_nonneg hu_q_nn (by linarith)
      have h2 : P = 5001 + (u : ℚ) * (5000 - (u : ℚ)) := by dsimp [P]; ring
      linarith
    have hD_le_P : D ≤ P := by
      have h3 : (0 : ℚ) ≤ (u : ℚ) * (5002 - (u : ℚ)) := mul_nonneg hu_q_nn (by linarith)
      have h4 : P - D = 2 + (u : ℚ) * (5002 - (u : ℚ)) := by dsimp [P, D]; ring
      linarith
    have hnegD_le_P : -D ≤ P := by
      have h1 : (0 : ℚ) ≤ (5000 - (u : ℚ)) * ((u : ℚ) + 2) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : P + D = (5000 - (u : ℚ)) * ((u : ℚ) + 2) := by dsimp [P, D]; ring
      linarith
    have hPm1 : ((u : ℚ) + 2) * ((5000 : ℚ) - (u : ℚ)) = P + D := by dsimp [P, D]; ring
    have hPp1 : (u : ℚ) * ((5002 : ℚ) - (u : ℚ)) = P - D - 2 := by dsimp [P, D]; ring
    rw [hPm1, hPp1]
    have hw_lo_q : (4 : ℚ) * (R : ℚ) ≤ 25 * (w : ℚ) + 25 * 5001 := by
      exact_mod_cast (by omega : 4 * R ≤ 25 * w + 25 * 5001)
    have hw_hi_q : 25 * (w : ℚ) ≤ 4 * (R : ℚ) := by
      exact_mod_cast (by omega : 25 * w ≤ 4 * R)
    have hR_q : (100000000 : ℚ) ≤ (R : ℚ) := by exact_mod_cast hR
    set A : ℚ := (w : ℚ) * alpha_q⁻¹
    set B : ℚ := 4 * ((R : ℚ) - (w : ℚ)) * alpha_q
    set C : ℚ := 3 * (w : ℚ)
    set lam : ℚ := ((472 : ℚ) / 243 + 1 / 1000) * (R : ℚ)
    have hA_lo : lam + 2 * B / 5001 ≤ 2 * A + C := by
      dsimp [A, B, C, lam]; unfold alpha_q; linarith
    have hB_lo : lam + 2 * B / 5001 ≤ 2 * B + C := by
      dsimp [A, B, C, lam]; unfold alpha_q; linarith
    have hB_nn : 0 ≤ B := by
      dsimp [B]; unfold alpha_q; linarith
    have h2B_le : 2 * B ≤ (2 * B / 5001) * P := by
      have := mul_le_mul_of_nonneg_left hP_ge (by linarith : (0 : ℚ) ≤ 2 * B / 5001)
      linarith
    have hP_pos : 0 ≤ P := by linarith
    have hstep : (lam + 2 * B / 5001) * P ≤ (A + B + C) * P + (A - B) * D := by
      by_cases hAB : 0 ≤ A - B
      · have h1 : -(A - B) * P ≤ (A - B) * D := by
          have := mul_le_mul_of_nonneg_left hnegD_le_P hAB
          linarith
        have h2 : (lam + 2 * B / 5001) * P ≤ (2 * B + C) * P :=
          mul_le_mul_of_nonneg_right hB_lo hP_pos
        linarith
      · have hBA : 0 ≤ B - A := by linarith
        have h1 : -(B - A) * P ≤ (A - B) * D := by
          have := mul_le_mul_of_nonneg_left hD_le_P hBA
          linarith
        have h2 : (lam + 2 * B / 5001) * P ≤ (2 * A + C) * P :=
          mul_le_mul_of_nonneg_right hA_lo hP_pos
        linarith
    have hrew : A * (P + D) + C * P + B * (P - D - 2) =
        (A + B + C) * P + (A - B) * D - 2 * B := by ring
    change lam * P ≤ A * (P + D) + C * P + B * (P - D - 2)
    rw [hrew]
    linarith
  · have hzero : tentG R w = 0 := by
      unfold tentG
      rw [← hr_def, ite_eq_right_iff.mpr (fun h => absurd h hwin)]
    rw [hzero, mul_zero, mul_zero, add_zero]
    have h1 := tentG_nonneg R (w - 1)
    have h2 := tentG_nonneg R (w + 1)
    positivity

end TestFunction

section MainTheorem

lemma wt_update_eq_sub_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {R : ℕ} (x : Fin R → F) (l : Fin R) (c : F)
    (hl : x l ≠ 0) (hc : x l + c = 0) : wt (Function.update x l (x l + c)) = wt x - 1 := by
  unfold wt
  have hset : Finset.univ.filter (fun i : Fin R => Function.update x l (x l + c) i ≠ 0) =
      (Finset.univ.filter (fun i : Fin R => x i ≠ 0)).erase l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hil : i = l
    · subst hil; simp [hc]
    · simp [hil]
  rw [hset, Finset.card_erase_of_mem]
  simp [hl]

lemma wt_update_eq_self {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {R : ℕ} (x : Fin R → F) (l : Fin R) (c : F)
    (hl : x l ≠ 0) (hc : x l + c ≠ 0) : wt (Function.update x l (x l + c)) = wt x := by
  unfold wt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hil : i = l
  · subst hil; simp [hl, hc]
  · simp [hil]

lemma wt_update_eq_add_one {F : Type} [Field F] [DecidableEq F]
    {R : ℕ} (x : Fin R → F) (l : Fin R) (c : F)
    (hl : x l = 0) (hc : c ≠ 0) : wt (Function.update x l (x l + c)) = wt x + 1 := by
  have hupd : x l + c ≠ 0 := by rw [hl, zero_add]; exact hc
  unfold wt
  have hset : Finset.univ.filter (fun i : Fin R => Function.update x l (x l + c) i ≠ 0) =
      insert l (Finset.univ.filter (fun i : Fin R => x i ≠ 0)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hil : i = l
    · subst hil; simp [hupd]
    · simp [hil]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hl]

lemma adj_radial {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 5) {R : ℕ} (g : ℕ → ℚ) (x : Fin R → F) :
    adj (fun z => g (wt z)) x =
      (wt x : ℚ) * g (wt x - 1) + 3 * (wt x : ℚ) * g (wt x) +
      4 * ((R - wt x : ℕ) : ℚ) * g (wt x + 1) := by
  unfold adj
  let nz : Finset F := Finset.univ.filter (fun a : F => a ≠ 0)
  have hnz_card : nz.card = 4 := by
    have hfilt : nz = (Finset.univ : Finset F).erase 0 := by ext a; simp [nz]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, hF]
  let S := Finset.univ.filter (fun l : Fin R => x l ≠ 0)
  have hsplit : ∑ l : Fin R, ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) =
      ∑ l ∈ S, ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) +
      ∑ l ∈ (Finset.univ : Finset (Fin R)) \ S, ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) :=
    by rw [add_comm]; exact (Finset.sum_sdiff (Finset.subset_univ S)).symm
  rw [hsplit]
  have h1 : ∑ l ∈ S, ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) =
      (wt x : ℚ) * g (wt x - 1) + 3 * (wt x : ℚ) * g (wt x) := by
    have hinner : ∀ l ∈ S,
        ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) = g (wt x - 1) + 3 * g (wt x) := by
      intro l hl
      have hxl : x l ≠ 0 := (Finset.mem_filter.mp hl).2
      have hmem : -x l ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr hxl⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have h0 : g (wt (Function.update x l (x l + -x l))) = g (wt x - 1) := by
        rw [wt_update_eq_sub_one x l (-x l) hxl (add_neg_cancel (x l))]
      have hrest : ∑ c ∈ nz.erase (-x l), g (wt (Function.update x l (x l + c))) = 3 * g (wt x) := by
        have hc : ∀ c ∈ nz.erase (-x l), g (wt (Function.update x l (x l + c))) = g (wt x) := by
          intro c hc
          have hne : c ≠ -x l := (Finset.mem_erase.mp hc).1
          have hadd_ne : x l + c ≠ 0 := by
            intro hzero
            exact hne (eq_neg_of_add_eq_zero_right hzero)
          rw [wt_update_eq_self x l c hxl hadd_ne]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem hmem, hnz_card,
          nsmul_eq_mul]
        norm_num
      rw [h0, hrest]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hS : S.card = wt x := rfl
    rw [hS]
    ring
  have h2 : ∑ l ∈ (Finset.univ : Finset (Fin R)) \ S,
      ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) =
      4 * ((R - wt x : ℕ) : ℚ) * g (wt x + 1) := by
    have hinner : ∀ l ∈ (Finset.univ : Finset (Fin R)) \ S,
        ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) = 4 * g (wt x + 1) := by
      intro l hl
      have hl0 : x l = 0 := by
        have hnot : l ∉ S := (Finset.mem_sdiff.mp hl).2
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
      have hc : ∀ c ∈ nz, g (wt (Function.update x l (x l + c))) = g (wt x + 1) := by
        intro c hc
        exact congrArg g (wt_update_eq_add_one x l c hl0 (Finset.mem_filter.mp hc).2)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hnz_card, nsmul_eq_mul]
      norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Fin R)) \ S).card = R - wt x := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hcard]
    ring
  rw [h1, h2]

lemma ball_card_chernoff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 5) (R r : ℕ) (t : ℚ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ r * ((Finset.univ.filter (fun x : Fin R → F => wt x ≤ r)).card : ℚ) ≤
      (1 + 4 * t) ^ R := by
  let B := Finset.univ.filter (fun x : Fin R → F => wt x ≤ r)
  have h1 : t ^ r * (B.card : ℚ) ≤ ∑ x ∈ B, t ^ (wt x) := by
    have hconst : ∑ _x ∈ B, t ^ r = (B.card : ℚ) * t ^ r := by
      rw [Finset.sum_const, nsmul_eq_mul]
    calc t ^ r * (B.card : ℚ) = ∑ _x ∈ B, t ^ r := by rw [hconst, mul_comm]
      _ ≤ ∑ x ∈ B, t ^ (wt x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hwx : wt x ≤ r := (Finset.mem_filter.mp hx).2
          exact pow_le_pow_of_le_one ht0.le ht1 hwx
  have h2 : ∑ x ∈ B, t ^ (wt x) ≤ ∑ x : Fin R → F, t ^ (wt x) :=
    Finset.sum_le_univ_sum_of_nonneg (fun x => pow_nonneg ht0.le _)
  have h3 : ∑ x : Fin R → F, t ^ (wt x) = (1 + 4 * t) ^ R := by
    have hprod : ∀ x : Fin R → F, t ^ (wt x) = ∏ i : Fin R, (if x i = 0 then (1 : ℚ) else t) := by
      intro x
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin R => x i = 0)]
      have h0 : ∏ i ∈ Finset.univ.filter (fun i : Fin R => x i = 0),
          (if x i = 0 then (1 : ℚ) else t) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp [(Finset.mem_filter.mp hi).2]
      have hnz : ∏ i ∈ Finset.univ.filter (fun i : Fin R => ¬x i = 0),
          (if x i = 0 then (1 : ℚ) else t) = t ^ (wt x) := by
        have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin R => ¬x i = 0),
            (if x i = 0 then (1 : ℚ) else t) = t := by
          intro i hi; simp [(Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
        rfl
      rw [h0, one_mul, hnz]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin R) (a : F) => if a = 0 then (1 : ℚ) else t)]
    have hcoord : ∑ a : F, (if a = 0 then (1 : ℚ) else t) = 1 + 4 * t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      simp only [ite_true]
      have hrest : ∑ a ∈ (Finset.univ : Finset F).erase 0, (if a = 0 then (1 : ℚ) else t) = 4 * t := by
        have hc : ∀ a ∈ (Finset.univ : Finset F).erase 0, (if a = 0 then (1 : ℚ) else t) = t := by
          intro a ha; simp [(Finset.mem_erase.mp ha).1]
        rw [Finset.sum_congr rfl hc, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, hF, nsmul_eq_mul]
        norm_num
      rw [hrest]
    simp [hcoord]
  linarith

lemma vol_const_ineq : (5 : ℚ) ^ 278 ≤ (21 : ℚ) ^ 147 := by
  have h5 : (5 : ℚ) ^ 278 = (5 : ℚ) ^ 139 * (5 : ℚ) ^ 139 := by rw [← pow_add]
  rw [h5]
  norm_num

theorem gf5_mrrw1_bound :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F = 5 →
        ∃ M0 : ℕ, ∀ (M R : ℕ), M0 ≤ M →
          ∀ (A : Fin R → Fin M → F),
            (∀ (x : Fin M → F), (∃ i : Fin M, x i ≠ 0) →
              M ≤ (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A l i * x i) ≠ 0)).card) →
          243 * M ≤ 100 * R := by
  intro F _ _ _ hF
  refine ⟨100000000, ?_⟩
  intro M R hM0 A hdist
  by_contra hlt
  push Not at hlt
  have hMpos : 0 < M := by omega
  have hMR : M ≤ R := by
    let e0 : Fin M → F := fun i => if i = ⟨0, hMpos⟩ then 1 else 0
    have he0 : ∃ i : Fin M, e0 i ≠ 0 := ⟨⟨0, hMpos⟩, by simp [e0]⟩
    have h1 := hdist e0 he0
    have h2 : (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A l i * e0 i) ≠ 0)).card ≤ R := by
      calc _ ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
        _ = R := by simp
    omega
  have hR0 : 100000000 ≤ R := by omega
  have hinj : ∀ x : Fin M → F, enc A x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hex : ∃ i : Fin M, x i ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hd := hdist x hex
    have h0 : (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A l i * x i) ≠ 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _
      simpa [enc] using congrFun hx l
    omega
  set r := (4 * R) / 25 with hr_def
  let f : (Fin R → F) → ℚ := fun x => tentG R (wt x)
  let Ff : (Fin R → F) → ℚ := fun x => ∑ u ∈ dualSet A, f (x + u)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => tentG_nonneg R (wt x)
  have hFf_nn : ∀ x, 0 ≤ Ff x := fun x => Finset.sum_nonneg (fun u _ => hf_nn _)
  -- Step 1: Pointwise eigenvalue lower bound on f, then on Ff (over ℚ, then cast to ℝ)
  set lamQ : ℚ := ((472 : ℚ) / 243 + 1 / 1000) * (R : ℚ)
  have hf_eig : ∀ x : Fin R → F, lamQ * f x ≤ adj f x := by
    intro x
    change lamQ * tentG R (wt x) ≤ adj (fun z => tentG R (wt z)) x
    rw [adj_radial hF (tentG R) x]
    have hwx : wt x ≤ R := by
      unfold wt
      calc _ ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
        _ = R := by simp
    exact tentG_eigen_ineq hR0 hwx
  have hFf_eig : ∀ x : Fin R → F, lamQ * Ff x ≤ adj Ff x := by
    intro x
    have hadj_shift : adj Ff x = ∑ u ∈ dualSet A, adj f (x + u) := by
      unfold adj Ff
      calc ∑ l : Fin R, ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0),
              ∑ u ∈ dualSet A, f (Function.update x l (x l + c) + u)
          = ∑ l : Fin R, ∑ u ∈ dualSet A,
              ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0), f (Function.update x l (x l + c) + u) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ u ∈ dualSet A, ∑ l : Fin R,
              ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0), f (Function.update x l (x l + c) + u) :=
            Finset.sum_comm
        _ = ∑ u ∈ dualSet A, ∑ l : Fin R,
              ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0), f (Function.update (x + u) l ((x + u) l + c)) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun c _ => ?_
            congr 1
            funext i
            by_cases hil : i = l
            · subst hil; simp only [Pi.add_apply, Function.update_self]; ring
            · simp [Function.update_of_ne hil]
    rw [hadj_shift, Finset.mul_sum]
    exact Finset.sum_le_sum (fun u _ => hf_eig _)
  have hlowerQ : lamQ * ∑ x : Fin R → F, (Ff x) ^ 2 ≤ ∑ x : Fin R → F, Ff x * adj Ff x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc lamQ * (Ff x) ^ 2 = Ff x * (lamQ * Ff x) := by ring
      _ ≤ Ff x * adj Ff x := mul_le_mul_of_nonneg_left (hFf_eig x) (hFf_nn x)
  set lam : ℝ := ((472 : ℝ) / 243 + 1 / 1000) * (R : ℝ)
  have hlower : lam * ∑ x : Fin R → F, ((Ff x : ℝ) ^ 2) ≤
      ∑ x : Fin R → F, (Ff x : ℝ) * (adj Ff x : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hlowerQ
    simpa [lam, lamQ] using h
  -- Step 2: Fourier upper bound on Ff
  have hFhat_zero_outside : ∀ y : Fin R → F, (∀ x : Fin M → F, enc A x ≠ y) → fhat hF Ff y = 0 := by
    intro y hy
    unfold fhat Ff
    have h1 : ∀ x : Fin R → F,
        (((∑ u ∈ dualSet A, f (x + u) : ℚ) : ℝ) : ℂ) * psi hF (dot x y) =
        ∑ u ∈ dualSet A, ((f (x + u) : ℝ) : ℂ) * psi hF (dot x y) := by
      intro x; push_cast; exact Finset.sum_mul _ _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hshift : ∀ u ∈ dualSet A,
        ∑ x : Fin R → F, ((f (x + u) : ℝ) : ℂ) * psi hF (dot x y) =
        psi hF (dot (-u) y) * fhat hF f y := by
      intro u _
      unfold fhat
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => ?_
      dsimp
      have hpsi_eq : psi hF (dot x y) = psi hF (dot (-u) y) * psi hF (dot (x + u) y) := by
        rw [← psi_add hF, ← dot_add_left]
        congr 2
        funext i; simp
      rw [hpsi_eq]
      ring
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul]
    have hdual_neg : ∑ u ∈ dualSet A, psi hF (dot (-u) y) = 0 := by
      have hconj : ∑ u ∈ dualSet A, psi hF (dot (-u) y) =
          starRingEnd ℂ (∑ u ∈ dualSet A, psi hF (dot u y)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [psi_conj hF, dot_neg_left]
      rw [hconj, sum_dual_psi_eq_zero_of_not_in_range hF A hinj y hy, map_zero]
    rw [hdual_neg, zero_mul]
  have hupper : (5 : ℝ) ^ R * ∑ x : Fin R → F, (Ff x : ℝ) * (adj Ff x : ℝ) ≤
      (4 * (R : ℝ) - 5 * (M : ℝ)) * ((5 : ℝ) ^ R * ∑ x : Fin R → F, ((Ff x : ℝ) ^ 2)) +
      5 * (M : ℝ) * Complex.normSq (fhat hF Ff 0) := by
    rw [← adj_fourier hF Ff, ← parseval hF Ff]
    have hterm : ∀ y : Fin R → F,
        (4 * (R : ℝ) - 5 * (wt y : ℝ)) * Complex.normSq (fhat hF Ff y) ≤
        (4 * (R : ℝ) - 5 * (M : ℝ)) * Complex.normSq (fhat hF Ff y) +
        (if y = 0 then 5 * (M : ℝ) * Complex.normSq (fhat hF Ff 0) else 0) := by
      intro y
      by_cases hy0 : y = 0
      · subst hy0
        have hw0 : wt (0 : Fin R → F) = 0 := by unfold wt; simp
        rw [hw0]; simp; linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hy0), add_zero]
        by_cases hrange : ∃ x : Fin M → F, enc A x = y
        · rcases hrange with ⟨x, rfl⟩
          have hxne : ∃ i : Fin M, x i ≠ 0 := by
            by_contra hall
            push Not at hall
            have hx0 : x = 0 := funext hall
            apply hy0
            rw [hx0]; funext l; simp [enc]
          have hwt : M ≤ wt (enc A x) := hdist x hxne
          have hwtR : (M : ℝ) ≤ (wt (enc A x) : ℝ) := by exact_mod_cast hwt
          have hns : 0 ≤ Complex.normSq (fhat hF Ff (enc A x)) := Complex.normSq_nonneg _
          nlinarith
        · push Not at hrange
          rw [hFhat_zero_outside y hrange, map_zero, mul_zero, mul_zero]
    calc ∑ y : Fin R → F, (4 * (R : ℝ) - 5 * (wt y : ℝ)) * Complex.normSq (fhat hF Ff y)
        ≤ ∑ y : Fin R → F, ((4 * (R : ℝ) - 5 * (M : ℝ)) * Complex.normSq (fhat hF Ff y) +
            if y = 0 then 5 * (M : ℝ) * Complex.normSq (fhat hF Ff 0) else 0) :=
          Finset.sum_le_sum (fun y _ => hterm y)
      _ = (4 * (R : ℝ) - 5 * (M : ℝ)) * ∑ y : Fin R → F, Complex.normSq (fhat hF Ff y) +
          5 * (M : ℝ) * Complex.normSq (fhat hF Ff 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
  -- Step 3: Relate fhat Ff 0 and ∑ (Ff x)^2 to f
  have hFf_sum0 : Complex.normSq (fhat hF Ff 0) =
      (((dualSet A).card : ℝ) * ∑ x : Fin R → F, (f x : ℝ)) ^ 2 := by
    have hf0 : fhat hF Ff 0 = (((((dualSet A).card : ℝ) * ∑ x : Fin R → F, (f x : ℝ)) : ℝ) : ℂ) := by
      unfold fhat Ff
      have hdot0 : ∀ x : Fin R → F, psi hF (dot x 0) = 1 := by
        intro x; simp [dot, psi_zero]
      simp_rw [hdot0, mul_one]
      have hsum : ∑ x : Fin R → F, (((∑ u ∈ dualSet A, f (x + u) : ℚ) : ℝ) : ℂ) =
          ∑ u ∈ dualSet A, ∑ x : Fin R → F, ((f (x + u) : ℝ) : ℂ) := by
        have h1 : ∀ x : Fin R → F,
            (((∑ u ∈ dualSet A, f (x + u) : ℚ) : ℝ) : ℂ) =
            ∑ u ∈ dualSet A, ((f (x + u) : ℝ) : ℂ) := by intro x; push_cast; rfl
        simp_rw [h1]
        exact Finset.sum_comm
      rw [hsum]
      have hshift : ∀ u ∈ dualSet A,
          ∑ x : Fin R → F, ((f (x + u) : ℝ) : ℂ) = ∑ x : Fin R → F, ((f x : ℝ) : ℂ) :=
        fun u _ => Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
      rw [Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul]
      push_cast; rfl
    rw [hf0, Complex.normSq_ofReal, sq]
  have hFf_sq_ge : ((dualSet A).card : ℝ) * ∑ x : Fin R → F, ((f x : ℝ) ^ 2) ≤
      ∑ x : Fin R → F, ((Ff x : ℝ) ^ 2) := by
    have hpt : ∀ x : Fin R → F,
        ∑ u ∈ dualSet A, ((f (x + u) : ℝ) ^ 2) ≤ ((Ff x : ℝ) ^ 2) := by
      intro x
      dsimp only [Ff]
      push_cast
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [sq]
      have hnn : ∀ v, (0 : ℝ) ≤ (f v : ℝ) := fun v => Rat.cast_nonneg.mpr (hf_nn v)
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun v _ => hnn _) hu) (hnn _)
    calc ((dualSet A).card : ℝ) * ∑ x : Fin R → F, ((f x : ℝ) ^ 2)
        = ∑ u ∈ dualSet A, ∑ x : Fin R → F, ((f (x + u) : ℝ) ^ 2) := by
          have hshift : ∀ u ∈ dualSet A,
              ∑ x : Fin R → F, ((f (x + u) : ℝ) ^ 2) = ∑ x : Fin R → F, ((f x : ℝ) ^ 2) :=
            fun u _ => Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
          rw [Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x : Fin R → F, ∑ u ∈ dualSet A, ((f (x + u) : ℝ) ^ 2) := Finset.sum_comm
      _ ≤ ∑ x : Fin R → F, ((Ff x : ℝ) ^ 2) := Finset.sum_le_sum (fun x _ => hpt x)
  -- Step 4: Cauchy-Schwarz on B(0, r)
  let B := Finset.univ.filter (fun x : Fin R → F => wt x ≤ r)
  have hf_sum_B : ∑ x : Fin R → F, (f x : ℝ) = ∑ x ∈ B, (f x : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ B) fun x _ hx => ?_
    have hgt : r < wt x := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      exact hx
    have hz : f x = 0 := tentG_eq_zero_of_gt hgt
    simp [hz]
  have hCS : (∑ x : Fin R → F, (f x : ℝ)) ^ 2 ≤
      (B.card : ℝ) * ∑ x : Fin R → F, ((f x : ℝ) ^ 2) := by
    rw [hf_sum_B]
    have h1 : (∑ x ∈ B, (f x : ℝ)) ^ 2 ≤
        (∑ _x ∈ B, (1 : ℝ) ^ 2) * ∑ x ∈ B, ((f x : ℝ) ^ 2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun x => (f x : ℝ))
    have h2 : ∑ x ∈ B, ((f x : ℝ) ^ 2) ≤ ∑ x : Fin R → F, ((f x : ℝ) ^ 2) :=
      Finset.sum_le_univ_sum_of_nonneg (fun x => sq_nonneg _)
    have hB_card : ∑ _x ∈ B, (1 : ℝ) ^ 2 = (B.card : ℝ) := by simp
    rw [hB_card] at h1
    calc (∑ x ∈ B, (f x : ℝ)) ^ 2 ≤ (B.card : ℝ) * ∑ x ∈ B, ((f x : ℝ) ^ 2) := h1
      _ ≤ (B.card : ℝ) * ∑ x : Fin R → F, ((f x : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  -- Step 5: Positivity of ∑ f(x)^2
  have hf_sq_pos : 0 < ∑ x : Fin R → F, ((f x : ℝ) ^ 2) := by
    let xr : Fin R → F := fun i => if i.val < r then 1 else 0
    have hxr_wt : wt xr = r := by
      unfold wt
      have hfilt : Finset.univ.filter (fun i : Fin R => xr i ≠ 0) =
          Finset.univ.filter (fun i : Fin R => i.val < r) := by
        ext i; simp [xr]
      rw [hfilt]
      have hr_le_R : r ≤ R := by omega
      have hcard : (Finset.univ.filter (fun i : Fin R => i.val < r)).card =
          (Finset.range r).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          have hkr : k < r := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, by simp [hkr], rfl⟩
      rw [hcard, Finset.card_range]
    have hfxr_pos : 0 < ((f xr : ℝ) ^ 2) := by
      have : (0 : ℚ) < f xr := by
        change 0 < tentG R (wt xr)
        rw [hxr_wt]
        exact tentG_pos_at_r hR0
      have hRpos : (0 : ℝ) < (f xr : ℝ) := Rat.cast_pos.mpr this
      positivity
    have hle : ((f xr : ℝ) ^ 2) ≤ ∑ x : Fin R → F, ((f x : ℝ) ^ 2) :=
      Finset.single_le_sum (f := fun x => ((f x : ℝ) ^ 2)) (fun _ _ => sq_nonneg _) (Finset.mem_univ xr)
    linarith
  -- Step 6: Combine lower & upper bounds to get 5^M ≤ 5000 * B.card
  have hlt_r : 100 * (R : ℝ) < 243 * (M : ℝ) := by exact_mod_cast hlt
  have hgap : (1 : ℝ) / 1000 * (R : ℝ) ≤ lam - (4 * (R : ℝ) - 5 * (M : ℝ)) := by
    dsimp [lam]; linarith
  have h5R_pos : (0 : ℝ) < (5 : ℝ) ^ R := by positivity
  have hdual_pos : (0 : ℝ) < ((dualSet A).card : ℝ) := by
    have : 0 < (dualSet A).card := Finset.card_pos.mpr ⟨0, dualSet_zero_mem A⟩
    exact_mod_cast this
  have hcomb : (1 : ℝ) / 1000 * (R : ℝ) * (5 : ℝ) ^ R *
        (((dualSet A).card : ℝ) * ∑ x, ((f x : ℝ) ^ 2)) ≤
      5 * (M : ℝ) * (((dualSet A).card : ℝ) ^ 2 * ((B.card : ℝ) * ∑ x, ((f x : ℝ) ^ 2))) := by
    have h1 : (lam - (4 * (R : ℝ) - 5 * (M : ℝ))) * ((5 : ℝ) ^ R * ∑ x, ((Ff x : ℝ) ^ 2)) ≤
        5 * (M : ℝ) * Complex.normSq (fhat hF Ff 0) := by
      have hlow2 : lam * ((5 : ℝ) ^ R * ∑ x, ((Ff x : ℝ) ^ 2)) ≤
          (5 : ℝ) ^ R * ∑ x, (Ff x : ℝ) * (adj Ff x : ℝ) := by
        nlinarith
      linarith
    have h2 : (1 : ℝ) / 1000 * (R : ℝ) * ((5 : ℝ) ^ R * (((dualSet A).card : ℝ) * ∑ x, ((f x : ℝ) ^ 2))) ≤
        (lam - (4 * (R : ℝ) - 5 * (M : ℝ))) * ((5 : ℝ) ^ R * ∑ x, ((Ff x : ℝ) ^ 2)) := by
      have hsq_nn : 0 ≤ (5 : ℝ) ^ R * (((dualSet A).card : ℝ) * ∑ x, ((f x : ℝ) ^ 2)) := by positivity
      have hgap_nn : 0 ≤ lam - (4 * (R : ℝ) - 5 * (M : ℝ)) := by
        linarith [show (0 : ℝ) ≤ (R : ℝ) by positivity]
      have h3 : (5 : ℝ) ^ R * (((dualSet A).card : ℝ) * ∑ x, ((f x : ℝ) ^ 2)) ≤
          (5 : ℝ) ^ R * ∑ x, ((Ff x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hFf_sq_ge h5R_pos.le
      calc _ ≤ (lam - (4 * (R : ℝ) - 5 * (M : ℝ))) *
                ((5 : ℝ) ^ R * (((dualSet A).card : ℝ) * ∑ x, ((f x : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_right hgap hsq_nn
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hgap_nn
    have h3 : 5 * (M : ℝ) * Complex.normSq (fhat hF Ff 0) ≤
        5 * (M : ℝ) * (((dualSet A).card : ℝ) ^ 2 * ((B.card : ℝ) * ∑ x, ((f x : ℝ) ^ 2))) := by
      rw [hFf_sum0, mul_pow]
      have hMnn : (0 : ℝ) ≤ 5 * (M : ℝ) * ((dualSet A).card : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have h5M_le_B_R : (5 : ℝ) ^ M ≤ 5000 * (B.card : ℝ) := by
    have hdc := dualSet_card hF A hinj
    have hMRr : (M : ℝ) ≤ (R : ℝ) := by exact_mod_cast hMR
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hfac_pos : (0 : ℝ) < ((dualSet A).card : ℝ) ^ 2 * ∑ x, ((f x : ℝ) ^ 2) := by positivity
    have hstep1 : (1 : ℝ) / 1000 * (R : ℝ) * (5 : ℝ) ^ M *
          (((dualSet A).card : ℝ) ^ 2 * ∑ x, ((f x : ℝ) ^ 2)) ≤
        5 * (M : ℝ) * (B.card : ℝ) * (((dualSet A).card : ℝ) ^ 2 * ∑ x, ((f x : ℝ) ^ 2)) := by
      calc (1 : ℝ) / 1000 * (R : ℝ) * (5 : ℝ) ^ M *
              (((dualSet A).card : ℝ) ^ 2 * ∑ x, ((f x : ℝ) ^ 2))
          = (1 : ℝ) / 1000 * (R : ℝ) * (((dualSet A).card : ℝ) * (5 : ℝ) ^ M) *
              (((dualSet A).card : ℝ) * ∑ x, ((f x : ℝ) ^ 2)) := by ring
        _ = (1 : ℝ) / 1000 * (R : ℝ) * (5 : ℝ) ^ R *
              (((dualSet A).card : ℝ) * ∑ x, ((f x : ℝ) ^ 2)) := by rw [hdc]
        _ ≤ 5 * (M : ℝ) * (((dualSet A).card : ℝ) ^ 2 * ((B.card : ℝ) * ∑ x, ((f x : ℝ) ^ 2))) := hcomb
        _ = 5 * (M : ℝ) * (B.card : ℝ) * (((dualSet A).card : ℝ) ^ 2 * ∑ x, ((f x : ℝ) ^ 2)) := by ring
    have hstep2 : (1 : ℝ) / 1000 * (R : ℝ) * (5 : ℝ) ^ M ≤ 5 * (M : ℝ) * (B.card : ℝ) :=
      le_of_mul_le_mul_right hstep1 hfac_pos
    have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
    have hstep3 : (1 : ℝ) / 1000 * (R : ℝ) * (5 : ℝ) ^ M ≤ 5 * (R : ℝ) * (B.card : ℝ) := by
      nlinarith
    nlinarith
  have h5M_le_B : (5 : ℚ) ^ M ≤ 5000 * (B.card : ℚ) := by
    have hnat : 5 ^ M ≤ 5000 * B.card := by exact_mod_cast h5M_le_B_R
    exact_mod_cast hnat
  -- Step 7: Chernoff volume bound gives (B.card)^175 ≤ 5^(72 * R)
  have hB175 : ((B.card : ℚ)) ^ 175 ≤ (5 : ℚ) ^ (72 * R) := by
    have hch := ball_card_chernoff hF R r ((1 : ℚ) / 21) (by norm_num) (by norm_num)
    have h1t : (1 : ℚ) + 4 * ((1 : ℚ) / 21) = 25 / 21 := by norm_num
    rw [h1t] at hch
    have hB_le : (B.card : ℚ) ≤ (25 / 21 : ℚ) ^ R * (21 : ℚ) ^ r := by
      have hinv : ((1 : ℚ) / 21) ^ r * (21 : ℚ) ^ r = 1 := by
        rw [← mul_pow]; norm_num
      calc (B.card : ℚ) = (21 : ℚ) ^ r * (((1 : ℚ) / 21) ^ r * (B.card : ℚ)) := by
              rw [← mul_assoc, mul_comm ((21 : ℚ) ^ r), hinv, one_mul]
        _ ≤ (21 : ℚ) ^ r * (25 / 21 : ℚ) ^ R :=
              mul_le_mul_of_nonneg_left hch (by positivity)
        _ = (25 / 21 : ℚ) ^ R * (21 : ℚ) ^ r := mul_comm _ _
    have hB175_1 : ((B.card : ℚ)) ^ 175 ≤ ((25 / 21 : ℚ) ^ R * (21 : ℚ) ^ r) ^ 175 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 175
    have h175r : 175 * r ≤ 28 * R := by omega
    have hrpow : ((21 : ℚ) ^ r) ^ 175 ≤ ((21 : ℚ) ^ 28) ^ R := by
      rw [← pow_mul, ← pow_mul, mul_comm r 175]
      exact pow_le_pow_right₀ (by norm_num) h175r
    have hbase : (25 / 21 : ℚ) ^ 175 * (21 : ℚ) ^ 28 ≤ (5 : ℚ) ^ 72 := by
      rw [div_pow]
      have h21_175 : (0 : ℚ) < (21 : ℚ) ^ 175 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ h21_175]
      have h25 : (25 : ℚ) ^ 175 = (5 : ℚ) ^ 72 * (5 : ℚ) ^ 278 := by
        calc (25 : ℚ) ^ 175 = ((5 : ℚ) ^ 2) ^ 175 := by norm_num
          _ = (5 : ℚ) ^ (72 + 278) := by rw [← pow_mul]
          _ = (5 : ℚ) ^ 72 * (5 : ℚ) ^ 278 := pow_add _ _ _
      have h21s : (21 : ℚ) ^ 175 = (21 : ℚ) ^ 147 * (21 : ℚ) ^ 28 := by
        rw [← pow_add]
      rw [h25, h21s]
      have hfac : (0 : ℚ) ≤ (5 : ℚ) ^ 72 * (21 : ℚ) ^ 28 := by positivity
      calc (5 : ℚ) ^ 72 * (5 : ℚ) ^ 278 * (21 : ℚ) ^ 28
          = (5 : ℚ) ^ 278 * ((5 : ℚ) ^ 72 * (21 : ℚ) ^ 28) := by
            rw [mul_assoc, mul_comm ((5 : ℚ) ^ 72), mul_assoc, mul_comm ((21 : ℚ) ^ 28)]
        _ ≤ (21 : ℚ) ^ 147 * ((5 : ℚ) ^ 72 * (21 : ℚ) ^ 28) :=
            mul_le_mul_of_nonneg_right vol_const_ineq hfac
        _ = (5 : ℚ) ^ 72 * ((21 : ℚ) ^ 147 * (21 : ℚ) ^ 28) := by
            rw [mul_comm ((21 : ℚ) ^ 147), mul_assoc, mul_comm ((21 : ℚ) ^ 28)]
    calc ((B.card : ℚ)) ^ 175
        ≤ ((25 / 21 : ℚ) ^ R * (21 : ℚ) ^ r) ^ 175 := hB175_1
      _ = ((25 / 21 : ℚ) ^ 175) ^ R * ((21 : ℚ) ^ r) ^ 175 := by
            rw [mul_pow]; congr 1; rw [← pow_mul, mul_comm R 175, pow_mul]
      _ ≤ ((25 / 21 : ℚ) ^ 175) ^ R * ((21 : ℚ) ^ 28) ^ R :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = ((25 / 21 : ℚ) ^ 175 * (21 : ℚ) ^ 28) ^ R := (mul_pow _ _ _).symm
      _ ≤ ((5 : ℚ) ^ 72) ^ R := pow_le_pow_left₀ (by positivity) hbase R
      _ = (5 : ℚ) ^ (72 * R) := (pow_mul _ _ _).symm
  -- Step 8: Final exponent contradiction: 5^(175 * M) ≤ 5000^175 * 5^(72 * R), impossible!
  have hfinal : (5 : ℚ) ^ (175 * M) ≤ (5000 : ℚ) ^ 175 * (5 : ℚ) ^ (72 * R) := by
    calc (5 : ℚ) ^ (175 * M) = ((5 : ℚ) ^ M) ^ 175 := by rw [← pow_mul, mul_comm]
      _ ≤ (5000 * (B.card : ℚ)) ^ 175 := pow_le_pow_left₀ (by positivity) h5M_le_B 175
      _ = (5000 : ℚ) ^ 175 * ((B.card : ℚ)) ^ 175 := mul_pow _ _ _
      _ ≤ (5000 : ℚ) ^ 175 * (5 : ℚ) ^ (72 * R) :=
            mul_le_mul_of_nonneg_left hB175 (by positivity)
  have h5000 : (5000 : ℚ) ^ 175 < (5 : ℚ) ^ 1050 := by
    have : (5000 : ℚ) < (5 : ℚ) ^ 6 := by norm_num
    calc (5000 : ℚ) ^ 175 < ((5 : ℚ) ^ 6) ^ 175 := pow_lt_pow_left₀ this (by norm_num) (by norm_num)
      _ = (5 : ℚ) ^ 1050 := by rw [← pow_mul]
  have hexp : 72 * R + 1050 ≤ 175 * M := by omega
  have hcontra : (5000 : ℚ) ^ 175 * (5 : ℚ) ^ (72 * R) < (5 : ℚ) ^ (175 * M) := by
    calc (5000 : ℚ) ^ 175 * (5 : ℚ) ^ (72 * R)
        < (5 : ℚ) ^ 1050 * (5 : ℚ) ^ (72 * R) :=
          mul_lt_mul_of_pos_right h5000 (by positivity)
      _ = (5 : ℚ) ^ (72 * R + 1050) := by rw [← pow_add, add_comm]
      _ ≤ (5 : ℚ) ^ (175 * M) := pow_le_pow_right₀ (by norm_num) hexp
  linarith

end MainTheorem

end GF5MRRW1

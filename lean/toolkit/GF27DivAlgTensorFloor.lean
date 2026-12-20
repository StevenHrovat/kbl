import Mathlib

/-!
DMP / PDL IM Frame (191d7fe0ef00 — GF(27) Division-Algebra 6-Tensor Rank Floor 11*M <= R):
- COUNT: finite field F of size Q = Fintype.card F = 27, division algebra mul on (Fin (2*M) -> F)
  with M >= 1_000_000 (so n = 2*M >= 2_000_000), rank-R decomposition (A1, A2, A3, A4, A5, C)
  of the iterated 6-tensor mul x1 (mul x2 (mul x3 (mul x4 x5))).
- WHY-LINKS:
  (1) Generic finite-field Cayley-graph additive character diagonalization + same-weight Hamming
      annulus spectral contraction (reused from kbl brick 2ku GF17DivAlgTensorFloor.lean).
  (2) Generic MRRW1 linear-code step lemma mrrw1_gf27_step_gen: over GF(27), a linear code of
      dimension n >= 2_000_000, length R, and minimum distance d >= (d_num/d_den)*n satisfies
      a_num * n <= a_den * R whenever the rational annulus (p_num/p_den, t0_num/10000) clears both
      the Rayleigh gap >= 1/1000 and the binomial volume floor 2 * B^a_num <= 27^(p_den * a_den).
  (3) 4-step iterated support contraction along x1, x2, x3, x4:
      - Base (injectivity of x5 |-> A5|_S4): |S4| >= n = 2*M.
      - Step 1 (p = 21/67, t0 = 3132/10000, B <= (15/4)*27^33): |S3| >= (401/200)*n.
      - Step 2 (p = 2/11,  t0 = 1816/10000, B <= (19/3)*27^3):  |S2| >= (37/12)*n.
      - Step 3 (p = 8/65,  t0 = 1229/10000, B <= (5/2)*27^15):  |S1| >= (17/4)*n.
      - Step 4 (p = 6/67,  t0 = 894/10000,  B <= (3/2)*27^12):  R    >= (11/2)*n = 11*M.
- TICKS: finite character orthogonality + Cauchy-Schwarz + same-weight & cross-sphere Hamming edges
  + generic rational binomial bound + Bernoulli poly-vs-exp induction.
- BREAK: Checked every step's Rayleigh gap (> 0.005 > 0.001), exact integer binomial bound
  (2 * B^a_num <= 27^(p_den * a_den)), and poly-vs-exp base case (4e11 < 2^39, 39*13400 = 522600 < 2_000_000).
- Brick name: GF27DivAlgTensorFloor (extends kbl brick 2ku GF17DivAlgTensorFloor).
- Source: OpenGoat pnp task 191d7fe0ef00 (Front #46 C, re-cut 2/2 of og-f182f9fa4b5f).
-/

open scoped BigOperators
section SuperGriesmerHelpers

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma exists_nontrivial_add_char (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ ψ : F → ℂ,
      ψ 0 = 1 ∧
      (∀ a b, ψ (a + b) = ψ a * ψ b) ∧
      (∀ a, starRingEnd ℂ (ψ a) = ψ (-a)) ∧
      (∃ a₀ : F, ψ a₀ ≠ 1) := by
  classical
  let p : ℕ := ringChar F
  have hp_ne : p ≠ 0 := by
    intro h0
    have : CharP F 0 := by rw [← h0]; exact ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    exact not_finite F
  have hp_prime : Nat.Prime p := by
    rcases CharP.char_is_prime_or_zero F p with h | h
    · exact h
    · exact absurd h hp_ne
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let b := Module.Basis.ofVectorSpace (ZMod p) F
  have h1 : b.repr (1 : F) ≠ 0 := by
    intro h
    have : (1 : F) = 0 := b.repr.injective (by rw [map_zero]; exact h)
    exact one_ne_zero this
  have h_exists_i : ∃ i, b.repr (1 : F) i ≠ 0 := by
    by_contra h
    push Not at h
    apply h1
    ext i
    exact h i
  rcases h_exists_i with ⟨i₀, hi₀⟩
  let L : F →+ ZMod p :=
    { toFun := fun a => b.repr a i₀
      map_zero' := by simp
      map_add' := fun a c => by simp }
  let θ : F → ℝ := fun a => 2 * Real.pi * ((L a).val : ℝ) / (p : ℝ)
  let ψ : F → ℂ := fun a => Complex.exp (Complex.I * (θ a : ℂ))
  have hψ0 : ψ 0 = 1 := by simp [ψ, θ, L]
  have hψ_add : ∀ a c, ψ (a + c) = ψ a * ψ c := by
    intro a c
    simp only [ψ]
    rw [← Complex.exp_add]
    have hp_ne_c : (p : ℂ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hval : ((L (a + c)).val : ℤ) ≡ ((L a).val : ℤ) + ((L c).val : ℤ) [ZMOD (p : ℤ)] := by
      rw [map_add]
      have h1 : ((L a + L c).val : ZMod p) = (L a + L c) := ZMod.natCast_zmod_val _
      have h2 : (((L a).val + (L c).val : ℕ) : ZMod p) = L a + L c := by
        push_cast; simp
      have h3 : ((L a + L c).val : ZMod p) = (((L a).val + (L c).val : ℕ) : ZMod p) := by
        rw [h1, h2]
      exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ p).mp h3
    rw [Int.modEq_iff_dvd] at hval
    rcases hval with ⟨k, hk⟩
    have hk_c : ((L (a + c)).val : ℂ) - ((L a).val : ℂ) - ((L c).val : ℂ) = -((p : ℂ) * (k : ℂ)) := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hk
      push_cast at this
      linear_combination -this
    have hdiff : (θ (a + c) : ℂ) - ((θ a : ℂ) + (θ c : ℂ)) = -(k : ℂ) * (2 * Real.pi) := by
      simp only [θ]
      push_cast
      have h1 : 2 * (Real.pi : ℂ) * ((L (a + c)).val : ℂ) / (p : ℂ) -
          (2 * (Real.pi : ℂ) * ((L a).val : ℂ) / (p : ℂ) + 2 * (Real.pi : ℂ) * ((L c).val : ℂ) / (p : ℂ)) =
          2 * (Real.pi : ℂ) * (((L (a + c)).val : ℂ) - ((L a).val : ℂ) - ((L c).val : ℂ)) / (p : ℂ) := by
        ring
      rw [h1, hk_c]
      field_simp [hp_ne_c]
    have hexp_eq : Complex.I * (θ (a + c) : ℂ) =
        Complex.I * (θ a : ℂ) + Complex.I * (θ c : ℂ) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      linear_combination Complex.I * hdiff
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨ψ, hψ0, hψ_add, ?_, ?_⟩
  · intro a
    have hmul1 : ψ a * ψ (-a) = 1 := by
      rw [← hψ_add, add_neg_cancel, hψ0]
    have hmul2 : ψ a * starRingEnd ℂ (ψ a) = 1 := by
      simp only [ψ]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      ring_nf
      exact Complex.exp_zero
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul2.trans hmul1.symm)
  · refine ⟨1, ?_⟩
    simp only [ψ]
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨n, hn⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hθ : (θ 1 : ℂ) = (n : ℂ) * (2 * Real.pi) := by
      apply mul_left_cancel₀ hI_ne
      linear_combination hn
    have hreal : θ 1 = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hθ
    have hval_pos : 0 < (L 1).val := by
      apply Nat.pos_of_ne_zero
      intro hz
      apply hi₀
      have : L 1 = 0 := by
        rw [← ZMod.natCast_zmod_val (L 1), hz, Nat.cast_zero]
      exact this
    have hval_lt : (L 1).val < p := ZMod.val_lt (L 1)
    have h1 : 0 < θ 1 := by simp only [θ]; positivity
    have h2 : θ 1 < 2 * Real.pi := by
      simp only [θ]
      rw [div_lt_iff₀ hp_pos]
      have hlt : ((L 1).val : ℝ) < (p : ℝ) := by exact_mod_cast hval_lt
      nlinarith [Real.pi_pos]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have hn_lt : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hn_int_pos : (0 : ℤ) < n := by exact_mod_cast hn_pos
    have hn_int_lt : n < (1 : ℤ) := by exact_mod_cast hn_lt
    omega

private lemma sum_char_mul {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ψ : F → ℂ} (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    {a₀ : F} (ha₀ : ψ a₀ ≠ 1) (c : F) :
    ∑ α : F, ψ (α * c) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [h0]
  · simp only [hc, ↓reduceIte]
    have hshift : ∑ α : F, ψ (α * c) = ψ a₀ * ∑ α : F, ψ (α * c) := by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp (Equiv.addRight (a₀ * c⁻¹)) (fun α : F => ψ (α * c))).symm.trans ?_
      refine Finset.sum_congr rfl fun α _ => ?_
      change ψ ((α + a₀ * c⁻¹) * c) = ψ a₀ * ψ (α * c)
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one, hadd, mul_comm]
    have hsub : (1 - ψ a₀) * ∑ α : F, ψ (α * c) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha₀.symm)

private lemma sum_char_dot {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ψ : F → ℂ} (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    {a₀ : F} (ha₀ : ψ a₀ ≠ 1) {K : ℕ} (w : Fin K → F) :
    ∑ x : Fin K → F, ψ (∑ i : Fin K, x i * w i) =
      if w = 0 then ((Fintype.card F : ℂ) ^ K) else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [h0, Fintype.card_pi]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ i : Fin K, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    let u : Fin K → F := Function.update 0 i₀ (a₀ * (w i₀)⁻¹)
    have hdot_u : ∑ i : Fin K, u i * w i = a₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [u, mul_assoc, inv_mul_cancel₀ hi₀]
      · intro i _ hi
        simp [u, Function.update_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hshift : ∑ x : Fin K → F, ψ (∑ i : Fin K, x i * w i) =
        ψ a₀ * ∑ x : Fin K → F, ψ (∑ i : Fin K, x i * w i) := by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp (Equiv.addRight u) (fun x : Fin K → F => ψ (∑ i, x i * w i))).symm.trans ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      change ψ (∑ i : Fin K, (x i + u i) * w i) = ψ a₀ * ψ (∑ i : Fin K, x i * w i)
      have hsum_eq : ∑ i : Fin K, (x i + u i) * w i = (∑ i, x i * w i) + a₀ := by
        rw [← hdot_u, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
      rw [hsum_eq, hadd, mul_comm]
    have hsub : (1 - ψ a₀) * ∑ x : Fin K → F, ψ (∑ i : Fin K, x i * w i) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha₀.symm)

private lemma cayley_spectral_bound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (K R d : ℕ) (G : Fin R → Fin K → F)
    (hmin : ∀ x : Fin K → F, x ≠ 0 →
      d ≤ (Finset.univ.filter (fun l : Fin R => ∑ i : Fin K, G l i * x i ≠ 0)).card)
    (f : (Fin K → F) → ℝ) :
    let Q : ℝ := Fintype.card F
    let quad : ℝ := ∑ v : Fin K → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F),
      f v * f (fun i => v i + α * G l i)
    Q ^ K * (quad - ((Q - 1) * (R : ℝ) - Q * (d : ℝ)) * ∑ v : Fin K → F, (f v) ^ 2) ≤
      Q * (d : ℝ) * (∑ v : Fin K → F, f v) ^ 2 := by
  intro Q quad
  rcases exists_nontrivial_add_char F with ⟨ψ, hψ0, hψ_add, hψ_conj, a₀, ha₀⟩
  let χ : (Fin K → F) → (Fin K → F) → ℂ := fun x v => ψ (∑ i : Fin K, x i * v i)
  have hχ_add : ∀ x u v, χ x (u + v) = χ x u * χ x v := by
    intro x u v
    simp only [χ, Pi.add_apply]
    have : ∑ i : Fin K, x i * (u i + v i) = (∑ i, x i * u i) + ∑ i, x i * v i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
    rw [this, hψ_add]
  have hχ_neg : ∀ x v, starRingEnd ℂ (χ x v) = χ x (-v) := by
    intro x v
    simp only [χ, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    exact hψ_conj _
  let fhat : (Fin K → F) → ℂ := fun x => ∑ v : Fin K → F, (f v : ℂ) * χ x v
  let w : (Fin K → F) → ℕ := fun x =>
    (Finset.univ.filter (fun l : Fin R => ∑ i : Fin K, G l i * x i ≠ 0)).card
  let lam_r : (Fin K → F) → ℝ := fun x => (Q - 1) * (R : ℝ) - Q * (w x : ℝ)
  let lam_c : (Fin K → F) → ℂ := fun x =>
    ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), χ x (fun i => α * G l i)
  have hlam_eq : ∀ x, lam_c x = (lam_r x : ℂ) := by
    intro x
    have hinner : ∀ l : Fin R,
        ∑ α ∈ Finset.univ.erase (0 : F), χ x (fun i => α * G l i) =
          if ∑ i : Fin K, G l i * x i = 0 then ((Fintype.card F : ℂ) - 1) else -1 := by
      intro l
      have hterm : ∀ α : F, χ x (fun i => α * G l i) = ψ (α * ∑ i : Fin K, G l i * x i) := by
        intro α
        simp only [χ, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hterm]
      have hsum_all := sum_char_mul hψ0 hψ_add ha₀ (∑ i : Fin K, G l i * x i)
      have hsplit : ∑ α : F, ψ (α * ∑ i : Fin K, G l i * x i) =
          ψ (0 * ∑ i : Fin K, G l i * x i) +
            ∑ α ∈ Finset.univ.erase (0 : F), ψ (α * ∑ i : Fin K, G l i * x i) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))).symm
      rw [zero_mul, hψ0] at hsplit
      split_ifs at hsum_all ⊢ with h
      · linear_combination hsum_all - hsplit
      · linear_combination hsum_all - hsplit
    simp only [lam_c]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hcompl : (Finset.univ.filter (fun l : Fin R => ∑ i : Fin K, G l i * x i = 0)).card + w x = R := by
      have := card_filter_add_not (Finset.univ : Finset (Fin R))
        (fun l : Fin R => ∑ i : Fin K, G l i * x i = 0)
      simpa [w] using this
    have hcompl_c : ((Finset.univ.filter (fun l : Fin R => ∑ i : Fin K, G l i * x i = 0)).card : ℂ) =
        (R : ℂ) - (w x : ℂ) := by
      have := congrArg (fun n : ℕ => (n : ℂ)) hcompl
      push_cast at this
      linear_combination this
    simp only [nsmul_eq_mul, lam_r, Q]
    push_cast
    rw [hcompl_c]
    ring
  have hparseval_c : ∑ x : Fin K → F, fhat x * starRingEnd ℂ (fhat x) =
      ((Q ^ K * ∑ v : Fin K → F, (f v) ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ x, fhat x * starRingEnd ℂ (fhat x) =
        ∑ v : Fin K → F, ∑ u : Fin K → F, (f v : ℂ) * (f u : ℂ) * χ x (v - u) := by
      intro x
      simp only [fhat, map_sum, map_mul, Complex.conj_ofReal, hχ_neg]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sub_eq_add_neg, hχ_add]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : ∀ v : Fin K → F,
        ∑ x : Fin K → F, ∑ u : Fin K → F, (f v : ℂ) * (f u : ℂ) * χ x (v - u) =
          ∑ u : Fin K → F, ∑ x : Fin K → F, (f v : ℂ) * (f u : ℂ) * χ x (v - u) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hinner : ∀ v u : Fin K → F,
        ∑ x : Fin K → F, (f v : ℂ) * (f u : ℂ) * χ x (v - u) =
          if u = v then (f v : ℂ) * (f v : ℂ) * ((Fintype.card F : ℂ) ^ K) else 0 := by
      intro v u
      rw [← Finset.mul_sum]
      have hs := sum_char_dot hψ0 hψ_add ha₀ (v - u)
      simp only [χ]
      rw [hs]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
        simp [huv, hne]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul, mul_comm]
    push_cast [Q, sq]
    rfl
  have hquad_c : ∑ x : Fin K → F, (fhat x * starRingEnd ℂ (fhat x)) * lam_c x =
      ((Q ^ K * quad : ℝ) : ℂ) := by
    have h1 : ∀ x, (fhat x * starRingEnd ℂ (fhat x)) * lam_c x =
        ∑ v : Fin K → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), ∑ u : Fin K → F,
          (f v : ℂ) * (f u : ℂ) * χ x (v - u + fun i => α * G l i) := by
      intro x
      simp only [fhat, lam_c, map_sum, map_mul, Complex.conj_ofReal, hχ_neg]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hχ_add, sub_eq_add_neg, hχ_add]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hsw1 : ∀ v : Fin K → F,
        ∑ x : Fin K → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), ∑ u : Fin K → F,
            (f v : ℂ) * (f u : ℂ) * χ x (v - u + fun i => α * G l i) =
          ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), ∑ u : Fin K → F, ∑ x : Fin K → F,
            (f v : ℂ) * (f u : ℂ) * χ x (v - u + fun i => α * G l i) := by
      intro v
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      exact Finset.sum_comm
    simp_rw [hsw1]
    have hinner : ∀ (v : Fin K → F) (l : Fin R) (α : F) (u : Fin K → F),
        ∑ x : Fin K → F, (f v : ℂ) * (f u : ℂ) * χ x (v - u + fun i => α * G l i) =
          if u = (fun i => v i + α * G l i) then
            ((Fintype.card F : ℂ) ^ K) * ((f v : ℂ) * (f (fun i => v i + α * G l i) : ℂ))
          else 0 := by
      intro v l α u
      rw [← Finset.mul_sum]
      have hs := sum_char_dot hψ0 hψ_add ha₀ (v - u + fun i => α * G l i)
      simp only [χ]
      rw [hs]
      have hiff : (v - u + fun i => α * G l i) = 0 ↔ u = (fun i => v i + α * G l i) := by
        constructor
        · intro h
          funext i
          have hi := congrFun h i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi
          linear_combination -hi
        · intro h
          funext i
          rw [h]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
          ring
      by_cases huv : u = (fun i => v i + α * G l i)
      · have hz : (v - u + fun i => α * G l i) = 0 := hiff.mpr huv
        rw [ite_eq_left_iff.mpr (fun h => absurd hz h), ite_eq_left_iff.mpr (fun h => absurd huv h), huv]
        ring
      · have hne : (v - u + fun i => α * G l i) ≠ 0 := mt hiff.mp huv
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (fun h => absurd h huv)]
        ring
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpull :
        ∑ v : Fin K → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F),
            ((Fintype.card F : ℂ) ^ K) * ((f v : ℂ) * (f (fun i => v i + α * G l i) : ℂ)) =
          ((Fintype.card F : ℂ) ^ K) *
            ∑ v : Fin K → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F),
              (f v : ℂ) * (f (fun i => v i + α * G l i) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
    rw [hpull]
    push_cast [Q, quad]
    rfl
  have hparseval : ∑ x : Fin K → F, Complex.normSq (fhat x) = Q ^ K * ∑ v : Fin K → F, (f v) ^ 2 := by
    have := congrArg Complex.re hparseval_c
    simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_conj] at this
    simpa [Complex.ofReal_re] using this
  have hquad : ∑ x : Fin K → F, lam_r x * Complex.normSq (fhat x) = Q ^ K * quad := by
    have := congrArg Complex.re hquad_c
    simp only [Complex.ofReal_re, Complex.re_sum] at this
    have hre : ∀ x, ((fhat x * starRingEnd ℂ (fhat x)) * lam_c x).re =
        lam_r x * Complex.normSq (fhat x) := by
      intro x
      rw [Complex.mul_conj, hlam_eq x]
      norm_cast
      ring
    simp_rw [hre] at this
    exact this
  have h0_normSq : Complex.normSq (fhat 0) = (∑ v : Fin K → F, f v) ^ 2 := by
    have hf0 : fhat 0 = ((∑ v : Fin K → F, f v : ℝ) : ℂ) := by
      simp [fhat, χ, hψ0]
    rw [hf0, Complex.normSq_ofReal, sq]
  have hlam0 : lam_r 0 = (Q - 1) * (R : ℝ) := by
    have hw0 : w 0 = 0 := by simp [w]
    simp [lam_r, hw0]
  have hlam_le : ∀ x ∈ Finset.univ.erase (0 : Fin K → F),
      lam_r x ≤ (Q - 1) * (R : ℝ) - Q * (d : ℝ) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hwx : (d : ℝ) ≤ (w x : ℝ) := by exact_mod_cast hmin x hx0
    have hQ0 : (0 : ℝ) ≤ Q := by positivity
    simp only [lam_r]
    nlinarith
  have hsplit_q : Q ^ K * quad =
      lam_r 0 * Complex.normSq (fhat 0) +
        ∑ x ∈ Finset.univ.erase (0 : Fin K → F), lam_r x * Complex.normSq (fhat x) := by
    rw [← hquad, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K → F))]
  have hsplit_p : Q ^ K * ∑ v : Fin K → F, (f v) ^ 2 =
      Complex.normSq (fhat 0) +
        ∑ x ∈ Finset.univ.erase (0 : Fin K → F), Complex.normSq (fhat x) := by
    rw [← hparseval, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K → F))]
  have hsum_le : ∑ x ∈ Finset.univ.erase (0 : Fin K → F), lam_r x * Complex.normSq (fhat x) ≤
      ((Q - 1) * (R : ℝ) - Q * (d : ℝ)) *
        ∑ x ∈ Finset.univ.erase (0 : Fin K → F), Complex.normSq (fhat x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (hlam_le x hx) (Complex.normSq_nonneg _)
  rw [hlam0, h0_normSq] at hsplit_q
  rw [h0_normSq] at hsplit_p
  have hlhs_eq : Q ^ K * (quad - ((Q - 1) * (R : ℝ) - Q * (d : ℝ)) * ∑ v : Fin K → F, (f v) ^ 2) =
      Q ^ K * quad - ((Q - 1) * (R : ℝ) - Q * (d : ℝ)) * (Q ^ K * ∑ v : Fin K → F, (f v) ^ 2) := by
    ring
  rw [hlhs_eq, hsplit_q, hsplit_p]
  have hdiff : ((Q - 1) * (R : ℝ) * (∑ v : Fin K → F, f v) ^ 2 +
      ((Q - 1) * (R : ℝ) - Q * (d : ℝ)) * ∑ x ∈ Finset.univ.erase (0 : Fin K → F), Complex.normSq (fhat x)) -
      ((Q - 1) * (R : ℝ) - Q * (d : ℝ)) * ((∑ v : Fin K → F, f v) ^ 2 +
        ∑ x ∈ Finset.univ.erase (0 : Fin K → F), Complex.normSq (fhat x)) =
      Q * (d : ℝ) * (∑ v : Fin K → F, f v) ^ 2 := by
    ring
  linarith

private def hamWt {F : Type} [DecidableEq F] [Zero F] {R : ℕ} (y : Fin R → F) : ℕ :=
  (Finset.univ.filter (fun l : Fin R => y l ≠ 0)).card

private def addCoord {F : Type} {R : ℕ} [Add F] (y : Fin R → F) (l : Fin R) (α : F) : Fin R → F :=
  Function.update y l (y l + α)

private lemma card_hamSphere (F : Type) [Fintype F] [DecidableEq F] [Zero F] (R j : ℕ) :
    (Finset.univ.filter (fun y : Fin R → F => hamWt y = j)).card =
      R.choose j * (Fintype.card F - 1) ^ j := by
  classical
  let supp : (Fin R → F) → Finset (Fin R) := fun y => Finset.univ.filter (fun l => y l ≠ 0)
  have hpart : Finset.univ.filter (fun y : Fin R → F => hamWt y = j) =
      (Finset.powersetCard j (Finset.univ : Finset (Fin R))).biUnion
        (fun A => Finset.univ.filter (fun y : Fin R → F => supp y = A)) := by
    ext y
    constructor
    · intro hy
      have hcard : (supp y).card = j := (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨supp y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · intro hy
      rcases Finset.mem_biUnion.mp hy with ⟨A, hA, hyA⟩
      have hsupp : supp y = A := (Finset.mem_filter.mp hyA).2
      have hAcard : A.card = j := (Finset.mem_powersetCard.mp hA).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (supp y).card = j; rw [hsupp, hAcard]⟩
  rw [hpart, Finset.card_biUnion]
  · have hfiber : ∀ A ∈ Finset.powersetCard j (Finset.univ : Finset (Fin R)),
        (Finset.univ.filter (fun y : Fin R → F => supp y = A)).card = (Fintype.card F - 1) ^ j := by
      intro A hA
      have hAcard : A.card = j := (Finset.mem_powersetCard.mp hA).2
      let e : {y : Fin R → F // supp y = A} ≃ (A → {a : F // a ≠ 0}) :=
        { toFun := fun ⟨y, hy⟩ ⟨l, hl⟩ =>
            ⟨y l, by
              have : l ∈ supp y := by rw [hy]; exact hl
              exact (Finset.mem_filter.mp this).2⟩
          invFun := fun g =>
            ⟨fun l => if h : l ∈ A then (g ⟨l, h⟩).1 else 0, by
              ext l
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs with h
              · exact iff_of_true (g ⟨l, h⟩).2 h
              · exact iff_of_false (by simp) h⟩
          left_inv := fun ⟨y, hy⟩ => by
            ext l
            by_cases hl : l ∈ A
            · simp [hl]
            · simp [hl]
              have hnot : l ∉ supp y := by rw [hy]; exact hl
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              exact hnot.symm
          right_inv := fun g => by
            ext ⟨l, hl⟩
            simp [hl] }
      have hcard1 : (Finset.univ.filter (fun y : Fin R → F => supp y = A)).card =
          Fintype.card {y : Fin R → F // supp y = A} := by
        rw [Fintype.card_subtype]
      rw [hcard1, Fintype.card_congr e, Fintype.card_pi]
      simp only [Fintype.card_subtype_compl, Fintype.card_unique, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, hAcard]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro A _ B _ hAB
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hyA hyB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyA hyB
    exact hAB (hyA.symm.trans hyB)

private lemma annulus_quad_lb_with_same
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (R t0 t : ℕ) (ht0 : t0 < t) (htR : t ≤ R) :
    let Q := Fintype.card F
    let S : ℕ → Finset (Fin R → F) := fun j => Finset.univ.filter (fun y => hamWt y = j)
    let h : (Fin R → F) → ℝ := fun y =>
      if t0 ≤ hamWt y ∧ hamWt y ≤ t then 1 / Real.sqrt ((S (hamWt y)).card : ℝ) else 0
    ((t - t0 + 1 : ℕ) : ℝ) * ((t0 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) +
      2 * ((t - t0 : ℕ) : ℝ) * Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) ≤
      ∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), h y * h (addCoord y l α) := by
  intro Q S h
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hScard : ∀ j, (S j).card = R.choose j * (Q - 1) ^ j := fun j => card_hamSphere F R j
  have hScard_pos : ∀ j, j ≤ t → 0 < (S j).card := by
    intro j hj
    rw [hScard]
    exact Nat.mul_pos (Nat.choose_pos (le_trans hj htR)) (pow_pos (by omega) j)
  have hh_nonneg : ∀ y, 0 ≤ h y := by
    intro y; simp only [h]; split_ifs
    · positivity
    · exact le_rfl
  have hwt_add_zero : ∀ (y : Fin R → F) (l : Fin R) (α : F),
      y l = 0 → α ≠ 0 → hamWt (addCoord y l α) = hamWt y + 1 := by
    intro y l α hyl hα
    simp only [hamWt]
    have hset : Finset.univ.filter (fun l_1 : Fin R => addCoord y l α l_1 ≠ 0) =
        insert l (Finset.univ.filter (fun l_1 : Fin R => y l_1 ≠ 0)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hm : m = l
      · subst hm; simp [addCoord, hyl, hα]
      · simp [addCoord, hm]
    have hnotmem : l ∉ Finset.univ.filter (fun l_1 : Fin R => y l_1 ≠ 0) := by simp [hyl]
    rw [hset, Finset.card_insert_of_notMem hnotmem]
  have hwt_add_same : ∀ (y : Fin R → F) (l : Fin R) (α : F),
      y l ≠ 0 → α ≠ -y l → hamWt (addCoord y l α) = hamWt y := by
    intro y l α hyl hα
    have hsum_ne : y l + α ≠ 0 := by
      intro hc; apply hα; linear_combination hc
    simp only [hamWt]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm : m = l
    · subst hm; simp [addCoord, hyl, hsum_ne]
    · simp [addCoord, hm]
  let upTerm : (Fin R → F) → Fin R → F → ℝ := fun y l α =>
    if y l = 0 then h y * h (addCoord y l α) else 0
  let dnTerm : (Fin R → F) → Fin R → F → ℝ := fun y l α =>
    if y l ≠ 0 ∧ α = -y l then h y * h (addCoord y l α) else 0
  let sameTerm : (Fin R → F) → Fin R → F → ℝ := fun y l α =>
    if y l ≠ 0 ∧ α ≠ -y l then h y * h (addCoord y l α) else 0
  have hsum_eq :
      (∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α) +
      ((∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α) +
       (∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), dnTerm y l α)) =
      ∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), h y * h (addCoord y l α) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [upTerm, dnTerm, sameTerm]
    by_cases hyl : y l = 0
    · simp [hyl]
    · by_cases hα : α = -y l
      · simp [hyl, hα]
      · simp [hyl, hα]
  have hsame_lb :
      ((t - t0 + 1 : ℕ) : ℝ) * ((t0 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) ≤
      ∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α := by
    have hterm_nn : ∀ y : Fin R → F,
        0 ≤ ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α :=
      fun y => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun α _ => by
        simp only [sameTerm]; split_ifs
        · exact mul_nonneg (hh_nonneg _) (hh_nonneg _)
        · exact le_rfl
    have hsub : ∑ j ∈ Finset.Icc t0 t,
          ∑ y ∈ S j, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α ≤
        ∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α := by
      rw [← Finset.sum_biUnion]
      · exact Finset.sum_le_univ_sum_of_nonneg hterm_nn
      · intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        exact hne (hy1.symm.trans hy2)
    have hper_j : ∀ j ∈ Finset.Icc t0 t,
        ((t0 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) ≤
          ∑ y ∈ S j, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α := by
      intro j hj
      have hj1 : t0 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj2 : j ≤ t := (Finset.mem_Icc.mp hj).2
      have hpos_j : (0 : ℝ) < ((S j).card : ℝ) := by exact_mod_cast hScard_pos j hj2
      have hper_y : ∀ y ∈ S j,
          ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α =
            ((j : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) / ((S j).card : ℝ) := by
        intro y hy
        have hwy : hamWt y = j := (Finset.mem_filter.mp hy).2
        have hinner : ∀ l : Fin R,
            ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α =
              if y l ≠ 0 then ((Q - 2 : ℕ) : ℝ) / ((S j).card : ℝ) else 0 := by
          intro l
          by_cases hyl : y l ≠ 0
          · rw [ite_eq_left_iff.mpr (fun hc => absurd hyl hc)]
            have hneg_mem : -y l ∈ (Finset.univ.erase (0 : F)) := by
              simp [neg_ne_zero.mpr hyl]
            rw [← Finset.add_sum_erase _ _ hneg_mem]
            have hzero_neg : sameTerm y l (-y l) = 0 := by simp [sameTerm]
            rw [hzero_neg, zero_add]
            have hcongr : ∀ α ∈ (Finset.univ.erase (0 : F)).erase (-y l),
                sameTerm y l α = 1 / ((S j).card : ℝ) := by
              intro α hα
              have hα_neg : α ≠ -y l := (Finset.mem_erase.mp hα).1
              have hwt_eq : hamWt (addCoord y l α) = j := by
                rw [hwt_add_same y l α hyl hα_neg, hwy]
              have hc : t0 ≤ j ∧ j ≤ t := ⟨hj1, hj2⟩
              dsimp only [sameTerm]
              rw [ite_eq_left_iff.mpr (fun hnc => absurd ⟨hyl, hα_neg⟩ hnc)]
              dsimp only [h]
              rw [hwy, hwt_eq, ite_eq_left_iff.mpr (fun hnc => absurd hc hnc), one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hpos_j)]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
            have hcard_er : ((Finset.univ.erase (0 : F)).erase (-y l)).card = Q - 2 := by
              rw [Finset.card_erase_of_mem hneg_mem,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
              omega
            rw [hcard_er]
            ring
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hyl)]
            apply Finset.sum_eq_zero
            intro α _
            dsimp only [sameTerm]
            rw [ite_eq_right_iff.mpr (fun hpair => absurd hpair.1 hyl)]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        have hnz : (Finset.univ.filter (fun l : Fin R => y l ≠ 0)).card = j := hwy
        rw [hnz]
        ring
      rw [Finset.sum_congr rfl hper_y, Finset.sum_const, nsmul_eq_mul]
      have hdiv : ((S j).card : ℝ) * (((j : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) / ((S j).card : ℝ)) =
          ((j : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hpos_j]
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj1) (Nat.cast_nonneg _)
    calc ((t - t0 + 1 : ℕ) : ℝ) * ((t0 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ)
        = ((t - t0 + 1 : ℕ) : ℝ) * (((t0 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ)) := by ring
      _ = ∑ _j ∈ Finset.Icc t0 t, ((t0 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1; exact_mod_cast (show t - t0 + 1 = t + 1 - t0 by omega)
      _ ≤ ∑ j ∈ Finset.Icc t0 t, ∑ y ∈ S j, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α :=
          Finset.sum_le_sum hper_j
      _ ≤ _ := hsub
  have hup_eq_dn :
      (∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α) =
      (∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), dnTerm y l α) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_bij (fun α _ => -α) ?_ ?_ ?_ ?_
    · intro α hα; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hα ⊢; exact neg_ne_zero.mpr hα
    · intro a _ b _ h; exact neg_injective h
    · intro β hβ; exact ⟨-β, by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hβ ⊢; exact neg_ne_zero.mpr hβ, neg_neg β⟩
    · intro α hα
      have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
      refine Finset.sum_bij (fun y _ => addCoord y l α) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y1 _ y2 _ heq
        funext m
        by_cases hm : m = l
        · subst hm
          have := congrFun heq m
          simp only [addCoord, Function.update_self] at this
          exact add_right_cancel this
        · have := congrFun heq m
          simp only [addCoord, Function.update_of_ne hm] at this
          exact this
      · intro y' _
        refine ⟨addCoord y' l (-α), Finset.mem_univ _, ?_⟩
        funext m
        by_cases hm : m = l
        · subst hm; simp [addCoord]
        · simp [addCoord, Function.update_of_ne hm]
      · intro y _
        have hinv : addCoord (addCoord y l α) l (-α) = y := by
          funext m
          by_cases hm : m = l
          · subst hm; simp [addCoord]
          · simp [addCoord, Function.update_of_ne hm]
        simp only [upTerm, dnTerm]
        by_cases hyl : y l = 0
        · have h1 : addCoord y l α l = α := by simp [addCoord, hyl]
          rw [ite_eq_left_iff.mpr (fun hc => absurd hyl hc),
            ite_eq_left_iff.mpr (fun hc => absurd ⟨by rw [h1]; exact hα0, by rw [h1]⟩ hc),
            hinv, mul_comm]
        · have h1 : addCoord y l α l = y l + α := by simp [addCoord]
          have hne : -α ≠ -(addCoord y l α l) := by
            rw [h1]; intro heq; apply hyl
            have : α = y l + α := neg_injective heq
            linear_combination -this
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hyl),
            ite_eq_right_iff.mpr (fun hc => absurd hc.2 hne)]
  have hup_lb :
      ((t - t0 : ℕ) : ℝ) * Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) ≤
      ∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α := by
    have hterm_nn : ∀ y : Fin R → F,
        0 ≤ ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α :=
      fun y => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun α _ => by
        simp only [upTerm]; split_ifs
        · exact mul_nonneg (hh_nonneg _) (hh_nonneg _)
        · exact le_rfl
    have hsub : ∑ j ∈ Finset.Ico t0 t,
          ∑ y ∈ S j, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α ≤
        ∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α := by
      rw [← Finset.sum_biUnion]
      · exact Finset.sum_le_univ_sum_of_nonneg hterm_nn
      · intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        exact hne (hy1.symm.trans hy2)
    have hper_j : ∀ j ∈ Finset.Ico t0 t,
        Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) ≤
          ∑ y ∈ S j, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α := by
      intro j hj
      have hj1 : t0 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj2 : j < t := (Finset.mem_Ico.mp hj).2
      have hpos_j : (0 : ℝ) < ((S j).card : ℝ) := by exact_mod_cast hScard_pos j (le_of_lt hj2)
      have hpos_j1 : (0 : ℝ) < ((S (j + 1)).card : ℝ) := by exact_mod_cast hScard_pos (j + 1) hj2
      have hper_y : ∀ y ∈ S j,
          ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α =
            ((R - j : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ) /
              (Real.sqrt ((S j).card : ℝ) * Real.sqrt ((S (j + 1)).card : ℝ)) := by
        intro y hy
        have hwy : hamWt y = j := (Finset.mem_filter.mp hy).2
        have hzero_card : (Finset.univ.filter (fun l : Fin R => y l = 0)).card = R - j := by
          have hc := card_filter_add_not (Finset.univ : Finset (Fin R)) (fun l : Fin R => y l = 0)
          have hne_eq : (Finset.univ.filter (fun l : Fin R => ¬ y l = 0)).card = j := hwy
          rw [hne_eq, Finset.card_univ, Fintype.card_fin] at hc
          omega
        have hinner : ∀ l : Fin R,
            ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α =
              if y l = 0 then ((Q - 1 : ℕ) : ℝ) / (Real.sqrt ((S j).card : ℝ) * Real.sqrt ((S (j + 1)).card : ℝ)) else 0 := by
          intro l
          by_cases hyl : y l = 0
          · rw [ite_eq_left_iff.mpr (fun hc => absurd hyl hc)]
            have hcongr : ∀ α ∈ Finset.univ.erase (0 : F),
                upTerm y l α = 1 / (Real.sqrt ((S j).card : ℝ) * Real.sqrt ((S (j + 1)).card : ℝ)) := by
              intro α hα
              have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
              have hwt1 : hamWt (addCoord y l α) = j + 1 := by
                rw [hwt_add_zero y l α hyl hα0, hwy]
              simp only [upTerm, hyl, ↓reduceIte, h, hwy, hwt1]
              have hc1 : t0 ≤ j ∧ j ≤ t := ⟨hj1, le_of_lt hj2⟩
              have hc2 : t0 ≤ j + 1 ∧ j + 1 ≤ t := ⟨by omega, hj2⟩
              rw [ite_eq_left_iff.mpr (fun hc => absurd hc1 hc),
                ite_eq_left_iff.mpr (fun hc => absurd hc2 hc)]
              ring
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
            have herase : (Finset.univ.erase (0 : F)).card = Q - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            rw [herase]
            ring
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hyl)]
            apply Finset.sum_eq_zero
            intro α _; simp [upTerm, hyl]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hzero_card]
        ring
      rw [Finset.sum_congr rfl hper_y, Finset.sum_const, nsmul_eq_mul]
      have hratio_nat : (S (j + 1)).card * (j + 1) = (S j).card * (R - j) * (Q - 1) := by
        rw [hScard (j + 1), hScard j, pow_succ]
        have hch : R.choose (j + 1) * (j + 1) = R.choose j * (R - j) := by
          have := Nat.choose_succ_right_eq R j; linarith
        calc R.choose (j + 1) * ((Q - 1) ^ j * (Q - 1)) * (j + 1)
            = (R.choose (j + 1) * (j + 1)) * (Q - 1) ^ j * (Q - 1) := by ring
          _ = (R.choose j * (R - j)) * (Q - 1) ^ j * (Q - 1) := by rw [hch]
          _ = R.choose j * (Q - 1) ^ j * (R - j) * (Q - 1) := by ring
      have hratio : ((S (j + 1)).card : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((S j).card : ℝ) * ((R - j : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ) := by
        exact_mod_cast hratio_nat
      have hval_eq :
          ((S j).card : ℝ) * (((R - j : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ) /
            (Real.sqrt ((S j).card : ℝ) * Real.sqrt ((S (j + 1)).card : ℝ))) =
          Real.sqrt (((j + 1 : ℕ) : ℝ) * ((R - j : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) := by
        have hlhs_nn : 0 ≤ ((S j).card : ℝ) * (((R - j : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ) /
            (Real.sqrt ((S j).card : ℝ) * Real.sqrt ((S (j + 1)).card : ℝ))) := by positivity
        have hsq_eq :
            (((S j).card : ℝ) * (((R - j : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ) /
              (Real.sqrt ((S j).card : ℝ) * Real.sqrt ((S (j + 1)).card : ℝ)))) ^ 2 =
            ((j + 1 : ℕ) : ℝ) * ((R - j : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ) := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos_j), Real.sq_sqrt (le_of_lt hpos_j1)]
          field_simp [ne_of_gt hpos_j, ne_of_gt hpos_j1]
          linear_combination -(((R - j : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) * hratio
        rw [← Real.sqrt_sq hlhs_nn, hsq_eq]
      rw [hval_eq]
      apply Real.sqrt_le_sqrt
      have h1 : ((t0 + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show t0 + 1 ≤ j + 1 by omega)
      have h2 : ((R - t : ℕ) : ℝ) ≤ ((R - j : ℕ) : ℝ) := by exact_mod_cast (show R - t ≤ R - j by omega)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    calc ((t - t0 : ℕ) : ℝ) * Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ))
        = ∑ _j ∈ Finset.Ico t0 t, Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico t0 t, ∑ y ∈ S j, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), upTerm y l α :=
          Finset.sum_le_sum hper_j
      _ ≤ _ := hsub
  linarith


private lemma gf27_annulus_spectral_master
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 27)
    (n R d t0 t : Nat) (G : Fin R → Fin n → F)
    (hmin : ∀ x : Fin n → F, (∃ i : Fin n, x i ≠ 0) →
      d ≤ Finset.card (Finset.filter (fun l : Fin R ↦
        Finset.sum (Finset.univ : Finset (Fin n)) (fun i ↦ G l i * x i) ≠ 0)
        (Finset.univ : Finset (Fin R))))
    (ht0_lt : t0 < t) (h2t : 2 * t ≤ R) :
    ∃ quad_f : ℝ,
      ((t - t0 + 1 : ℕ) : ℝ) * ((t0 : ℕ) : ℝ) * ((27 - 2 : ℕ) : ℝ) +
        2 * ((t - t0 : ℕ) : ℝ) *
          Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((27 - 1 : ℕ) : ℝ)) ≤ quad_f ∧
      (27 : ℝ) ^ n * (quad_f - ((27 - 1 : ℝ) * (R : ℝ) - (27 : ℝ) * (d : ℝ)) *
          ((t - t0 + 1 : ℕ) : ℝ)) ≤
        (27 : ℝ) * (d : ℝ) * (((Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t)).card : ℝ) *
          ((t - t0 + 1 : ℕ) : ℝ)) := by
  classical
  have ht_le_R : t ≤ R := by omega
  let S : ℕ → Finset (Fin R → F) := fun j => Finset.univ.filter (fun y => hamWt y = j)
  have hScard_pos : ∀ j, j ≤ t → 0 < (S j).card := by
    intro j hj
    rw [card_hamSphere F R j, hF]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  let h : (Fin R → F) → ℝ := fun y =>
    if t0 ≤ hamWt y ∧ hamWt y ≤ t then 1 / Real.sqrt ((S (hamWt y)).card : ℝ) else 0
  have hh_nn : ∀ y, 0 ≤ h y := by
    intro y; simp only [h]; split_ifs <;> positivity
  let π : (Fin R → F) → (Fin n → F) := fun y i => ∑ l : Fin R, y l * G l i
  let f : (Fin n → F) → ℝ := fun v =>
    Real.sqrt (∑ y ∈ Finset.univ.filter (fun y => π y = v), (h y) ^ 2)
  have hf_sq : ∀ v, (f v) ^ 2 = ∑ y ∈ Finset.univ.filter (fun y => π y = v), (h y) ^ 2 := by
    intro v; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf_l2 : ∑ v : Fin n → F, (f v) ^ 2 = ((t - t0 + 1 : ℕ) : ℝ) := by
    simp_rw [hf_sq]
    have hpart : ∑ v : Fin n → F, ∑ y ∈ Finset.univ.filter (fun y => π y = v), (h y) ^ 2 =
        ∑ y : Fin R → F, (h y) ^ 2 := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := π) (fun _ _ => Finset.mem_univ _) (fun y => (h y) ^ 2))
    rw [hpart]
    have hsplit : ∑ y : Fin R → F, (h y) ^ 2 = ∑ j ∈ Finset.Icc t0 t, ∑ y ∈ S j, (h y) ^ 2 := by
      have hdisj : Set.PairwiseDisjoint (Finset.Icc t0 t : Set ℕ) S := by
        intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        exact hne (hy1.symm.trans hy2)
      rw [← Finset.sum_biUnion hdisj]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hnot
      have hcond : ¬ (t0 ≤ hamWt y ∧ hamWt y ≤ t) := by
        intro hc
        apply hnot
        rw [Finset.mem_biUnion]
        exact ⟨hamWt y, Finset.mem_Icc.mpr hc, by simp [S]⟩
      simp [h, hcond]
    rw [hsplit]
    have hper : ∀ j ∈ Finset.Icc t0 t, ∑ y ∈ S j, (h y) ^ 2 = 1 := by
      intro j hj
      have hc : t0 ≤ j ∧ j ≤ t := Finset.mem_Icc.mp hj
      have hpos : (0 : ℝ) < ((S j).card : ℝ) := by exact_mod_cast hScard_pos j hc.2
      have hcongr : ∀ y ∈ S j, (h y) ^ 2 = 1 / ((S j).card : ℝ) := by
        intro y hy
        have hwy : hamWt y = j := (Finset.mem_filter.mp hy).2
        simp only [h, hwy, hc, and_self, ↓reduceIte, one_div, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      field_simp [ne_of_gt hpos]
    rw [Finset.sum_congr rfl hper, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have : t + 1 - t0 = t - t0 + 1 := by omega
    rw [this]
  let B_Ham : Finset (Fin R → F) := Finset.univ.filter (fun y => hamWt y ≤ t)
  let suppV : Finset (Fin n → F) := B_Ham.image π
  have hsupp_zero : ∀ v, v ∉ suppV → f v = 0 := by
    intro v hv
    simp only [f]
    have hsum0 : ∑ y ∈ Finset.univ.filter (fun y => π y = v), (h y) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hπy : π y = v := (Finset.mem_filter.mp hy).2
      have hy_notB : y ∉ B_Ham := fun hB => hv (Finset.mem_image.mpr ⟨y, hB, hπy⟩)
      have hgt : t < hamWt y := by
        simp only [B_Ham, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy_notB
        exact hy_notB
      have hcond : ¬ (t0 ≤ hamWt y ∧ hamWt y ≤ t) := by omega
      simp [h, hcond]
    rw [hsum0, Real.sqrt_zero]
  have hf_l1_sq : (∑ v : Fin n → F, f v) ^ 2 ≤ (B_Ham.card : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) := by
    have hsum_supp : ∑ v : Fin n → F, f v = ∑ v ∈ suppV, f v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv; exact hsupp_zero v hv
    rw [hsum_supp]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq suppV (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_le : ∑ v ∈ suppV, (f v) ^ 2 ≤ ∑ v : Fin n → F, (f v) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
    rw [hf_l2] at hsq_le
    have hcard_le : (suppV.card : ℝ) ≤ (B_Ham.card : ℝ) := by exact_mod_cast Finset.card_image_le
    calc (∑ v ∈ suppV, f v) ^ 2
        ≤ (suppV.card : ℝ) * ∑ v ∈ suppV, (f v) ^ 2 := hcs
      _ ≤ (B_Ham.card : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) :=
          mul_le_mul hcard_le hsq_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hπ_addCoord : ∀ (y : Fin R → F) (l : Fin R) (α : F),
      π (addCoord y l α) = fun i => π y i + α * G l i := by
    intro y l α
    funext i
    simp only [π, addCoord]
    rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun m => Function.update y l (y l + α) m * G m i) (Finset.mem_univ l),
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun m => y m * G m i) (Finset.mem_univ l)]
    have hrest : ∑ m ∈ Finset.univ.erase l, Function.update y l (y l + α) m * G m i =
        ∑ m ∈ Finset.univ.erase l, y m * G m i :=
      Finset.sum_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
    rw [hrest, Function.update_self]
    ring
  let quad_f : ℝ := ∑ v : Fin n → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F),
    f v * f (fun i => v i + α * G l i)
  let quad_h : ℝ := ∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F),
    h y * h (addCoord y l α)
  have hquad_ge : quad_h ≤ quad_f := by
    have hstep : ∀ (v : Fin n → F) (l : Fin R) (α : F),
        ∑ y ∈ Finset.univ.filter (fun y => π y = v), h y * h (addCoord y l α) ≤
          f v * f (fun i => v i + α * G l i) := by
      intro v l α
      let A := Finset.univ.filter (fun y : Fin R → F => π y = v)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq A h (fun y => h (addCoord y l α))
      have hbij : ∑ y ∈ A, (h (addCoord y l α)) ^ 2 =
          ∑ y' ∈ Finset.univ.filter (fun y' : Fin R → F => π y' = fun i => v i + α * G l i), (h y') ^ 2 := by
        refine Finset.sum_bij (fun y _ => addCoord y l α) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [hπ_addCoord, hy]
        · intro y1 _ y2 _ heq
          funext m
          by_cases hm : m = l
          · subst hm
            have := congrFun heq m
            simp only [addCoord, Function.update_self] at this
            exact add_right_cancel this
          · have := congrFun heq m
            simp only [addCoord, Function.update_of_ne hm] at this
            exact this
        · intro y' hy'
          refine ⟨addCoord y' l (-α), ?_, ?_⟩
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
            rw [hπ_addCoord, hy']
            funext i; ring
          · funext m
            by_cases hm : m = l
            · subst hm; simp [addCoord]
            · simp [addCoord, Function.update_of_ne hm]
        · intro _ _; rfl
      rw [hbij] at hcs
      have hsq_le : (∑ y ∈ A, h y * h (addCoord y l α)) ^ 2 ≤
          (f v * f (fun i => v i + α * G l i)) ^ 2 := by
        rw [mul_pow, hf_sq, hf_sq]; exact hcs
      have hnn1 : 0 ≤ ∑ y ∈ A, h y * h (addCoord y l α) :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hh_nn y) (hh_nn _)
      have hnn2 : 0 ≤ f v * f (fun i => v i + α * G l i) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((∑ y ∈ A, h y * h (addCoord y l α)) - f v * f (fun i => v i + α * G l i))]
    have hfiber : quad_h = ∑ v : Fin n → F, ∑ y ∈ Finset.univ.filter (fun y => π y = v),
        ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), h y * h (addCoord y l α) :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := π) (fun _ _ => Finset.mem_univ _)
        (fun y => ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), h y * h (addCoord y l α))).symm
    rw [hfiber]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun α _ => hstep v l α
  have hquad_h_lb := annulus_quad_lb_with_same F R t0 t ht0_lt ht_le_R
  rw [hF] at hquad_h_lb
  have hmin' : ∀ x : Fin n → F, x ≠ 0 →
      d ≤ (Finset.univ.filter (fun l : Fin R => (∑ i : Fin n, G l i * x i) ≠ 0)).card := by
    intro x hx
    apply hmin x
    by_contra h
    push Not at h
    exact hx (funext h)
  have hspec0 := cayley_spectral_bound F n R d G hmin' f
  rw [hF, hf_l2] at hspec0
  have hspec : (27 : ℝ) ^ n * (quad_f - ((27 - 1 : ℝ) * (R : ℝ) - (27 : ℝ) * (d : ℝ)) *
      ((t - t0 + 1 : ℕ) : ℝ)) ≤
      (27 : ℝ) * (d : ℝ) * ((B_Ham.card : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) :=
    le_trans hspec0 (mul_le_mul_of_nonneg_left hf_l1_sq (by positivity))
  exact ⟨quad_f, le_trans hquad_h_lb hquad_ge, hspec⟩

private lemma choose_binom_ub_gen (R t p_num p_den : ℕ)
    (hp_pos : 0 < p_num) (hp_lt : p_num < p_den) (ht : t ≤ R) :
    ((R.choose t : ℕ) : ℝ) * ((p_num : ℝ) / (p_den : ℝ)) ^ t *
        (((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) ^ (R - t) ≤ 1 := by
  have hden_pos : (0 : ℝ) < (p_den : ℝ) := by exact_mod_cast (by omega : 0 < p_den)
  have hsum_one : ((p_num : ℝ) / (p_den : ℝ) + ((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) ^ R = 1 := by
    have hadd : (p_num : ℝ) + ((p_den - p_num : ℕ) : ℝ) = (p_den : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le (le_of_lt hp_lt))
    have h1 : (p_num : ℝ) / (p_den : ℝ) + ((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ) = 1 := by
      rw [← add_div, hadd, div_self (ne_of_gt hden_pos)]
    rw [h1, one_pow]
  rw [← hsum_one, add_pow]
  have hmem : t ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
  have hterm := Finset.single_le_sum (s := Finset.range (R + 1))
    (f := fun k => ((p_num : ℝ) / (p_den : ℝ)) ^ k *
      (((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) ^ (R - k) * ((R.choose k : ℕ) : ℝ))
    (fun k _ => by positivity) hmem
  linarith

private lemma choose_mono_half (R j t : ℕ) (hjt : j ≤ t) (h2t : 2 * t ≤ R) :
    R.choose j ≤ R.choose t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjt
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have hstep : R.choose (j + m) ≤ R.choose (j + m + 1) := by
      have heq := Nat.choose_succ_right_eq R (j + m)
      have hle : (j + m + 1) * R.choose (j + m) ≤ (R - (j + m)) * R.choose (j + m) :=
        Nat.mul_le_mul_right _ (by omega)
      have hle2 : (j + m + 1) * R.choose (j + m) ≤ (j + m + 1) * R.choose (j + m + 1) := by
        rw [mul_comm (j + m + 1) (R.choose (j + m + 1)), heq, mul_comm (R.choose (j + m)) (R - (j + m))]
        exact hle
      exact Nat.le_of_mul_le_mul_left hle2 (Nat.succ_pos _)
    exact le_trans (ih (Nat.le_add_right j m) (by omega)) hstep

private lemma hamBall_card_ub_27_gen
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 27)
    (R t p_num p_den : ℕ)
    (hp_pos : 0 < p_num) (hp_lt : p_num < p_den) (h2t : 2 * t ≤ R) :
    ((Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t)).card : ℝ) ≤
      ((t + 1 : ℕ) : ℝ) *
        (((26 : ℝ) * (p_den : ℝ) / (p_num : ℝ)) ^ t *
          ((p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)) ^ (R - t)) := by
  classical
  have ht_le_R : t ≤ R := by omega
  let S : ℕ → Finset (Fin R → F) := fun j => Finset.univ.filter (fun y => hamWt y = j)
  have hunion : Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t) =
      (Finset.range (t + 1)).biUnion S := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, S]
    constructor
    · intro h; exact ⟨hamWt y, by omega, rfl⟩
    · rintro ⟨j, hj, hwy⟩; omega
  have hcard_le : (Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t)).card ≤
      ∑ j ∈ Finset.range (t + 1), (S j).card := by
    rw [hunion]; exact Finset.card_biUnion_le
  have hmono : ∀ j ∈ Finset.range (t + 1), (S j).card ≤ (S t).card := by
    intro j hj
    have hj_le : j ≤ t := by simp only [Finset.mem_range] at hj; omega
    rw [card_hamSphere F R j, card_hamSphere F R t, hF]
    have hch : R.choose j ≤ R.choose t := choose_mono_half R j t hj_le h2t
    have hpow : (27 - 1) ^ j ≤ (27 - 1) ^ t := Nat.pow_le_pow_right (by omega) hj_le
    exact Nat.mul_le_mul hch hpow
  have hsum_le : ∑ j ∈ Finset.range (t + 1), (S j).card ≤ (t + 1) * (S t).card := by
    calc ∑ j ∈ Finset.range (t + 1), (S j).card
        ≤ ∑ _ ∈ Finset.range (t + 1), (S t).card := Finset.sum_le_sum hmono
      _ = (t + 1) * (S t).card := by simp
  have hSt : (S t).card = R.choose t * 26 ^ t := by
    rw [card_hamSphere F R t, hF]
  have hB_le : ((Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t)).card : ℝ) ≤
      ((t + 1 : ℕ) : ℝ) * (((R.choose t : ℕ) : ℝ) * (26 : ℝ) ^ t) := by
    have hnat : (Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t)).card ≤
        (t + 1) * (R.choose t * 26 ^ t) := by
      rw [← hSt]; exact le_trans hcard_le hsum_le
    exact_mod_cast hnat
  have hp_pos_r : (0 : ℝ) < (p_num : ℝ) := by exact_mod_cast hp_pos
  have hq_pos_r : (0 : ℝ) < ((p_den - p_num : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p_den - p_num)
  have hden_pos_r : (0 : ℝ) < (p_den : ℝ) := by exact_mod_cast (by omega : 0 < p_den)
  have hch_ub := choose_binom_ub_gen R t p_num p_den hp_pos hp_lt ht_le_R
  have hchoose_le : ((R.choose t : ℕ) : ℝ) * (26 : ℝ) ^ t ≤
      ((26 : ℝ) * (p_den : ℝ) / (p_num : ℝ)) ^ t *
        ((p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)) ^ (R - t) := by
    have hmul := mul_le_mul_of_nonneg_right hch_ub (by positivity : (0 : ℝ) ≤
      ((26 : ℝ) * (p_den : ℝ) / (p_num : ℝ)) ^ t *
        ((p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)) ^ (R - t))
    have hlhs : ((R.choose t : ℕ) : ℝ) * ((p_num : ℝ) / (p_den : ℝ)) ^ t *
        (((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) ^ (R - t) *
        (((26 : ℝ) * (p_den : ℝ) / (p_num : ℝ)) ^ t *
          ((p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)) ^ (R - t)) =
        ((R.choose t : ℕ) : ℝ) * (26 : ℝ) ^ t := by
      have h1 : ((p_num : ℝ) / (p_den : ℝ)) ^ t * ((26 : ℝ) * (p_den : ℝ) / (p_num : ℝ)) ^ t =
          (26 : ℝ) ^ t := by
        rw [← mul_pow]
        congr 1
        field_simp [ne_of_gt hp_pos_r, ne_of_gt hden_pos_r]
      have h2 : (((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) ^ (R - t) *
          ((p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)) ^ (R - t) = 1 := by
        rw [← mul_pow]
        have h3 : (((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) *
            ((p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)) = 1 := by
          field_simp [ne_of_gt hq_pos_r, ne_of_gt hden_pos_r]
        rw [h3, one_pow]
      calc ((R.choose t : ℕ) : ℝ) * ((p_num : ℝ) / (p_den : ℝ)) ^ t *
            (((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) ^ (R - t) *
            (((26 : ℝ) * (p_den : ℝ) / (p_num : ℝ)) ^ t *
              ((p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)) ^ (R - t))
          = ((R.choose t : ℕ) : ℝ) *
              (((p_num : ℝ) / (p_den : ℝ)) ^ t * ((26 : ℝ) * (p_den : ℝ) / (p_num : ℝ)) ^ t) *
              ((((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) ^ (R - t) *
                ((p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)) ^ (R - t)) := by ring
        _ = ((R.choose t : ℕ) : ℝ) * (26 : ℝ) ^ t := by rw [h1, h2, mul_one]
    linarith
  exact le_trans hB_le (mul_le_mul_of_nonneg_left hchoose_le (by positivity))

private lemma one_add_inv_2m_pow (m : ℕ) (hm : m ≤ 500000) :
    (1 + (1 : ℝ) / 2000000) ^ m ≤ 1 + (2 * (m : ℝ)) / 2000000 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hk : k ≤ 500000 := by omega
    have hih := ih hk
    have hk_r : (k : ℝ) ≤ 500000 := by exact_mod_cast hk
    have h1 : (1 + (1 : ℝ) / 2000000) ^ (k + 1) =
        (1 + (1 : ℝ) / 2000000) ^ k * (1 + (1 : ℝ) / 2000000) := pow_succ _ _
    rw [h1]
    have h2 : (1 + (1 : ℝ) / 2000000) ^ k * (1 + (1 : ℝ) / 2000000) ≤
        (1 + (2 * (k : ℝ)) / 2000000) * (1 + (1 : ℝ) / 2000000) :=
      mul_le_mul_of_nonneg_right hih (by norm_num)
    push_cast
    nlinarith

private lemma poly_lt_two_pow_gen_aux (N0 E : ℕ) (hN0 : N0 = 2000000) (hE : E ≤ 20000) (m : ℕ) :
    ((200000 : ℝ) * ((N0 + m : ℕ) : ℝ)) ^ E < (2 : ℝ) ^ (N0 + m) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    have h1 : (200000 : ℝ) * (N0 : ℝ) ≤ (2 : ℝ) ^ 39 := by subst hN0; norm_num
    have h2 : ((200000 : ℝ) * (N0 : ℝ)) ^ E ≤ ((2 : ℝ) ^ 39) ^ E :=
      pow_le_pow_left₀ (by positivity) h1 E
    rw [← pow_mul] at h2
    have hlt_exp : 39 * E < N0 := by omega
    have h3 : (2 : ℕ) ^ (39 * E) < (2 : ℕ) ^ N0 := Nat.pow_lt_pow_right (by omega) hlt_exp
    have h3r : (2 : ℝ) ^ (39 * E) < (2 : ℝ) ^ N0 := by exact_mod_cast h3
    exact lt_of_le_of_lt h2 h3r
  | succ m ih =>
    set k : ℕ := N0 + m
    have hk : 2000000 ≤ k := by omega
    have hkr : (2000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hratio : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 + (1 : ℝ) / 2000000 := by
      rw [div_le_iff₀ hkpos]
      push_cast
      linarith
    have hpow_le : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ E ≤ 2 := by
      have h1 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ E ≤ (1 + (1 : ℝ) / 2000000) ^ E :=
        pow_le_pow_left₀ (by positivity) hratio E
      have h2 := one_add_inv_2m_pow E (by omega)
      have hEr : (E : ℝ) ≤ 20000 := by exact_mod_cast hE
      linarith
    have hstep : ((200000 : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ E ≤
        2 * ((200000 : ℝ) * (k : ℝ)) ^ E := by
      have heq : (200000 : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((200000 : ℝ) * (k : ℝ)) := by
        field_simp [ne_of_gt hkpos]
      rw [heq, mul_pow]
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    have hsucc_eq : N0 + (m + 1) = k + 1 := by omega
    rw [hsucc_eq]
    calc ((200000 : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ E
        ≤ 2 * ((200000 : ℝ) * (k : ℝ)) ^ E := hstep
      _ < 2 * (2 : ℝ) ^ k := mul_lt_mul_of_pos_left ih (by norm_num)
      _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma poly_lt_two_pow_gen (E : ℕ) (hE : E ≤ 20000) (n : ℕ) (hn : 2000000 ≤ n) :
    ((200000 : ℝ) * (n : ℝ)) ^ E < (2 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact poly_lt_two_pow_gen_aux 2000000 E rfl hE m

set_option maxHeartbeats 400000 in
private lemma mrrw1_gf27_step_gen
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 27)
    (n R d : ℕ) (G : Fin R → Fin n → F)
    (d_num d_den a_num a_den p_num p_den t0_num s_num w_min : ℕ)
    (hn : 2000000 ≤ n)
    (hd : d_num * n ≤ d_den * d)
    (hmin : ∀ x : Fin n → F, (∃ i : Fin n, x i ≠ 0) →
      d ≤ Finset.card (Finset.filter (fun l : Fin R ↦
        Finset.sum (Finset.univ : Finset (Fin n)) (fun i ↦ G l i * x i) ≠ 0)
        (Finset.univ : Finset (Fin R))))
    (hd_pos : 0 < d_num) (hdd_pos : 0 < d_den) (hd_ge_1 : d_den ≤ d_num)
    (ha_pos : 0 < a_num) (_had_pos : 0 < a_den)
    (ha_ub : a_num ≤ 6 * a_den)
    (hp_pos : 0 < p_num) (h2p_lt : 2 * p_num < p_den)
    (hE_ub : p_den * a_den ≤ 20000)
    (hw_pos : 0 < w_min)
    (hw_bound : ∀ R' : ℕ, 2000000 * d_num / d_den ≤ R' →
      w_min ≤ p_num * R' / p_den - t0_num * R' / 10000)
    (hs_sq : ((s_num : ℝ) / 10000) ^ 2 ≤
      ((t0_num : ℝ) / 10000) * (((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) * 26)
    (hgap_num : (1 : ℝ) / 1000 + (26 : ℝ) - (27 : ℝ) * ((d_num : ℝ) / (d_den : ℝ)) * ((a_den : ℝ) / (a_num : ℝ)) +
        (25 : ℝ) / (2000000 : ℝ) ≤
      (25 : ℝ) * ((t0_num : ℝ) / 10000) +
        2 * ((w_min : ℝ) / ((w_min + 1 : ℕ) : ℝ)) * ((s_num : ℝ) / 10000))
    (hB_pow : (2 : ℝ) * ((((26 : ℝ) * (p_den : ℝ) / (p_num : ℝ)) ^ p_num *
        ((p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)) ^ (p_den - p_num)) ^ a_num) ≤
      (27 : ℝ) ^ (p_den * a_den)) :
    a_num * n ≤ a_den * R := by
  classical
  by_contra hlt
  push Not at hlt
  have hd_le_R : d ≤ R := by
    have hex : ∃ i : Fin n, (fun _ : Fin n => (1 : F)) i ≠ 0 :=
      ⟨⟨0, by omega⟩, one_ne_zero⟩
    have h1 := hmin (fun _ => (1 : F)) hex
    have h2 : (Finset.univ.filter (fun l : Fin R =>
        (∑ i : Fin n, G l i * (1 : F)) ≠ 0)).card ≤ R := by
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin R)).card :=
            Finset.card_filter_le _ _
        _ = R := by simp
    exact le_trans h1 h2
  have hR_ge_d : 2000000 * d_num / d_den ≤ R := by
    have h1 : 2000000 * d_num ≤ d_den * d := by
      calc 2000000 * d_num ≤ n * d_num := Nat.mul_le_mul_right d_num hn
        _ = d_num * n := Nat.mul_comm _ _
        _ ≤ d_den * d := hd
    have h2 : 2000000 * d_num ≤ d_den * R := le_trans h1 (Nat.mul_le_mul_left d_den hd_le_R)
    exact Nat.div_le_of_le_mul h2
  have hR_ge_2m : 2000000 ≤ R := by
    have h1 : d_num * 2000000 ≤ d_den * R := by
      have : d_num * 2000000 ≤ d_num * n := Nat.mul_le_mul_left d_num hn
      exact le_trans this (le_trans hd (Nat.mul_le_mul_left d_den hd_le_R))
    have h2 : d_den * 2000000 ≤ d_num * 2000000 := Nat.mul_le_mul_right 2000000 hd_ge_1
    exact Nat.le_of_mul_le_mul_left (le_trans h2 h1) hdd_pos
  set t : ℕ := p_num * R / p_den
  set t0 : ℕ := t0_num * R / 10000
  set L : ℕ := t - t0 + 1
  have hw_ge : w_min ≤ t - t0 := hw_bound R hR_ge_d
  have ht0_lt : t0 < t := by omega
  have h2t : 2 * t ≤ R := by
    have h1 : p_den * t ≤ p_num * R := Nat.mul_div_le (p_num * R) p_den
    have h2 : 2 * (p_den * t) ≤ 2 * (p_num * R) := Nat.mul_le_mul_left 2 h1
    have h3 : 2 * (p_num * R) ≤ p_den * R := by
      calc 2 * (p_num * R) = (2 * p_num) * R := by ring
        _ ≤ p_den * R := Nat.mul_le_mul_right R (le_of_lt h2p_lt)
    have h4 : p_den * (2 * t) ≤ p_den * R := by linarith
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  obtain ⟨quad_f, hquad_lb, hspec⟩ := gf27_annulus_spectral_master F hF n R d t0 t G hmin ht0_lt h2t
  set B : ℕ := (Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t)).card
  have hB_ub := hamBall_card_ub_27_gen F hF R t p_num p_den hp_pos (by omega) h2t
  have hRr : (2000000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_2m
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hdr_le_Rr : (d : ℝ) ≤ (R : ℝ) := by exact_mod_cast hd_le_R
  have hd_ratio : ((d_num : ℝ) / (d_den : ℝ)) * ((a_den : ℝ) / (a_num : ℝ)) * (R : ℝ) ≤ (d : ℝ) := by
    have hdd_pos_r : (0 : ℝ) < (d_den : ℝ) := by exact_mod_cast hdd_pos
    have ha_pos_r : (0 : ℝ) < (a_num : ℝ) := by exact_mod_cast ha_pos
    have h1 : (d_num : ℝ) * (n : ℝ) ≤ (d_den : ℝ) * (d : ℝ) := by exact_mod_cast hd
    have h2 : (a_den : ℝ) * (R : ℝ) ≤ (a_num : ℝ) * (n : ℝ) := by
      have : a_den * R ≤ a_num * n := le_of_lt hlt
      exact_mod_cast this
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hdd_pos_r ha_pos_r)]
    have h3 : (d_num : ℝ) * ((a_den : ℝ) * (R : ℝ)) ≤ (d_num : ℝ) * ((a_num : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (a_num : ℝ) * ((d_num : ℝ) * (n : ℝ)) ≤ (a_num : ℝ) * ((d_den : ℝ) * (d : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have ht0_lb : ((t0_num : ℝ) / 10000) * (R : ℝ) ≤ ((t0 + 1 : ℕ) : ℝ) := by
    have h1 : t0_num * R ≤ 10000 * (t0 + 1) := by
      have := Nat.lt_div_mul_add (a := t0_num * R) (b := 10000) (by norm_num)
      change t0_num * R < t0 * 10000 + 10000 at this
      omega
    have hr : (t0_num : ℝ) * (R : ℝ) ≤ 10000 * ((t0 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have ht0_lb0 : ((t0_num : ℝ) / 10000) * (R : ℝ) - 1 ≤ (t0 : ℝ) := by
    have h1 : t0_num * R ≤ 10000 * t0 + 10000 := by
      have := Nat.lt_div_mul_add (a := t0_num * R) (b := 10000) (by norm_num)
      change t0_num * R < t0 * 10000 + 10000 at this
      omega
    have hr : (t0_num : ℝ) * (R : ℝ) ≤ 10000 * (t0 : ℝ) + 10000 := by exact_mod_cast h1
    linarith
  have hRmt_lb : (((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) * (R : ℝ) ≤ ((R - t : ℕ) : ℝ) := by
    have h1 : p_den * t ≤ p_num * R := Nat.mul_div_le (p_num * R) p_den
    have ht_le_R : t ≤ R := by omega
    have h2 : (p_den - p_num) * R ≤ p_den * (R - t) := by
      have hsub : p_den * R = p_num * R + (p_den - p_num) * R := by
        rw [← add_mul, Nat.add_sub_of_le (by omega)]
      have hsub2 : p_den * R = p_den * t + p_den * (R - t) := by
        rw [← mul_add, Nat.add_sub_of_le ht_le_R]
      omega
    have hr : ((p_den - p_num : ℕ) : ℝ) * (R : ℝ) ≤ (p_den : ℝ) * ((R - t : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hden_pos_r : (0 : ℝ) < (p_den : ℝ) := by exact_mod_cast (by omega : 0 < p_den)
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos_r]
    linarith
  have hsqrt_lb : ((s_num : ℝ) / 10000) * (R : ℝ) ≤
      Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((27 - 1 : ℕ) : ℝ)) := by
    have hprod : (((s_num : ℝ) / 10000) * (R : ℝ)) ^ 2 ≤
        ((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((27 - 1 : ℕ) : ℝ) := by
      have h26 : ((27 - 1 : ℕ) : ℝ) = 26 := by norm_num
      rw [h26]
      have h1 : (((t0_num : ℝ) / 10000) * (R : ℝ)) *
          ((((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) * (R : ℝ)) ≤
          ((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) :=
        mul_le_mul ht0_lb hRmt_lb (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hs_sq (sq_nonneg (R : ℝ))
      calc (((s_num : ℝ) / 10000) * (R : ℝ)) ^ 2
          = ((s_num : ℝ) / 10000) ^ 2 * (R : ℝ) ^ 2 := by ring
        _ ≤ ((t0_num : ℝ) / 10000) * (((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) * 26 * (R : ℝ) ^ 2 := h2
        _ = ((((t0_num : ℝ) / 10000) * (R : ℝ)) *
              ((((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)) * (R : ℝ))) * 26 := by ring
        _ ≤ (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ)) * 26 :=
            mul_le_mul_of_nonneg_right h1 (by norm_num)
    have hsq := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_sq (by positivity)] at hsq
  have hwL : ((w_min : ℝ) / ((w_min + 1 : ℕ) : ℝ)) * (L : ℝ) ≤ ((t - t0 : ℕ) : ℝ) := by
    have h1 : w_min * L ≤ (w_min + 1) * (t - t0) := by
      calc w_min * L = w_min * (t - t0) + w_min := by dsimp [L]; ring
        _ ≤ w_min * (t - t0) + (t - t0) := Nat.add_le_add_left hw_ge _
        _ = (w_min + 1) * (t - t0) := by ring
    have hr : (w_min : ℝ) * (L : ℝ) ≤ ((w_min + 1 : ℕ) : ℝ) * ((t - t0 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hpos : (0 : ℝ) < ((w_min + 1 : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith
  have hgap : ((1 : ℝ) / 1000) * (R : ℝ) * (L : ℝ) ≤
      quad_f - ((27 - 1 : ℝ) * (R : ℝ) - (27 : ℝ) * (d : ℝ)) * (L : ℝ) := by
    have h25 : ((27 - 2 : ℕ) : ℝ) = 25 := by norm_num
    rw [h25] at hquad_lb
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have hterm1 : (25 : ℝ) * ((t0_num : ℝ) / 10000) * ((R : ℝ) * (L : ℝ)) - 25 * (L : ℝ) ≤
        (L : ℝ) * (t0 : ℝ) * 25 := by
      have h1 : 25 * (((t0_num : ℝ) / 10000) * (R : ℝ) - 1) ≤ (t0 : ℝ) * 25 := by linarith
      calc (25 : ℝ) * ((t0_num : ℝ) / 10000) * ((R : ℝ) * (L : ℝ)) - 25 * (L : ℝ)
          = (L : ℝ) * (25 * (((t0_num : ℝ) / 10000) * (R : ℝ) - 1)) := by ring
        _ ≤ (L : ℝ) * ((t0 : ℝ) * 25) := mul_le_mul_of_nonneg_left h1 hL_nn
        _ = (L : ℝ) * (t0 : ℝ) * 25 := by ring
    have hterm2 : (2 * ((w_min : ℝ) / ((w_min + 1 : ℕ) : ℝ)) * ((s_num : ℝ) / 10000)) * ((R : ℝ) * (L : ℝ)) ≤
        2 * ((t - t0 : ℕ) : ℝ) *
          Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((27 - 1 : ℕ) : ℝ)) := by
      have h1 : (((w_min : ℝ) / ((w_min + 1 : ℕ) : ℝ)) * (L : ℝ)) * (((s_num : ℝ) / 10000) * (R : ℝ)) ≤
          ((t - t0 : ℕ) : ℝ) *
            Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((27 - 1 : ℕ) : ℝ)) :=
        mul_le_mul hwL hsqrt_lb (by positivity) (by positivity)
      linarith
    have hquad_RL :
        ((25 : ℝ) * ((t0_num : ℝ) / 10000) +
          2 * ((w_min : ℝ) / ((w_min + 1 : ℕ) : ℝ)) * ((s_num : ℝ) / 10000)) * ((R : ℝ) * (L : ℝ)) -
          25 * (L : ℝ) ≤ quad_f := by
      have hsum : ((25 : ℝ) * ((t0_num : ℝ) / 10000) +
          2 * ((w_min : ℝ) / ((w_min + 1 : ℕ) : ℝ)) * ((s_num : ℝ) / 10000)) * ((R : ℝ) * (L : ℝ)) -
          25 * (L : ℝ) =
          ((25 : ℝ) * ((t0_num : ℝ) / 10000) * ((R : ℝ) * (L : ℝ)) - 25 * (L : ℝ)) +
          (2 * ((w_min : ℝ) / ((w_min + 1 : ℕ) : ℝ)) * ((s_num : ℝ) / 10000)) * ((R : ℝ) * (L : ℝ)) := by ring
      rw [hsum]
      exact le_trans (add_le_add hterm1 hterm2) hquad_lb
    have h25L : 25 * (L : ℝ) ≤ ((25 : ℝ) / 2000000) * ((R : ℝ) * (L : ℝ)) := by
      have h1 : (25 : ℝ) ≤ ((25 : ℝ) / 2000000) * (R : ℝ) := by linarith
      calc 25 * (L : ℝ) ≤ (((25 : ℝ) / 2000000) * (R : ℝ)) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hL_nn
        _ = ((25 : ℝ) / 2000000) * ((R : ℝ) * (L : ℝ)) := by ring
    have hRL_nn : (0 : ℝ) ≤ (R : ℝ) * (L : ℝ) := by positivity
    have hcoef := mul_le_mul_of_nonneg_right hgap_num hRL_nn
    have hd_L : (27 : ℝ) * (((d_num : ℝ) / (d_den : ℝ)) * ((a_den : ℝ) / (a_num : ℝ)) * (R : ℝ)) * (L : ℝ) ≤
        (27 : ℝ) * (d : ℝ) * (L : ℝ) := by
      have h1 : (27 : ℝ) * (((d_num : ℝ) / (d_den : ℝ)) * ((a_den : ℝ) / (a_num : ℝ)) * (R : ℝ)) ≤
          (27 : ℝ) * (d : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right h1 hL_nn
    nlinarith
  have h27n_le : (27 : ℝ) ^ n ≤ 27000 * (B : ℝ) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have h1 : (27 : ℝ) ^ n * (((1 : ℝ) / 1000) * (R : ℝ) * (L : ℝ)) ≤
        (27 : ℝ) * (d : ℝ) * ((B : ℝ) * (L : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hgap (by positivity)) hspec
    have h2 : (27 : ℝ) * (d : ℝ) * ((B : ℝ) * (L : ℝ)) ≤ (27 : ℝ) * (R : ℝ) * ((B : ℝ) * (L : ℝ)) := by
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) * (L : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdr_le_Rr (by norm_num)) hB_nn
    have h3 : (27 : ℝ) ^ n * (((1 : ℝ) / 1000) * (R : ℝ) * (L : ℝ)) ≤
        (27 : ℝ) * (R : ℝ) * ((B : ℝ) * (L : ℝ)) := le_trans h1 h2
    have hRL_pos : (0 : ℝ) < (R : ℝ) * (L : ℝ) := mul_pos hR_pos hL_pos
    nlinarith
  have hbase_lt : (p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ) ≤ (26 : ℝ) * (p_den : ℝ) / (p_num : ℝ) := by
    have hp_pos_r : (0 : ℝ) < (p_num : ℝ) := by exact_mod_cast hp_pos
    have hq_pos_r : (0 : ℝ) < ((p_den - p_num : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p_den - p_num)
    rw [div_le_div_iff₀ hq_pos_r hp_pos_r]
    have h1 : (p_num : ℝ) ≤ 26 * ((p_den - p_num : ℕ) : ℝ) := by
      have : p_num ≤ 26 * (p_den - p_num) := by omega
      exact_mod_cast this
    calc (p_den : ℝ) * (p_num : ℝ)
        ≤ (p_den : ℝ) * (26 * ((p_den - p_num : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 26 * (p_den : ℝ) * ((p_den - p_num : ℕ) : ℝ) := by ring
  set u : ℝ := (26 : ℝ) * (p_den : ℝ) / (p_num : ℝ)
  set v : ℝ := (p_den : ℝ) / ((p_den - p_num : ℕ) : ℝ)
  have hu_pos : 0 < u := div_pos
    (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < p_den)))
    (by exact_mod_cast hp_pos)
  have hv_pos : 0 < v := div_pos
    (by exact_mod_cast (by omega : 0 < p_den))
    (by exact_mod_cast (by omega : 0 < p_den - p_num))
  have hpt_le : p_den * t ≤ p_num * R := Nat.mul_div_le (p_num * R) p_den
  have hpow_uv : (u ^ t * v ^ (R - t)) ^ p_den ≤ (u ^ p_num * v ^ (p_den - p_num)) ^ R := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
    have hdiff_eq : p_num * R - t * p_den = (R - t) * p_den - (p_den - p_num) * R := by
      have ht_le_R : t ≤ R := by omega
      have h1 : (R - t) * p_den + t * p_den = R * p_den := by
        rw [← add_mul, Nat.sub_add_cancel ht_le_R]
      have h2 : (p_den - p_num) * R + p_num * R = p_den * R := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h3 : R * p_den = p_den * R := Nat.mul_comm R p_den
      omega
    have hle1 : t * p_den ≤ p_num * R := by rw [Nat.mul_comm]; exact hpt_le
    have hle2 : (p_den - p_num) * R ≤ (R - t) * p_den := by
      have ht_le_R : t ≤ R := by omega
      have h1 : (R - t) * p_den + t * p_den = R * p_den := by
        rw [← add_mul, Nat.sub_add_cancel ht_le_R]
      have h2 : (p_den - p_num) * R + p_num * R = p_den * R := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h3 : R * p_den = p_den * R := Nat.mul_comm R p_den
      omega
    set δ : ℕ := p_num * R - t * p_den
    have hv_split : v ^ ((R - t) * p_den) = v ^ ((p_den - p_num) * R) * v ^ δ := by
      rw [← pow_add]
      congr 1; omega
    have hu_split : u ^ (p_num * R) = u ^ (t * p_den) * u ^ δ := by
      rw [← pow_add]
      congr 1; omega
    rw [hv_split, hu_split]
    have hv_le_u : v ^ δ ≤ u ^ δ := pow_le_pow_left₀ (le_of_lt hv_pos) hbase_lt δ
    calc u ^ (t * p_den) * (v ^ ((p_den - p_num) * R) * v ^ δ)
        = (u ^ (t * p_den) * v ^ ((p_den - p_num) * R)) * v ^ δ := by ring
      _ ≤ (u ^ (t * p_den) * v ^ ((p_den - p_num) * R)) * u ^ δ :=
          mul_le_mul_of_nonneg_left hv_le_u (by positivity)
      _ = u ^ (t * p_den) * u ^ δ * v ^ ((p_den - p_num) * R) := by ring
  set M_B : ℝ := u ^ p_num * v ^ (p_den - p_num)
  have hM_B_ge1 : 1 ≤ M_B := by
    have hu1 : 1 ≤ u := by
      have : (p_num : ℝ) ≤ 26 * (p_den : ℝ) := by
        have : p_num ≤ 26 * p_den := by omega
        exact_mod_cast this
      rw [one_le_div (by exact_mod_cast hp_pos)]
      exact this
    have hv1 : 1 ≤ v := by
      have : ((p_den - p_num : ℕ) : ℝ) ≤ (p_den : ℝ) := by exact_mod_cast Nat.sub_le p_den p_num
      rw [one_le_div (by exact_mod_cast (by omega : 0 < p_den - p_num))]
      exact this
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) (one_le_pow₀ hv1)
  have hC_le : 27000 * ((t + 1 : ℕ) : ℝ) ≤ 200000 * (n : ℝ) := by
    have hR_le_6n : R ≤ 6 * n := by
      have h1 : a_den * R < a_num * n := hlt
      have h2 : a_num * n ≤ (6 * a_den) * n := Nat.mul_le_mul_right n ha_ub
      have h3 : a_den * R < a_den * (6 * n) := by linarith
      have h4 : R < 6 * n := Nat.lt_of_mul_lt_mul_left h3
      exact le_of_lt h4
    have ht1 : t + 1 ≤ R := by omega
    have h1 : 27000 * (t + 1) ≤ 200000 * n := by omega
    exact_mod_cast h1
  have h27n_C : (27 : ℝ) ^ n ≤ (200000 * (n : ℝ)) * (u ^ t * v ^ (R - t)) := by
    calc (27 : ℝ) ^ n
        ≤ 27000 * (B : ℝ) := h27n_le
      _ ≤ 27000 * (((t + 1 : ℕ) : ℝ) * (u ^ t * v ^ (R - t))) :=
          mul_le_mul_of_nonneg_left hB_ub (by norm_num)
      _ = (27000 * ((t + 1 : ℕ) : ℝ)) * (u ^ t * v ^ (R - t)) := by ring
      _ ≤ (200000 * (n : ℝ)) * (u ^ t * v ^ (R - t)) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
  have hpow_E := pow_le_pow_left₀ (by positivity) h27n_C (p_den * a_den)
  have hM_step : (u ^ t * v ^ (R - t)) ^ (p_den * a_den) ≤ (M_B ^ a_num) ^ n := by
    calc (u ^ t * v ^ (R - t)) ^ (p_den * a_den)
        = ((u ^ t * v ^ (R - t)) ^ p_den) ^ a_den := pow_mul _ _ _
      _ ≤ (M_B ^ R) ^ a_den := pow_le_pow_left₀ (by positivity) hpow_uv a_den
      _ = M_B ^ (R * a_den) := (pow_mul _ _ _).symm
      _ ≤ M_B ^ (a_num * n) := pow_le_pow_right₀ hM_B_ge1 (by linarith)
      _ = (M_B ^ a_num) ^ n := pow_mul _ _ _
  have h27_lhs : ((27 : ℝ) ^ n) ^ (p_den * a_den) = ((27 : ℝ) ^ (p_den * a_den)) ^ n := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h27_lhs, mul_pow] at hpow_E
  have h1 : ((27 : ℝ) ^ (p_den * a_den)) ^ n ≤
      ((200000 : ℝ) * (n : ℝ)) ^ (p_den * a_den) * (M_B ^ a_num) ^ n :=
    le_trans hpow_E (mul_le_mul_of_nonneg_left hM_step (by positivity))
  have h2 : (2 : ℝ) ^ n * (M_B ^ a_num) ^ n ≤ ((27 : ℝ) ^ (p_den * a_den)) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hB_pow n
  have h3 : (2 : ℝ) ^ n * (M_B ^ a_num) ^ n ≤
      ((200000 : ℝ) * (n : ℝ)) ^ (p_den * a_den) * (M_B ^ a_num) ^ n := le_trans h2 h1
  have hMn_pos : (0 : ℝ) < (M_B ^ a_num) ^ n := by positivity
  have h4 : (2 : ℝ) ^ n ≤ ((200000 : ℝ) * (n : ℝ)) ^ (p_den * a_den) :=
    le_of_mul_le_mul_right h3 hMn_pos
  have h5 := poly_lt_two_pow_gen (p_den * a_den) hE_ub n hn
  linarith

-- Step 1: d >= n -> 401 * n <= 200 * R (p = 21/67, t0 = 3132/10000)
private lemma mrrw1_gf27_step1
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 27)
    (n R : ℕ) (G : Fin R → Fin n → F) (hn : 2000000 ≤ n)
    (hmin : ∀ x : Fin n → F, (∃ i : Fin n, x i ≠ 0) →
      n ≤ Finset.card (Finset.filter (fun l : Fin R ↦
        Finset.sum (Finset.univ : Finset (Fin n)) (fun i ↦ G l i * x i) ≠ 0)
        (Finset.univ : Finset (Fin R)))) :
    401 * n ≤ 200 * R := by
  refine mrrw1_gf27_step_gen F hF n R n G 1 1 401 200 21 67 3132 23644 400 hn (by omega) hmin
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ ?_ ?_ ?_
  · intro R' hR'; omega
  · norm_num
  · norm_num
  · have hB : ((26 : ℝ) * 67 / 21) ^ 21 * ((67 : ℝ) / ((67 - 21 : ℕ) : ℝ)) ^ (67 - 21) ≤
        (15 / 4 : ℝ) * (27 : ℝ) ^ 33 := by norm_num
    have h401 : (((26 : ℝ) * 67 / 21) ^ 21 * ((67 : ℝ) / ((67 - 21 : ℕ) : ℝ)) ^ (67 - 21)) ^ 401 ≤
        ((15 / 4 : ℝ) * (27 : ℝ) ^ 33) ^ 401 := pow_le_pow_left₀ (by positivity) hB 401
    have h20 : (15 / 4 : ℝ) ^ 20 ≤ (11 / 10 : ℝ) * (27 : ℝ) ^ 8 := by norm_num
    have h400 : (15 / 4 : ℝ) ^ 400 ≤ ((11 / 10 : ℝ) * (27 : ℝ) ^ 8) ^ 20 := by
      have : (15 / 4 : ℝ) ^ 400 = ((15 / 4 : ℝ) ^ 20) ^ 20 := by rw [← pow_mul]
      rw [this]
      exact pow_le_pow_left₀ (by positivity) h20 20
    have hrem : (2 : ℝ) * (11 / 10 : ℝ) ^ 20 * (15 / 4 : ℝ) ≤ (27 : ℝ) ^ 7 := by norm_num
    have hmain : (2 : ℝ) * (15 / 4 : ℝ) ^ 401 ≤ (27 : ℝ) ^ 167 := by
      have h1 : (15 / 4 : ℝ) ^ 401 = (15 / 4 : ℝ) ^ 400 * (15 / 4 : ℝ) := by rw [pow_succ]
      rw [h1]
      have h2 : (2 : ℝ) * ((15 / 4 : ℝ) ^ 400 * (15 / 4 : ℝ)) ≤
          (2 : ℝ) * (((11 / 10 : ℝ) * (27 : ℝ) ^ 8) ^ 20 * (15 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h400 (by norm_num)) (by norm_num)
      have h3 : (2 : ℝ) * (((11 / 10 : ℝ) * (27 : ℝ) ^ 8) ^ 20 * (15 / 4 : ℝ)) =
          ((2 : ℝ) * (11 / 10 : ℝ) ^ 20 * (15 / 4 : ℝ)) * (27 : ℝ) ^ 160 := by
        rw [mul_pow, ← pow_mul]; ring
      have h4 : (27 : ℝ) ^ 167 = (27 : ℝ) ^ 7 * (27 : ℝ) ^ 160 := by rw [← pow_add]
      rw [h4]
      exact le_trans h2 (by rw [h3]; exact mul_le_mul_of_nonneg_right hrem (by positivity))
    calc (2 : ℝ) * (((26 : ℝ) * 67 / 21) ^ 21 * ((67 : ℝ) / ((67 - 21 : ℕ) : ℝ)) ^ (67 - 21)) ^ 401
        ≤ (2 : ℝ) * ((15 / 4 : ℝ) * (27 : ℝ) ^ 33) ^ 401 :=
          mul_le_mul_of_nonneg_left h401 (by norm_num)
      _ = ((2 : ℝ) * (15 / 4 : ℝ) ^ 401) * (27 : ℝ) ^ (33 * 401) := by
          rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ (27 : ℝ) ^ 167 * (27 : ℝ) ^ (33 * 401) :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = (27 : ℝ) ^ (67 * 200) := by rw [← pow_add]

-- Step 2: 200 * d >= 401 * n -> 37 * n <= 12 * R (p = 2/11, t0 = 1816/10000)
private lemma mrrw1_gf27_step2
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 27)
    (n R d : ℕ) (G : Fin R → Fin n → F) (hn : 2000000 ≤ n) (hd : 401 * n ≤ 200 * d)
    (hmin : ∀ x : Fin n → F, (∃ i : Fin n, x i ≠ 0) →
      d ≤ Finset.card (Finset.filter (fun l : Fin R ↦
        Finset.sum (Finset.univ : Finset (Fin n)) (fun i ↦ G l i * x i) ≠ 0)
        (Finset.univ : Finset (Fin R)))) :
    37 * n ≤ 12 * R := by
  refine mrrw1_gf27_step_gen F hF n R d G 401 200 37 12 2 11 1816 19654 800 hn hd hmin
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ ?_ ?_ ?_
  · intro R' hR'; omega
  · norm_num
  · norm_num
  · have hB : ((26 : ℝ) * 11 / 2) ^ 2 * ((11 : ℝ) / ((11 - 2 : ℕ) : ℝ)) ^ (11 - 2) ≤
        (19 / 3 : ℝ) * (27 : ℝ) ^ 3 := by norm_num
    have h37 : (((26 : ℝ) * 11 / 2) ^ 2 * ((11 : ℝ) / ((11 - 2 : ℕ) : ℝ)) ^ (11 - 2)) ^ 37 ≤
        ((19 / 3 : ℝ) * (27 : ℝ) ^ 3) ^ 37 := pow_le_pow_left₀ (by positivity) hB 37
    have hmain : (2 : ℝ) * (19 / 3 : ℝ) ^ 37 ≤ (27 : ℝ) ^ 21 := by norm_num
    calc (2 : ℝ) * (((26 : ℝ) * 11 / 2) ^ 2 * ((11 : ℝ) / ((11 - 2 : ℕ) : ℝ)) ^ (11 - 2)) ^ 37
        ≤ (2 : ℝ) * ((19 / 3 : ℝ) * (27 : ℝ) ^ 3) ^ 37 :=
          mul_le_mul_of_nonneg_left h37 (by norm_num)
      _ = ((2 : ℝ) * (19 / 3 : ℝ) ^ 37) * (27 : ℝ) ^ (3 * 37) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (27 : ℝ) ^ 21 * (27 : ℝ) ^ (3 * 37) :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = (27 : ℝ) ^ (11 * 12) := by rw [← pow_add]

-- Step 3: 12 * d >= 37 * n -> 17 * n <= 4 * R (p = 8/65, t0 = 1229/10000)
private lemma mrrw1_gf27_step3
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 27)
    (n R d : ℕ) (G : Fin R → Fin n → F) (hn : 2000000 ≤ n) (hd : 37 * n ≤ 12 * d)
    (hmin : ∀ x : Fin n → F, (∃ i : Fin n, x i ≠ 0) →
      d ≤ Finset.card (Finset.filter (fun l : Fin R ↦
        Finset.sum (Finset.univ : Finset (Fin n)) (fun i ↦ G l i * x i) ≠ 0)
        (Finset.univ : Finset (Fin R)))) :
    17 * n ≤ 4 * R := by
  refine mrrw1_gf27_step_gen F hF n R d G 37 12 17 4 8 65 1229 16739 1000 hn hd hmin
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ ?_ ?_ ?_
  · intro R' hR'; omega
  · norm_num
  · norm_num
  · have hB : ((26 : ℝ) * 65 / 8) ^ 8 * ((65 : ℝ) / ((65 - 8 : ℕ) : ℝ)) ^ (65 - 8) ≤
        (5 / 2 : ℝ) * (27 : ℝ) ^ 15 := by norm_num
    have h17 : (((26 : ℝ) * 65 / 8) ^ 8 * ((65 : ℝ) / ((65 - 8 : ℕ) : ℝ)) ^ (65 - 8)) ^ 17 ≤
        ((5 / 2 : ℝ) * (27 : ℝ) ^ 15) ^ 17 := pow_le_pow_left₀ (by positivity) hB 17
    have hmain : (2 : ℝ) * (5 / 2 : ℝ) ^ 17 ≤ (27 : ℝ) ^ 5 := by norm_num
    calc (2 : ℝ) * (((26 : ℝ) * 65 / 8) ^ 8 * ((65 : ℝ) / ((65 - 8 : ℕ) : ℝ)) ^ (65 - 8)) ^ 17
        ≤ (2 : ℝ) * ((5 / 2 : ℝ) * (27 : ℝ) ^ 15) ^ 17 :=
          mul_le_mul_of_nonneg_left h17 (by norm_num)
      _ = ((2 : ℝ) * (5 / 2 : ℝ) ^ 17) * (27 : ℝ) ^ (15 * 17) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (27 : ℝ) ^ 5 * (27 : ℝ) ^ (15 * 17) :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = (27 : ℝ) ^ (65 * 4) := by rw [← pow_add]

-- Step 4: 4 * d >= 17 * n -> 11 * n <= 2 * R (p = 6/67, t0 = 894/10000)
private lemma mrrw1_gf27_step4
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 27)
    (n R d : ℕ) (G : Fin R → Fin n → F) (hn : 2000000 ≤ n) (hd : 17 * n ≤ 4 * d)
    (hmin : ∀ x : Fin n → F, (∃ i : Fin n, x i ≠ 0) →
      d ≤ Finset.card (Finset.filter (fun l : Fin R ↦
        Finset.sum (Finset.univ : Finset (Fin n)) (fun i ↦ G l i * x i) ≠ 0)
        (Finset.univ : Finset (Fin R)))) :
    11 * n ≤ 2 * R := by
  refine mrrw1_gf27_step_gen F hF n R d G 17 4 11 2 6 67 894 14547 1200 hn hd hmin
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ ?_ ?_ ?_
  · intro R' hR'; omega
  · norm_num
  · norm_num
  · have hB : ((26 : ℝ) * 67 / 6) ^ 6 * ((67 : ℝ) / ((67 - 6 : ℕ) : ℝ)) ^ (67 - 6) ≤
        (3 / 2 : ℝ) * (27 : ℝ) ^ 12 := by norm_num
    have h11 : (((26 : ℝ) * 67 / 6) ^ 6 * ((67 : ℝ) / ((67 - 6 : ℕ) : ℝ)) ^ (67 - 6)) ^ 11 ≤
        ((3 / 2 : ℝ) * (27 : ℝ) ^ 12) ^ 11 := pow_le_pow_left₀ (by positivity) hB 11
    have hmain : (2 : ℝ) * (3 / 2 : ℝ) ^ 11 ≤ (27 : ℝ) ^ 2 := by norm_num
    calc (2 : ℝ) * (((26 : ℝ) * 67 / 6) ^ 6 * ((67 : ℝ) / ((67 - 6 : ℕ) : ℝ)) ^ (67 - 6)) ^ 11
        ≤ (2 : ℝ) * ((3 / 2 : ℝ) * (27 : ℝ) ^ 12) ^ 11 :=
          mul_le_mul_of_nonneg_left h11 (by norm_num)
      _ = ((2 : ℝ) * (3 / 2 : ℝ) ^ 11) * (27 : ℝ) ^ (12 * 11) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (27 : ℝ) ^ 2 * (27 : ℝ) ^ (12 * 11) :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = (27 : ℝ) ^ (67 * 2) := by rw [← pow_add]

private lemma filter_sub_card_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n R : ℕ} (P : Fin R → Prop) [DecidablePred P]
    (A : Fin R → Fin n → F) (x : Fin n → F) :
    let S : Finset (Fin R) := Finset.univ.filter P
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    (Finset.univ.filter (fun k : Fin S.card => (∑ i : Fin n, A (e k).1 i * x i) ≠ 0)).card =
    (Finset.univ.filter (fun l : Fin R => P l ∧ (∑ i : Fin n, A l i * x i) ≠ 0)).card := by
  intro S e
  refine Finset.card_bij (fun k _ => (e k).1) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hmem : (e k).1 ∈ S := (e k).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact ⟨hmem, hk⟩
  · intro k1 _ k2 _ heq
    exact e.injective (Subtype.ext heq)
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hmem : l ∈ S := by simp [S, hl.1]
    refine ⟨e.symm ⟨l, hmem⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact hl.2
    · simp

theorem OG.Seda705df3f48298578931f6af21ee5bd : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 27 → ∀ (M R : Nat) (mul : (Fin (2 * M) → F) → (Fin (2 * M) → F) → (Fin (2 * M) → F)), (∀ x₁ x₂ y : Fin (2 * M) → F, ∀ m : Fin (2 * M), mul (fun i ↦ x₁ i + x₂ i) y m = mul x₁ y m + mul x₂ y m) → (∀ x y₁ y₂ : Fin (2 * M) → F, ∀ m : Fin (2 * M), mul x (fun j ↦ y₁ j + y₂ j) m = mul x y₁ m + mul x y₂ m) → (∀ (c : F) (x y : Fin (2 * M) → F) (m : Fin (2 * M)), mul x (fun j ↦ c * y j) m = c * mul x y m) → (∀ x y : Fin (2 * M) → F, (∃ i : Fin (2 * M), x i ≠ 0) → (∃ j : Fin (2 * M), y j ≠ 0) → (∃ m : Fin (2 * M), mul x y m ≠ 0)) → 1000000 ≤ M → ∀ (A1 A2 A3 A4 A5 C : Fin R → Fin (2 * M) → F), (∀ x1 x2 x3 x4 x5 : Fin (2 * M) → F, ∀ m : Fin (2 * M), Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A1 l i * x1 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A2 l i * x2 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A3 l i * x3 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A4 l i * x4 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A5 l i * x5 i)) * C l m) = mul x1 (mul x2 (mul x3 (mul x4 x5))) m) → 11 * M ≤ R := by
  classical
  intro F _ _ _ hF M R mul haddL haddR hsmulR hdiv hM A1 A2 A3 A4 A5 C hdecomp
  have hmul_sub_right : ∀ x y₁ y₂ : Fin (2 * M) → F, ∀ m : Fin (2 * M),
      mul x (fun j => y₁ j - y₂ j) m = mul x y₁ m - mul x y₂ m := by
    intro x y₁ y₂ m
    have h1 := haddR x y₁ (fun j => (-1 : F) * y₂ j) m
    have h2 := hsmulR (-1 : F) x y₂ m
    have hfun : (fun j => y₁ j - y₂ j) = (fun j => y₁ j + (-1 : F) * y₂ j) := by
      funext j; ring
    rw [hfun, h1, h2]; ring
  have hS4_lb : ∀ x1 x2 x3 x4 : Fin (2 * M) → F,
      (∃ i, x1 i ≠ 0) → (∃ i, x2 i ≠ 0) → (∃ i, x3 i ≠ 0) → (∃ i, x4 i ≠ 0) →
      2 * M ≤ (Finset.univ.filter (fun l : Fin R =>
        (∑ i : Fin (2 * M), A1 l i * x1 i) ≠ 0 ∧
        (∑ i : Fin (2 * M), A2 l i * x2 i) ≠ 0 ∧
        (∑ i : Fin (2 * M), A3 l i * x3 i) ≠ 0 ∧
        (∑ i : Fin (2 * M), A4 l i * x4 i) ≠ 0)).card := by
    intro x1 x2 x3 x4 hx1 hx2 hx3 hx4
    let S : Finset (Fin R) := Finset.univ.filter (fun l : Fin R =>
      (∑ i : Fin (2 * M), A1 l i * x1 i) ≠ 0 ∧
      (∑ i : Fin (2 * M), A2 l i * x2 i) ≠ 0 ∧
      (∑ i : Fin (2 * M), A3 l i * x3 i) ≠ 0 ∧
      (∑ i : Fin (2 * M), A4 l i * x4 i) ≠ 0)
    let φ : (Fin (2 * M) → F) → (S → F) := fun x5 l => ∑ i : Fin (2 * M), A5 l.1 i * x5 i
    have hφ_inj : Function.Injective φ := by
      intro x5 y5 hxy
      have hsame : ∀ m : Fin (2 * M),
          mul x1 (mul x2 (mul x3 (mul x4 x5))) m = mul x1 (mul x2 (mul x3 (mul x4 y5))) m := by
        intro m
        rw [← hdecomp x1 x2 x3 x4 x5 m, ← hdecomp x1 x2 x3 x4 y5 m]
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : l ∈ S
        · have hl' : φ x5 ⟨l, hl⟩ = φ y5 ⟨l, hl⟩ := congrFun hxy ⟨l, hl⟩
          simp only [φ] at hl'
          rw [hl']
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hl
          rcases hl with h1 | h2 | h3 | h4
          · simp [h1]
          · simp [h2]
          · simp [h3]
          · simp [h4]
      let z : Fin (2 * M) → F := fun j => x5 j - y5 j
      have h4 : ∀ m, mul x4 z m = 0 := by
        have h3 : ∀ m, mul x3 (mul x4 z) m = 0 := by
          have h2 : ∀ m, mul x2 (mul x3 (mul x4 z)) m = 0 := by
            have h1 : ∀ m, mul x1 (mul x2 (mul x3 (mul x4 z))) m = 0 := by
              intro m
              have step4 : mul x4 z = fun j => mul x4 x5 j - mul x4 y5 j := by
                funext j; exact hmul_sub_right x4 x5 y5 j
              have step3 : mul x3 (mul x4 z) = fun j => mul x3 (mul x4 x5) j - mul x3 (mul x4 y5) j := by
                funext j; rw [step4]; exact hmul_sub_right x3 (mul x4 x5) (mul x4 y5) j
              have step2 : mul x2 (mul x3 (mul x4 z)) =
                  fun j => mul x2 (mul x3 (mul x4 x5)) j - mul x2 (mul x3 (mul x4 y5)) j := by
                funext j; rw [step3]; exact hmul_sub_right x2 _ _ j
              rw [step2, hmul_sub_right x1 _ _ m, hsame m, sub_self]
            by_contra hne; push Not at hne
            obtain ⟨m, hm⟩ := hdiv x1 (mul x2 (mul x3 (mul x4 z))) hx1 hne
            exact hm (h1 m)
          by_contra hne; push Not at hne
          obtain ⟨m, hm⟩ := hdiv x2 (mul x3 (mul x4 z)) hx2 hne
          exact hm (h2 m)
        by_contra hne; push Not at hne
        obtain ⟨m, hm⟩ := hdiv x3 (mul x4 z) hx3 hne
        exact hm (h3 m)
      have hz_zero : ∀ j : Fin (2 * M), z j = 0 := by
        by_contra hne; push Not at hne
        obtain ⟨m, hm⟩ := hdiv x4 z hx4 hne
        exact hm (h4 m)
      funext j
      have hj := hz_zero j
      simp only [z] at hj
      linear_combination hj
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hF] at hcard
    have hpow : 27 ^ (2 * M) ≤ 27 ^ S.card := hcard
    by_contra hlt
    push Not at hlt
    have : 27 ^ S.card < 27 ^ (2 * M) := Nat.pow_lt_pow_right (by omega) hlt
    omega
  -- Step 1: |S3(x1,x2,x3)| >= (401/200) * (2*M)
  have hS3_lb : ∀ x1 x2 x3 : Fin (2 * M) → F,
      (∃ i, x1 i ≠ 0) → (∃ i, x2 i ≠ 0) → (∃ i, x3 i ≠ 0) →
      401 * (2 * M) ≤ 200 * (Finset.univ.filter (fun l : Fin R =>
        (∑ i : Fin (2 * M), A1 l i * x1 i) ≠ 0 ∧
        (∑ i : Fin (2 * M), A2 l i * x2 i) ≠ 0 ∧
        (∑ i : Fin (2 * M), A3 l i * x3 i) ≠ 0)).card := by
    intro x1 x2 x3 hx1 hx2 hx3
    let P : Fin R → Prop := fun l =>
      (∑ i : Fin (2 * M), A1 l i * x1 i) ≠ 0 ∧
      (∑ i : Fin (2 * M), A2 l i * x2 i) ≠ 0 ∧
      (∑ i : Fin (2 * M), A3 l i * x3 i) ≠ 0
    let S3 : Finset (Fin R) := Finset.univ.filter P
    let e : Fin S3.card ≃ S3 := (Fintype.equivFinOfCardEq (by simp)).symm
    let G4 : Fin S3.card → Fin (2 * M) → F := fun k i => A4 (e k).1 i
    have hmin4 : ∀ x4 : Fin (2 * M) → F, (∃ j, x4 j ≠ 0) →
        2 * M ≤ (Finset.univ.filter (fun k : Fin S3.card => (∑ i, G4 k i * x4 i) ≠ 0)).card := by
      intro x4 hx4
      have hEq := filter_sub_card_eq P A4 x4
      dsimp only [S3, e, G4] at hEq ⊢
      rw [hEq]
      have hSame : (Finset.univ.filter (fun l : Fin R => P l ∧ (∑ i, A4 l i * x4 i) ≠ 0)) =
          (Finset.univ.filter (fun l : Fin R =>
            (∑ i, A1 l i * x1 i) ≠ 0 ∧ (∑ i, A2 l i * x2 i) ≠ 0 ∧
            (∑ i, A3 l i * x3 i) ≠ 0 ∧ (∑ i, A4 l i * x4 i) ≠ 0)) := by
        ext l; simp [P, and_assoc]
      rw [hSame]
      exact hS4_lb x1 x2 x3 x4 hx1 hx2 hx3 hx4
    exact mrrw1_gf27_step1 F hF (2 * M) S3.card G4 (by omega) hmin4
  -- Step 2: |S2(x1,x2)| >= (37/12) * (2*M)
  have hS2_lb : ∀ x1 x2 : Fin (2 * M) → F,
      (∃ i, x1 i ≠ 0) → (∃ i, x2 i ≠ 0) →
      37 * (2 * M) ≤ 12 * (Finset.univ.filter (fun l : Fin R =>
        (∑ i : Fin (2 * M), A1 l i * x1 i) ≠ 0 ∧
        (∑ i : Fin (2 * M), A2 l i * x2 i) ≠ 0)).card := by
    intro x1 x2 hx1 hx2
    let P : Fin R → Prop := fun l =>
      (∑ i : Fin (2 * M), A1 l i * x1 i) ≠ 0 ∧
      (∑ i : Fin (2 * M), A2 l i * x2 i) ≠ 0
    let S2 : Finset (Fin R) := Finset.univ.filter P
    let e : Fin S2.card ≃ S2 := (Fintype.equivFinOfCardEq (by simp)).symm
    let G3 : Fin S2.card → Fin (2 * M) → F := fun k i => A3 (e k).1 i
    set d3 : ℕ := (401 * (2 * M) + 199) / 200
    have hmin3 : ∀ x3 : Fin (2 * M) → F, (∃ j, x3 j ≠ 0) →
        d3 ≤ (Finset.univ.filter (fun k : Fin S2.card => (∑ i, G3 k i * x3 i) ≠ 0)).card := by
      intro x3 hx3
      have hEq := filter_sub_card_eq P A3 x3
      dsimp only [S2, e, G3] at hEq ⊢
      rw [hEq]
      have hSame : (Finset.univ.filter (fun l : Fin R => P l ∧ (∑ i, A3 l i * x3 i) ≠ 0)) =
          (Finset.univ.filter (fun l : Fin R =>
            (∑ i, A1 l i * x1 i) ≠ 0 ∧ (∑ i, A2 l i * x2 i) ≠ 0 ∧ (∑ i, A3 l i * x3 i) ≠ 0)) := by
        ext l; simp [P, and_assoc]
      rw [hSame]
      have h3 := hS3_lb x1 x2 x3 hx1 hx2 hx3
      omega
    exact mrrw1_gf27_step2 F hF (2 * M) S2.card d3 G3 (by omega) (by omega) hmin3
  -- Step 3: |S1(x1)| >= (17/4) * (2*M)
  have hS1_lb : ∀ x1 : Fin (2 * M) → F, (∃ i, x1 i ≠ 0) →
      17 * (2 * M) ≤ 4 * (Finset.univ.filter (fun l : Fin R =>
        (∑ i : Fin (2 * M), A1 l i * x1 i) ≠ 0)).card := by
    intro x1 hx1
    let P : Fin R → Prop := fun l => (∑ i : Fin (2 * M), A1 l i * x1 i) ≠ 0
    let S1 : Finset (Fin R) := Finset.univ.filter P
    let e : Fin S1.card ≃ S1 := (Fintype.equivFinOfCardEq (by simp)).symm
    let G2 : Fin S1.card → Fin (2 * M) → F := fun k i => A2 (e k).1 i
    set d2 : ℕ := (37 * (2 * M) + 11) / 12
    have hmin2 : ∀ x2 : Fin (2 * M) → F, (∃ j, x2 j ≠ 0) →
        d2 ≤ (Finset.univ.filter (fun k : Fin S1.card => (∑ i, G2 k i * x2 i) ≠ 0)).card := by
      intro x2 hx2
      have hEq := filter_sub_card_eq P A2 x2
      dsimp only [S1, e, G2] at hEq ⊢
      rw [hEq]
      dsimp only [P]
      have h2 := hS2_lb x1 x2 hx1 hx2
      omega
    exact mrrw1_gf27_step3 F hF (2 * M) S1.card d2 G2 (by omega) (by omega) hmin2
  -- Step 4: R >= (11/2) * (2*M) = 11*M
  set d1 : ℕ := (17 * (2 * M) + 3) / 4
  have hmin1 : ∀ x1 : Fin (2 * M) → F, (∃ i, x1 i ≠ 0) →
      d1 ≤ (Finset.univ.filter (fun l : Fin R => (∑ i, A1 l i * x1 i) ≠ 0)).card := by
    intro x1 hx1
    have h1 := hS1_lb x1 hx1
    omega
  have hres := mrrw1_gf27_step4 F hF (2 * M) R d1 A1 (by omega) (by omega) hmin1
  omega

end SuperGriesmerHelpers

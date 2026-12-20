import Mathlib

/-!
DMP / PDL IM Frame (165a1aae939e — Universal All-Finite-Fields Bilinear Super-Griesmer Base Case, Q ≥ 3):
- COUNT: finite field F of size Q = Fintype.card F with Q ≠ 2 (hence Q ≥ 3, and Q ≠ 6 as Q is a prime power),
  dimension M ≥ M0(Q), bilinear tensor rank R of a zero-divisor-free multiplication mul : (Fin 2 → Fin M → F) → (Fin M → F).
- WHY-LINKS:
  (1) Zero-divisor-free bilinear peel-off (BilinearGriesmerRank.bilinear_peel_off_min_weight):
      the first-factor linear encoder enc x l = ∑ i, A 0 l i * x i has minimum Hamming weight ≥ M.
  (2) Subspace peel-off (subspace_peel_off): for any 1 ≤ K ≤ M, projecting out the first M - K coordinates of enc
      leaves a kernel of dimension ≥ K (rank-nullity), giving a [R' = R - (M - K), K, ≥ M]_Q linear code G.
  (3) Navon-Samorodnitsky Cayley spectral bound (NavonSamorodnitskySuperGriesmer.cayley_spectral_bound)
      + full annulus quadratic lower bound INCLUDING within-sphere edges (Q - 2) * j (annulus_quad_lb_full):
      for t0 < t ≤ R',
        Q^K * ( (Q - 2) * t0 + 2 * ((t - t0)/(t - t0 + 1)) * √((t0 + 1)*(R' - t)*(Q - 1)) - ((Q - 1)*R' - Q*M) )
        ≤ Q * M * |B(0, t)|.
  (4) One-line binomial Hamming ball upper bound (hamBall_binom_ub):
      for any x ∈ (0, 1], |B(0, t)| ≤ (1 + (Q - 1) * x)^R' / x^t (via add_pow).
  (5) Two clean regimes under the contradiction hypothesis 10*(Q - 1)*R < (20*Q - 7)*M:
      - Q ∈ {3, 4, 5}: K = M (no peel-off), t = ⌊b*M⌋, t0 = ⌊49*t/50⌋, explicit rational x ∈ (0, 1];
        eig gap ≥ ε*M and |B(0, t)| / Q^M ≤ C * ρ^M with ρ < 1 (pure rational norm_num).
      - Q ≥ 7: K = ⌊2*M/(Q - 1)⌋, t = ⌊7*M/(10*(Q - 1))⌋, t0 = ⌊49*t/50⌋, x = 7/(10*(Q - 1)^2);
        eig gap ≥ (1/50)*M and (|B(0, t)| / Q^K) ≤ C * ρ^M with ρ < 1 (via 1 + u ≤ exp u, exp 1 < 2.7182818286, norm_num).
      - Q = 6: impossible since Fintype.card F is a prime power (FiniteField.isPrimePow_card).
      In both regimes, M cancels from Q^K * (ε * M) ≤ Q * M * |B(0, t)|, and exists_pow_lt_of_lt_one yields M0.
- TICKS: linear algebra rank-nullity + finite additive character Fourier diagonalization + Cauchy-Schwarz + binomial theorem.
- BREAK: Checked Q = 3 (tightest small-field case: eig = 0.114 > 0, ρ = 0.907 < 1), Q = 6 (prime-power exclusion),
  Q = 7 (tightest volume case in Q ≥ 7: exp(10.85)*(10/7)^7*6^14 = 4.90e16 < 7.98e16 = 7^20),
  Q → ∞ (eig → 0.0425 > 0.02, volume ratio → 0).
- Brick name: UniversalBilinearSuperGriesmer (reuses BilinearGriesmerRank + NavonSamorodnitskySuperGriesmer).
- Source: OpenGoat pnp task 165a1aae939e (Front 50 C, bridge 2/2).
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


private lemma annulus_quad_lb_full
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (R t0 t : ℕ) (ht0 : t0 < t) (htR : t ≤ R) :
    let Q := Fintype.card F
    let S : ℕ → Finset (Fin R → F) := fun j => Finset.univ.filter (fun y => hamWt y = j)
    let h : (Fin R → F) → ℝ := fun y =>
      if t0 ≤ hamWt y ∧ hamWt y ≤ t then 1 / Real.sqrt ((S (hamWt y)).card : ℝ) else 0
    ((t - t0 + 1 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) +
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
    simp only [hamWt]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm : m = l
    · subst hm
      simp only [addCoord, Function.update_self]
      have hne : y m + α ≠ 0 := by
        intro h0; apply hα
        linear_combination h0
      exact ⟨fun _ => hyl, fun _ => hne⟩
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
    simp only [sameTerm, upTerm, dnTerm]
    by_cases hyl : y l = 0
    · simp [hyl]
    · by_cases hα : α = -y l
      · simp [hyl, hα]
      · simp [hyl, hα]
  have hsame_lb :
      ((t - t0 + 1 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) ≤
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
        ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) ≤
          ∑ y ∈ S j, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α := by
      intro j hj
      have hj1 : t0 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj2 : j ≤ t := (Finset.mem_Icc.mp hj).2
      have hpos_j : (0 : ℝ) < ((S j).card : ℝ) := by exact_mod_cast hScard_pos j hj2
      have hper_y : ∀ y ∈ S j,
          ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α =
            (j : ℝ) * ((Q - 2 : ℕ) : ℝ) / ((S j).card : ℝ) := by
        intro y hy
        have hwy : hamWt y = j := (Finset.mem_filter.mp hy).2
        have hinner : ∀ l : Fin R,
            ∑ α ∈ Finset.univ.erase (0 : F), sameTerm y l α =
              if y l ≠ 0 then ((Q - 2 : ℕ) : ℝ) / ((S j).card : ℝ) else 0 := by
          intro l
          by_cases hyl : y l ≠ 0
          · rw [ite_eq_left_iff.mpr (fun hc => absurd hyl hc)]
            have hne_neg : -y l ∈ Finset.univ.erase (0 : F) := by
              simp [neg_ne_zero.mpr hyl]
            have hcard_er : ((Finset.univ.erase (0 : F)).erase (-y l)).card = Q - 2 := by
              rw [Finset.card_erase_of_mem hne_neg, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ]
              omega
            rw [← Finset.add_sum_erase _ _ hne_neg]
            have hzero_neg : sameTerm y l (-y l) = 0 := by simp [sameTerm]
            rw [hzero_neg, zero_add]
            have hcongr : ∀ α ∈ (Finset.univ.erase (0 : F)).erase (-y l),
                sameTerm y l α = 1 / ((S j).card : ℝ) := by
              intro α hα
              have hα_ne : α ≠ -y l := (Finset.mem_erase.mp hα).1
              have hwt_same : hamWt (addCoord y l α) = j := by
                rw [hwt_add_same y l α hyl hα_ne, hwy]
              dsimp only [sameTerm]
              rw [ite_eq_left_iff.mpr (fun hc => absurd ⟨hyl, hα_ne⟩ hc)]
              simp only [h, hwy, hwt_same, hj1, hj2, and_self, ↓reduceIte]
              rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hpos_j)]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard_er]
            ring
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hyl)]
            apply Finset.sum_eq_zero
            intro α _; simp [sameTerm, hyl]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        have hnz : (Finset.univ.filter (fun l : Fin R => y l ≠ 0)).card = j := hwy
        rw [hnz]
        ring
      rw [Finset.sum_congr rfl hper_y, Finset.sum_const, nsmul_eq_mul]
      have heq : ((S j).card : ℝ) * ((j : ℝ) * ((Q - 2 : ℕ) : ℝ) / ((S j).card : ℝ)) =
          ((Q - 2 : ℕ) : ℝ) * (j : ℝ) := by
        field_simp [ne_of_gt hpos_j]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj1) (Nat.cast_nonneg _)
    calc ((t - t0 + 1 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ)
        = ∑ _j ∈ Finset.Icc t0 t, ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : t + 1 - t0 = t - t0 + 1 := by omega
          rw [this]; ring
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
        rw [← Real.sqrt_sq hlhs_nn]
        congr 1
        simp only [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hpos_j), Real.sq_sqrt (le_of_lt hpos_j1)]
        rw [← mul_div_assoc, div_eq_iff (ne_of_gt (mul_pos hpos_j hpos_j1))]
        linear_combination -(((S j).card : ℝ) * ((R - j : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) * hratio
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

private lemma hamBall_binom_ub
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (R t : ℕ) (htR : t ≤ R) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let Q := Fintype.card F
    ((Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t)).card : ℝ) ≤
      (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / x ^ t := by
  intro Q
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hcard_eq : (Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t)).card =
      ∑ j ∈ Finset.range (t + 1), R.choose j * (Q - 1) ^ j := by
    have hdisj : Finset.univ.filter (fun y : Fin R → F => hamWt y ≤ t) =
        (Finset.range (t + 1)).biUnion (fun j => Finset.univ.filter (fun y : Fin R → F => hamWt y = j)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun h => ⟨hamWt y, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj, hwy⟩ => hwy ▸ Nat.lt_succ_iff.mp hj⟩
    rw [hdisj, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => card_hamSphere F R j
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      exact hne (hy1.symm.trans hy2)
  rw [hcard_eq, le_div_iff₀ (pow_pos hx0 t)]
  push_cast
  rw [Finset.sum_mul]
  have h1 : ∑ j ∈ Finset.range (t + 1), ((R.choose j : ℝ) * (((Q - 1 : ℕ) : ℝ) ^ j)) * x ^ t ≤
      ∑ j ∈ Finset.range (t + 1), (R.choose j : ℝ) * (((Q - 1 : ℕ) : ℝ) * x) ^ j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hx0) hx1 hjle) (by positivity)
  have h2 : ∑ j ∈ Finset.range (t + 1), (R.choose j : ℝ) * (((Q - 1 : ℕ) : ℝ) * x) ^ j ≤
      ∑ j ∈ Finset.range (R + 1), (R.choose j : ℝ) * (((Q - 1 : ℕ) : ℝ) * x) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
  have h3 : ∑ j ∈ Finset.range (R + 1), (R.choose j : ℝ) * (((Q - 1 : ℕ) : ℝ) * x) ^ j =
      (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R := by
    rw [add_comm (1 : ℝ), add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  linarith

private lemma navon_samorodnitsky_code_bound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (K R d t0 t : ℕ) (ht0 : t0 < t) (htR : t ≤ R)
    (G : Fin R → Fin K → F)
    (hmin : ∀ x : Fin K → F, x ≠ 0 →
      d ≤ (Finset.univ.filter (fun l : Fin R => ∑ i : Fin K, G l i * x i ≠ 0)).card)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let Q := Fintype.card F
    (Q : ℝ) ^ K *
      (((t - t0 + 1 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) +
       2 * ((t - t0 : ℕ) : ℝ) * Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) -
       (((Q : ℝ) - 1) * (R : ℝ) - (Q : ℝ) * (d : ℝ)) * ((t - t0 + 1 : ℕ) : ℝ)) ≤
      (Q : ℝ) * (d : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / x ^ t) * ((t - t0 + 1 : ℕ) : ℝ) := by
  intro Q
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  let S : ℕ → Finset (Fin R → F) := fun j => Finset.univ.filter (fun y => hamWt y = j)
  have hScard : ∀ j, (S j).card = R.choose j * (Q - 1) ^ j := fun j => card_hamSphere F R j
  have hScard_pos : ∀ j, j ≤ t → 0 < (S j).card := by
    intro j hj
    rw [hScard]
    exact Nat.mul_pos (Nat.choose_pos (le_trans hj htR)) (pow_pos (by omega) j)
  let h : (Fin R → F) → ℝ := fun y =>
    if t0 ≤ hamWt y ∧ hamWt y ≤ t then 1 / Real.sqrt ((S (hamWt y)).card : ℝ) else 0
  let π : (Fin R → F) → (Fin K → F) := fun y i => ∑ l : Fin R, y l * G l i
  let f : (Fin K → F) → ℝ := fun v =>
    Real.sqrt (∑ y ∈ Finset.univ.filter (fun y => π y = v), (h y) ^ 2)
  have hf_nonneg : ∀ v, 0 ≤ f v := fun v => Real.sqrt_nonneg _
  have hf_l2 : ∑ v : Fin K → F, (f v) ^ 2 = ((t - t0 + 1 : ℕ) : ℝ) := by
    have hf_sq : ∑ v : Fin K → F, (f v) ^ 2 = ∑ y : Fin R → F, (h y) ^ 2 := by
      have h1 : ∀ v : Fin K → F, (f v) ^ 2 = ∑ y ∈ Finset.univ.filter (fun y => π y = v), (h y) ^ 2 :=
        fun v => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      simp_rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := (Finset.univ : Finset (Fin K → F)))
        (fun _ _ => Finset.mem_univ _)]
    rw [hf_sq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := hamWt) (t := Finset.range (R + 1)) (fun y _ => by
      rw [Finset.mem_range]
      have : hamWt y ≤ R := by
        calc hamWt y ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
          _ = R := by simp
      omega)]
    have hterm : ∀ j ∈ Finset.range (R + 1),
        ∑ y ∈ Finset.univ.filter (fun y : Fin R → F => hamWt y = j), (h y) ^ 2 =
          if t0 ≤ j ∧ j ≤ t then (1 : ℝ) else 0 := by
      intro j _
      by_cases hj : t0 ≤ j ∧ j ≤ t
      · simp only [hj]
        have hpos : (0 : ℝ) < ((S j).card : ℝ) := by exact_mod_cast hScard_pos j hj.2
        have hcongr : ∀ y ∈ Finset.univ.filter (fun y : Fin R → F => hamWt y = j),
            (h y) ^ 2 = 1 / ((S j).card : ℝ) := by
          intro y hy
          have hwy : hamWt y = j := (Finset.mem_filter.mp hy).2
          simp only [h, hwy, hj, and_self, ↓reduceIte, div_pow, one_pow,
            Real.sq_sqrt (le_of_lt hpos)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        change ((S j).card : ℝ) * (1 / ((S j).card : ℝ)) = 1
        field_simp [ne_of_gt hpos]
      · simp only [hj]
        apply Finset.sum_eq_zero
        intro y hy
        have hwy : hamWt y = j := (Finset.mem_filter.mp hy).2
        simp [h, hwy, hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, nsmul_eq_mul, mul_one]
    have hcard_Icc : ((Finset.range (R + 1)).filter (fun j => t0 ≤ j ∧ j ≤ t)).card = t - t0 + 1 := by
      have : (Finset.range (R + 1)).filter (fun j => t0 ≤ j ∧ j ≤ t) = Finset.Icc t0 t := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [this, Nat.card_Icc]; omega
    rw [hcard_Icc]
  let B_Ham : Finset (Fin R → F) := Finset.univ.filter (fun y => hamWt y ≤ t)
  have hf_l1_sq : (∑ v : Fin K → F, f v) ^ 2 ≤ (B_Ham.card : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) := by
    let B_img : Finset (Fin K → F) := B_Ham.image π
    have hsupp : ∀ v : Fin K → F, v ∉ B_img → f v = 0 := by
      intro v hv
      have hzero : ∑ y ∈ Finset.univ.filter (fun y => π y = v), (h y) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have hπy : π y = v := (Finset.mem_filter.mp hy).2
        have hnotB : y ∉ B_Ham := fun hyB => hv (Finset.mem_image.mpr ⟨y, hyB, hπy⟩)
        have hgt : ¬ (hamWt y ≤ t) := by simpa [B_Ham] using hnotB
        simp [h, hgt]
      simp [f, hzero]
    have hsum_eq : ∑ v : Fin K → F, f v = ∑ v ∈ B_img, (1 : ℝ) * f v := by
      rw [← Finset.sum_subset (Finset.subset_univ B_img) (fun v _ hv => hsupp v hv)]
      simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B_img (fun _ => (1 : ℝ)) f
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsub : ∑ v ∈ B_img, (f v) ^ 2 ≤ ∑ v : Fin K → F, (f v) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have hcard_le : (B_img.card : ℝ) ≤ (B_Ham.card : ℝ) := by exact_mod_cast Finset.card_image_le
    rw [hsum_eq, ← hf_l2]
    calc (∑ v ∈ B_img, 1 * f v) ^ 2
        ≤ (B_img.card : ℝ) * ∑ v ∈ B_img, (f v) ^ 2 := hcs
      _ ≤ (B_Ham.card : ℝ) * ∑ v : Fin K → F, (f v) ^ 2 :=
          mul_le_mul hcard_le hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hπ_addCoord : ∀ y l α, π (addCoord y l α) = fun i => π y i + α * G l i := by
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
  let quad_f : ℝ := ∑ v : Fin K → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F),
    f v * f (fun i => v i + α * G l i)
  let quad_h : ℝ := ∑ y : Fin R → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F),
    h y * h (addCoord y l α)
  have hquad_ge : quad_h ≤ quad_f := by
    have hstep : ∀ (v : Fin K → F) (l : Fin R) (α : F),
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
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hcs
      nlinarith [mul_nonneg (hf_nonneg v) (hf_nonneg (fun i => v i + α * G l i))]
    have hswap : quad_h = ∑ v : Fin K → F, ∑ l : Fin R, ∑ α ∈ Finset.univ.erase (0 : F),
        ∑ y ∈ Finset.univ.filter (fun y => π y = v), h y * h (addCoord y l α) := by
      dsimp only [quad_h]
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := (Finset.univ : Finset (Fin K → F)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
    rw [hswap]
    exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun l _ =>
      Finset.sum_le_sum fun α _ => hstep v l α
  have hspec := cayley_spectral_bound F K R d G hmin f
  dsimp only at hspec
  rw [hf_l2] at hspec
  have hquad_lb := annulus_quad_lb_full F R t0 t ht0 htR
  dsimp only at hquad_lb
  have hB_ub := hamBall_binom_ub F R t htR x hx0 hx1
  dsimp only at hB_ub
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) ^ K := by positivity
  have h1 : (Q : ℝ) ^ K *
      (((t - t0 + 1 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) +
       2 * ((t - t0 : ℕ) : ℝ) * Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) -
       (((Q : ℝ) - 1) * (R : ℝ) - (Q : ℝ) * (d : ℝ)) * ((t - t0 + 1 : ℕ) : ℝ)) ≤
      (Q : ℝ) ^ K * (quad_f - (((Q : ℝ) - 1) * (R : ℝ) - (Q : ℝ) * (d : ℝ)) * ((t - t0 + 1 : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hQ_nn
    linarith
  have h2 : (Q : ℝ) * (d : ℝ) * (∑ v : Fin K → F, f v) ^ 2 ≤
      (Q : ℝ) * (d : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / x ^ t) * ((t - t0 + 1 : ℕ) : ℝ) := by
    have hQd_nn : (0 : ℝ) ≤ (Q : ℝ) * (d : ℝ) := by positivity
    calc (Q : ℝ) * (d : ℝ) * (∑ v : Fin K → F, f v) ^ 2
        ≤ (Q : ℝ) * (d : ℝ) * ((B_Ham.card : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hf_l1_sq hQd_nn
      _ ≤ (Q : ℝ) * (d : ℝ) * (((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / x ^ t) * ((t - t0 + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_ub (Nat.cast_nonneg _)) hQd_nn
      _ = _ := by ring
  linarith

private lemma bilinear_peel_off_min_weight (F : Type) [Field F] [DecidableEq F]
    (M R : ℕ) (mul : (Fin 2 → Fin M → F) → (Fin M → F))
    (hzdf : ∀ x : Fin 2 → Fin M → F,
      (∀ j : Fin 2, ∃ i : Fin M, x j i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0)
    (A : Fin 2 → Fin R → Fin M → F) (C : Fin R → Fin M → F)
    (hcomp : ∀ (x : Fin 2 → Fin M → F) (o : Fin M),
      Finset.sum Finset.univ (fun l : Fin R =>
        (Finset.prod Finset.univ (fun j : Fin 2 =>
          Finset.sum Finset.univ (fun i : Fin M => A j l i * x j i))) * C l o) = mul x o) :
    ∀ x : Fin M → F, x ≠ 0 →
      M ≤ (Finset.univ.filter (fun l : Fin R => ∑ i : Fin M, A 0 l i * x i ≠ 0)).card := by
  intro x hx_ne
  have hx : ∃ i : Fin M, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx_ne (funext h)
  let S : Finset (Fin R) := Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A 0 l i * x i) ≠ 0)
  change M ≤ S.card
  let L : (Fin M → F) →ₗ[F] (S → F) :=
    { toFun := fun y l => ∑ i : Fin M, A 1 l.1 i * y i
      map_add' := fun y₁ y₂ => by
        ext l; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        ext l; simp [Finset.mul_sum, mul_left_comm] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hy_nz
    have hy_ex : ∃ i, y i ≠ 0 := by
      by_contra h; push Not at h; exact hy_nz (funext h)
    let xy : Fin 2 → Fin M → F := ![x, y]
    have hxy_nz : ∀ j : Fin 2, ∃ i : Fin M, xy j i ≠ 0 := by
      intro j; fin_cases j
      · exact hx
      · exact hy_ex
    obtain ⟨o, ho⟩ := hzdf xy hxy_nz
    apply ho
    rw [← hcomp xy o]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Fin.prod_univ_two]
    by_cases hl : l ∈ S
    · have hyl : ∑ i : Fin M, A 1 l i * y i = 0 := congrFun hy ⟨l, hl⟩
      simp [xy, hyl]
    · have hxl : ∑ i : Fin M, A 0 l i * x i = 0 := by simpa [S] using hl
      simp [xy, hxl]
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_coe] using hfin

private lemma subspace_peel_off (F : Type) [Field F] [DecidableEq F]
    (M R K : ℕ) (hKM : K ≤ M) (hMR : M ≤ R)
    (A0 : Fin R → Fin M → F)
    (hmin : ∀ x : Fin M → F, x ≠ 0 →
      M ≤ (Finset.univ.filter (fun l : Fin R => ∑ i : Fin M, A0 l i * x i ≠ 0)).card) :
    ∃ G : Fin (R - (M - K)) → Fin K → F,
      ∀ u : Fin K → F, u ≠ 0 →
        M ≤ (Finset.univ.filter (fun l : Fin (R - (M - K)) => ∑ j : Fin K, G l j * u j ≠ 0)).card := by
  let s : ℕ := M - K
  have hs_le_R : s ≤ R := by omega
  let proj : (Fin M → F) →ₗ[F] (Fin s → F) :=
    { toFun := fun x l => ∑ i : Fin M, A0 ⟨l.val, by omega⟩ i * x i
      map_add' := fun x y => by ext l; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by ext l; simp [Finset.mul_sum, mul_left_comm] }
  have hker_dim : K ≤ Module.finrank F (LinearMap.ker proj) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker proj
    have hfin_dom : Module.finrank F (Fin M → F) = M := by simp
    have hfin_rng : Module.finrank F (LinearMap.range proj) ≤ s := by
      calc Module.finrank F (LinearMap.range proj)
          ≤ Module.finrank F (Fin s → F) := Submodule.finrank_le _
        _ = s := by simp
    omega
  let B := Module.finBasis F (LinearMap.ker proj)
  let ι : (Fin K → F) →ₗ[F] (Fin M → F) :=
    { toFun := fun u => ∑ j : Fin K, u j • (B ⟨j.val, by omega⟩).1
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    let w : Fin (Module.finrank F (LinearMap.ker proj)) → F := fun r =>
      if hr : r.val < K then u ⟨r.val, hr⟩ else 0
    have hw_sum : ∑ r, w r • (B r).1 = 0 := by
      have hsub : ∑ r : Fin (Module.finrank F (LinearMap.ker proj)), w r • (B r).1 =
          ∑ j : Fin K, u j • (B ⟨j.val, by omega⟩).1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (Module.finrank F (LinearMap.ker proj)) => r.val < K)]
        have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin (Module.finrank F (LinearMap.ker proj)) => ¬ r.val < K), w r • (B r).1 = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          have hnr : ¬ r.val < K := (Finset.mem_filter.mp hr).2
          simp [w, hnr]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin K → ℕ) h)
        · intro j _; exact ⟨⟨j.val, by omega⟩, by simp, Fin.ext rfl⟩
        · intro r hr; simp [w, (Finset.mem_filter.mp hr).2]
      rw [hsub]; exact hu
    have hw_sub : ∑ r, w r • B r = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul] using hw_sum
    have hw_zero := Fintype.linearIndependent_iff.mp B.linearIndependent w hw_sub
    funext (j : Fin K)
    have := hw_zero ⟨j.val, by omega⟩
    simpa [w, j.isLt] using this
  have hι_ker : ∀ u, ι u ∈ LinearMap.ker proj := by
    intro u
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
    exact Submodule.sum_mem _ fun (j : Fin K) _ => Submodule.smul_mem _ _ (B ⟨j.val, by omega⟩).2
  let G : Fin (R - s) → Fin K → F := fun l j =>
    ∑ i : Fin M, A0 ⟨l.val + s, by omega⟩ i * (B ⟨j.val, by omega⟩).1 i
  refine ⟨G, fun u hu => ?_⟩
  have hιu_ne : ι u ≠ 0 := fun h0 => hu (hι_inj (by rw [h0, map_zero]))
  have hwt := hmin (ι u) hιu_ne
  have hker_zero : ∀ l : Fin R, l.val < s → ∑ i : Fin M, A0 l i * (ι u) i = 0 := by
    intro l hl
    have := congrFun (hι_ker u) ⟨l.val, hl⟩
    simpa [proj] using this
  have hG_eq : ∀ l : Fin (R - s),
      ∑ j : Fin K, G l j * u j = ∑ i : Fin M, A0 ⟨l.val + s, by omega⟩ i * (ι u) i := by
    intro l
    simp only [G, ι, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcard_eq :
      (Finset.univ.filter (fun l : Fin R => ∑ i : Fin M, A0 l i * (ι u) i ≠ 0)).card =
      (Finset.univ.filter (fun l : Fin (R - s) => ∑ j : Fin K, G l j * u j ≠ 0)).card := by
    refine Finset.card_bij (fun l hl => ⟨l.val - s, by
      have hge : s ≤ l.val := by
        by_contra hlt
        exact (Finset.mem_filter.mp hl).2 (hker_zero l (by omega))
      omega⟩) ?_ ?_ ?_
    · intro l hl
      have hge : s ≤ l.val := by
        by_contra hlt
        exact (Finset.mem_filter.mp hl).2 (hker_zero l (by omega))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      rw [hG_eq]
      have hfin : (⟨l.val - s + s, by omega⟩ : Fin R) = l := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact hl
    · intro l1 hl1 l2 hl2 heq
      have hge1 : s ≤ l1.val := by
        by_contra hlt; exact (Finset.mem_filter.mp hl1).2 (hker_zero l1 (by omega))
      have hge2 : s ≤ l2.val := by
        by_contra hlt; exact (Finset.mem_filter.mp hl2).2 (hker_zero l2 (by omega))
      have hv : l1.val - s = l2.val - s := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro l' hl'
      refine ⟨⟨l'.val + s, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl' ⊢
      rw [← hG_eq]
      exact hl'
  rw [← hcard_eq]; exact hwt

private lemma no_field_card_six (F : Type) [Field F] [Fintype F] : Fintype.card F ≠ 6 := by
  intro h6
  have hpp : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card F
  rw [h6] at hpp
  rcases hpp with ⟨p, k, hp, hk, hpk⟩
  have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
  have hdvd : p ∣ 6 := by
    have : p ∣ p ^ k := dvd_pow_self p (by omega)
    rwa [hpk] at this
  have hp_le : p ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  interval_cases p
  · exact absurd hp_nat (by decide)
  · exact absurd hp_nat (by decide)
  · have : k ≤ 2 := by
      by_contra h; have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
    interval_cases k <;> omega
  · have : k ≤ 1 := by
      by_contra h; have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
    interval_cases k <;> omega
  · exact absurd hp_nat (by decide)
  · omega
  · exact absurd hp_nat (by decide)

private lemma exp_bound_Q7 :
    Real.exp (7 + 231 / (10 * 6 : ℝ)) * (10 / 7 : ℝ) ^ 7 * (6 : ℝ) ^ 14 < (7 : ℝ) ^ 20 := by
  have he : Real.exp 1 < (27183 / 10000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : Real.exp (7 + 231 / (10 * 6 : ℝ)) ≤ Real.exp 11 := by
    apply Real.exp_le_exp.mpr; norm_num
  have h2 : Real.exp 11 < (27183 / 10000 : ℝ) ^ 11 := by
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have h3 : (27183 / 10000 : ℝ) ^ 11 * (10 / 7 : ℝ) ^ 7 * (6 : ℝ) ^ 14 < (7 : ℝ) ^ 20 := by
    norm_num
  have hpos : (0 : ℝ) < (10 / 7 : ℝ) ^ 7 * (6 : ℝ) ^ 14 := by positivity
  nlinarith

private lemma exp_bound_Q8 :
    Real.exp (7 + 231 / (10 * 7 : ℝ)) * (10 / 7 : ℝ) ^ 7 * (7 : ℝ) ^ 14 < (8 : ℝ) ^ 20 := by
  have he : Real.exp 1 < (27183 / 10000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : Real.exp (7 + 231 / (10 * 7 : ℝ)) ≤ Real.exp 11 := by
    apply Real.exp_le_exp.mpr; norm_num
  have h2 : Real.exp 11 < (27183 / 10000 : ℝ) ^ 11 := by
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have h3 : (27183 / 10000 : ℝ) ^ 11 * (10 / 7 : ℝ) ^ 7 * (7 : ℝ) ^ 14 < (8 : ℝ) ^ 20 := by
    norm_num
  have hpos : (0 : ℝ) < (10 / 7 : ℝ) ^ 7 * (7 : ℝ) ^ 14 := by positivity
  nlinarith

private lemma exp_bound_Qge9 (Q : ℕ) (hQ9 : 9 ≤ Q) :
    Real.exp (7 + 231 / (10 * ((Q - 1 : ℕ) : ℝ))) * (10 / 7 : ℝ) ^ 7 * ((Q - 1 : ℕ) : ℝ) ^ 14 < (Q : ℝ) ^ 20 := by
  have he : Real.exp 1 < (27183 / 10000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hQm1 : (8 : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ Q - 1 by omega)
  have h1 : Real.exp (7 + 231 / (10 * ((Q - 1 : ℕ) : ℝ))) ≤ Real.exp 10 := by
    apply Real.exp_le_exp.mpr
    have : 231 / (10 * ((Q - 1 : ℕ) : ℝ)) ≤ 231 / (10 * 8) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have h2 : Real.exp 10 < (27183 / 10000 : ℝ) ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have h3 : (27183 / 10000 : ℝ) ^ 10 * (10 / 7 : ℝ) ^ 7 < (9 : ℝ) ^ 6 := by norm_num
  have hQ9r : (9 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ9
  have hQ6 : (9 : ℝ) ^ 6 ≤ (Q : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hQ9r 6
  have hQ14 : ((Q - 1 : ℕ) : ℝ) ^ 14 ≤ (Q : ℝ) ^ 14 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show Q - 1 ≤ Q by omega)) 14
  have hpos1 : (0 : ℝ) < (10 / 7 : ℝ) ^ 7 := by positivity
  have hpos2 : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) ^ 14 := by positivity
  calc Real.exp (7 + 231 / (10 * ((Q - 1 : ℕ) : ℝ))) * (10 / 7 : ℝ) ^ 7 * ((Q - 1 : ℕ) : ℝ) ^ 14
      < ((27183 / 10000 : ℝ) ^ 10 * (10 / 7 : ℝ) ^ 7) * ((Q - 1 : ℕ) : ℝ) ^ 14 := by nlinarith
    _ < (9 : ℝ) ^ 6 * ((Q - 1 : ℕ) : ℝ) ^ 14 := by nlinarith
    _ ≤ (Q : ℝ) ^ 6 * (Q : ℝ) ^ 14 := mul_le_mul hQ6 hQ14 (le_of_lt hpos2) (by positivity)
    _ = (Q : ℝ) ^ 20 := by ring

end SuperGriesmerHelpers

private lemma rpow_lt_one_of_pow_lt_one {a : ℝ} (_ha : 0 ≤ a) {n : ℕ} (_hn : 0 < n) (h : a ^ n < 1) :
    a < 1 := by
  by_contra hge
  push Not at hge
  have : (1 : ℝ) ≤ a ^ n := one_le_pow₀ hge
  linarith

private lemma small_field_vol_Q3 :
    (1 + (2 : ℝ) * (13 / 250 : ℝ)) ^ ((53 : ℝ) / 20) / ((13 / 250 : ℝ) ^ ((1 : ℝ) / 4) * (3 : ℝ)) < 1 := by
  set a : ℝ := (1 + (2 : ℝ) * (13 / 250 : ℝ)) ^ ((53 : ℝ) / 20) / ((13 / 250 : ℝ) ^ ((1 : ℝ) / 4) * (3 : ℝ))
  have ha : 0 ≤ a := by positivity
  apply rpow_lt_one_of_pow_lt_one ha (n := 20) (by norm_num)
  have h1 : ((1 + (2 : ℝ) * (13 / 250 : ℝ)) ^ ((53 : ℝ) / 20)) ^ (20 : ℕ) = (1 + (2 : ℝ) * (13 / 250 : ℝ)) ^ (53 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((13 / 250 : ℝ) ^ ((1 : ℝ) / 4)) ^ (20 : ℕ) = (13 / 250 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  dsimp only [a]
  rw [div_pow, mul_pow, h1, h2, div_lt_one (by positivity)]
  norm_num

private lemma small_field_vol_Q4 :
    (1 + (3 : ℝ) * (47 / 1000 : ℝ)) ^ ((73 : ℝ) / 30) / ((47 / 1000 : ℝ) ^ ((3 : ℝ) / 10) * (4 : ℝ)) < 1 := by
  set a : ℝ := (1 + (3 : ℝ) * (47 / 1000 : ℝ)) ^ ((73 : ℝ) / 30) / ((47 / 1000 : ℝ) ^ ((3 : ℝ) / 10) * (4 : ℝ))
  have ha : 0 ≤ a := by positivity
  apply rpow_lt_one_of_pow_lt_one ha (n := 30) (by norm_num)
  have h1 : ((1 + (3 : ℝ) * (47 / 1000 : ℝ)) ^ ((73 : ℝ) / 30)) ^ (30 : ℕ) = (1 + (3 : ℝ) * (47 / 1000 : ℝ)) ^ (73 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((47 / 1000 : ℝ) ^ ((3 : ℝ) / 10)) ^ (30 : ℕ) = (47 / 1000 : ℝ) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  dsimp only [a]
  rw [div_pow, mul_pow, h1, h2, div_lt_one (by positivity)]
  norm_num

private lemma small_field_vol_Q5 :
    (1 + (4 : ℝ) * (23 / 500 : ℝ)) ^ ((93 : ℝ) / 40) / ((23 / 500 : ℝ) ^ ((7 : ℝ) / 20) * (5 : ℝ)) < 1 := by
  set a : ℝ := (1 + (4 : ℝ) * (23 / 500 : ℝ)) ^ ((93 : ℝ) / 40) / ((23 / 500 : ℝ) ^ ((7 : ℝ) / 20) * (5 : ℝ))
  have ha : 0 ≤ a := by positivity
  apply rpow_lt_one_of_pow_lt_one ha (n := 40) (by norm_num)
  have h1 : ((1 + (4 : ℝ) * (23 / 500 : ℝ)) ^ ((93 : ℝ) / 40)) ^ (40 : ℕ) = (1 + (4 : ℝ) * (23 / 500 : ℝ)) ^ (93 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((23 / 500 : ℝ) ^ ((7 : ℝ) / 20)) ^ (40 : ℕ) = (23 / 500 : ℝ) ^ (14 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  dsimp only [a]
  rw [div_pow, mul_pow, h1, h2, div_lt_one (by positivity)]
  norm_num

private lemma r_mono_step (Q_m1 t01 R_r rM t_r : ℝ)
    (hQ1 : 2 ≤ Q_m1) (ht01_pos : 0 < t01) (ht01_le_Rt : t01 ≤ R_r - t_r)
    (hR_le : R_r ≤ rM) :
    2 * (998 / 1000 : ℝ) * Real.sqrt (Q_m1 * t01 * (rM - t_r)) - Q_m1 * rM ≤
    2 * (998 / 1000 : ℝ) * Real.sqrt (Q_m1 * t01 * (R_r - t_r)) - Q_m1 * R_r := by
  set s1 := Real.sqrt (Q_m1 * t01 * (rM - t_r))
  set s2 := Real.sqrt (Q_m1 * t01 * (R_r - t_r))
  have hQ1_pos : 0 < Q_m1 := by linarith
  have hRt_pos : 0 < R_r - t_r := lt_of_lt_of_le ht01_pos ht01_le_Rt
  have hrMt_pos : 0 < rM - t_r := by linarith
  have hs2_ge : (998 / 1000 : ℝ) * t01 ≤ s2 := by
    have hsq : ((998 / 1000 : ℝ) * t01) ^ 2 ≤ Q_m1 * t01 * (R_r - t_r) := by
      have h1 : ((998 / 1000 : ℝ) * t01) ^ 2 ≤ 1 * t01 * t01 := by nlinarith
      have h2 : 1 * t01 * t01 ≤ Q_m1 * t01 * t01 := by nlinarith
      have h3 : Q_m1 * t01 * t01 ≤ Q_m1 * t01 * (R_r - t_r) :=
        mul_le_mul_of_nonneg_left ht01_le_Rt (by positivity)
      linarith
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
  have hs1_ge : s2 ≤ s1 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hdiff_sq : s1 ^ 2 - s2 ^ 2 = Q_m1 * t01 * (rM - R_r) := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hprod : (s1 + s2) * (s1 - s2) = Q_m1 * t01 * (rM - R_r) := by linarith
  have hsum_pos : 0 < s1 + s2 := by linarith [mul_pos (by norm_num : (0 : ℝ) < 998 / 1000) ht01_pos]
  have hs12_ge : 2 * (998 / 1000 : ℝ) * t01 ≤ s1 + s2 := by linarith
  have hstep : 2 * (998 / 1000 : ℝ) * (s1 - s2) ≤ Q_m1 * (rM - R_r) := by
    have h1 : (s1 + s2) * (2 * (998 / 1000 : ℝ) * (s1 - s2)) ≤ (s1 + s2) * (Q_m1 * (rM - R_r)) := by
      have hlhs : (s1 + s2) * (2 * (998 / 1000 : ℝ) * (s1 - s2)) =
          (2 * (998 / 1000 : ℝ) * t01) * (Q_m1 * (rM - R_r)) := by
        calc (s1 + s2) * (2 * (998 / 1000 : ℝ) * (s1 - s2))
            = 2 * (998 / 1000 : ℝ) * ((s1 + s2) * (s1 - s2)) := by ring
          _ = 2 * (998 / 1000 : ℝ) * (Q_m1 * t01 * (rM - R_r)) := by rw [hprod]
          _ = (2 * (998 / 1000 : ℝ) * t01) * (Q_m1 * (rM - R_r)) := by ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_right hs12_ge (mul_nonneg (le_of_lt hQ1_pos) (by linarith))
    exact le_of_mul_le_mul_left h1 hsum_pos
  linarith

set_option maxHeartbeats 800000 in
private lemma large_field_case
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hQ7_in : 7 ≤ Fintype.card F) :
    ∃ M0 : Nat, ∀ M R : Nat, M0 ≤ M →
      ∀ mul : (Fin 2 → Fin M → F) → (Fin M → F),
      (∀ xv : Fin 2 → Fin M → F, (∀ j : Fin 2, ∃ i : Fin M, xv j i ≠ 0) → ∃ o : Fin M, mul xv o ≠ 0) →
      ∀ (A : Fin 2 → Fin R → Fin M → F) (C : Fin R → Fin M → F),
      (∀ xv : Fin 2 → Fin M → F, ∀ o : Fin M, Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.prod (Finset.univ : Finset (Fin 2)) (fun j ↦ Finset.sum (Finset.univ : Finset (Fin M)) (fun i ↦ A j l i * xv j i))) * C l o) = mul xv o) →
      (20 * Fintype.card F - 7) * M ≤ 10 * (Fintype.card F - 1) * R := by
  let Q := Fintype.card F
  -- General regime: Q >= 7 (with subspace peel-off, K = 2*M/(Q-1), t = 7*M/(10*(Q-1)), x = 7/(10*(Q-1)^2))
  have hQ7 : 7 ≤ Q := by omega
  have hQ_pos : 0 < Q := by omega
  have hQm1_pos : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Q - 1)
  have hQ1_eq : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ Q)]; norm_num
  have hQ2_eq : ((Q - 2 : ℕ) : ℝ) = (Q : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ Q)]; norm_num
  set x : ℝ := 7 / (10 * ((Q - 1 : ℕ) : ℝ) ^ 2)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    rw [div_le_one (by positivity)]
    have h6 : (6 : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ Q - 1 by omega)
    have h36 : (36 : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    linarith
  set ρ10 : ℝ := Real.exp (7 + 231 / (10 * ((Q - 1 : ℕ) : ℝ))) * (10 / 7 : ℝ) ^ 7 * ((Q - 1 : ℕ) : ℝ) ^ 14 / (Q : ℝ) ^ 20
  have hρ10_lt1 : ρ10 < 1 := by
    dsimp only [ρ10]
    rw [div_lt_one (by positivity)]
    by_cases h7 : Q = 7
    · rw [h7]; simpa using exp_bound_Q7
    by_cases h8 : Q = 8
    · rw [h8]; simpa using exp_bound_Q8
    exact exp_bound_Qge9 Q (by omega)
  set ρ : ℝ := ρ10 ^ (1 / (10 * ((Q - 1 : ℕ) : ℝ)))
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    exact Real.rpow_lt_one (by positivity) hρ10_lt1 (by positivity)
  set C_const : ℝ := (Q : ℝ) ^ 2 / x
  have hC_pos : 0 < C_const := by positivity
  obtain ⟨M_exp, hM_exp⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 / 50 : ℝ) / C_const by positivity) hρ1
  refine ⟨max M_exp (100000 * (Q - 1)), fun M R hM mul hzdf A C hcomp => ?_⟩
  by_contra hlt
  push Not at hlt
  have hM_ge_exp : M_exp ≤ M := le_trans (le_max_left _ _) hM
  have hM_big : 100000 * (Q - 1) ≤ M := le_trans (le_max_right _ _) hM
  have hM_pos : 0 < M := by omega
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hmin := bilinear_peel_off_min_weight F M R mul hzdf A C hcomp
  have hMR : M ≤ R := by
    let e0 : Fin M → F := Function.update 0 ⟨0, hM_pos⟩ 1
    have he0 : e0 ≠ 0 := by intro h0; have := congrFun h0 ⟨0, hM_pos⟩; simp [e0] at this
    have h1 := hmin e0 he0
    have h2 : (Finset.univ.filter (fun l : Fin R => ∑ i : Fin M, A 0 l i * e0 i ≠ 0)).card ≤ R := by
      calc _ ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
        _ = R := by simp
    omega
  have hQm1_ge6 : 6 ≤ Q - 1 := by omega
  set K : ℕ := 2 * M / (Q - 1)
  have hKM : K ≤ M := by
    have h1 : K * (Q - 1) ≤ 2 * M := Nat.div_mul_le_self (2 * M) (Q - 1)
    have h2 : 2 * M ≤ M * (Q - 1) := by
      calc 2 * M = M * 2 := mul_comm 2 M
        _ ≤ M * (Q - 1) := Nat.mul_le_mul_left M (by omega)
    exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (by omega)
  let R' : ℕ := R - (M - K)
  obtain ⟨G, hG_min⟩ := subspace_peel_off F M R K hKM hMR (A 0) hmin
  have hR'_ge_M : M ≤ R' := by
    have hK_pos : 0 < K := by
      have : 1 * (Q - 1) ≤ 2 * M := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    let u0 : Fin K → F := Function.update 0 ⟨0, hK_pos⟩ 1
    have hu0 : u0 ≠ 0 := by intro h0; have := congrFun h0 ⟨0, hK_pos⟩; simp [u0] at this
    have h1 := hG_min u0 hu0
    have h2 : (Finset.univ.filter (fun l : Fin R' => ∑ j : Fin K, G l j * u0 j ≠ 0)).card ≤ R' := by
      calc _ ≤ (Finset.univ : Finset (Fin R')).card := Finset.card_filter_le _ _
        _ = R' := by simp
    exact le_trans h1 h2
  set t : ℕ := 7 * M / (10 * (Q - 1))
  set t0 : ℕ := 99 * t / 100
  have ht_ge : 70000 ≤ t := by
    have : 70000 * (10 * (Q - 1)) ≤ 7 * M := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have ht_le_halfM : 2 * t ≤ M := by
    have h1 : t * (10 * (Q - 1)) ≤ 7 * M := Nat.div_mul_le_self (7 * M) (10 * (Q - 1))
    have h2 : (2 * t) * (10 * (Q - 1)) ≤ M * (10 * (Q - 1)) := by nlinarith [hQm1_ge6]
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have ht0_lt_t : t0 < t := by omega
  have ht_le_R' : t ≤ R' := by omega
  have hns := navon_samorodnitsky_code_bound F K R' M t0 t ht0_lt_t ht_le_R' G hG_min x hx0 hx1
  dsimp only at hns
  have hL_pos : (0 : ℝ) < ((t - t0 + 1 : ℕ) : ℝ) := by positivity
  have hfrac_ge : (998 / 1000 : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) ≤ ((t - t0 : ℕ) : ℝ) := by
    have : 998 * (t - t0 + 1) ≤ 1000 * (t - t0) := by omega
    have hcast : (998 : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) ≤ 1000 * ((t - t0 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  -- Upper bound R' <= r' * M where r' = 1 + 33 / (10 * (Q - 1))
  set r' : ℝ := 1 + 33 / (10 * ((Q - 1 : ℕ) : ℝ))
  have hR'_le : (R' : ℝ) ≤ r' * (M : ℝ) := by
    have hK_le : K * (Q - 1) ≤ 2 * M := Nat.div_mul_le_self (2 * M) (Q - 1)
    have hR'_nat : 10 * (Q - 1) * R' < (10 * (Q - 1) + 33) * M := by
      have h1 : R' + M = R + K := by omega
      have h2 : 10 * (Q - 1) * (R' + M) = 10 * (Q - 1) * R + 10 * (K * (Q - 1)) := by rw [h1]; ring
      have h3 : 20 * Q - 7 + 20 = 10 * (Q - 1) + (10 * (Q - 1) + 33) := by omega
      nlinarith
    have hcast : (10 * ((Q - 1 : ℕ) : ℝ)) * (R' : ℝ) < (10 * ((Q - 1 : ℕ) : ℝ) + 33) * (M : ℝ) := by
      exact_mod_cast hR'_nat
    dsimp only [r']
    have hden : (0 : ℝ) < 10 * ((Q - 1 : ℕ) : ℝ) := by positivity
    have hrew : (1 + 33 / (10 * ((Q - 1 : ℕ) : ℝ))) * (M : ℝ) =
        ((10 * ((Q - 1 : ℕ) : ℝ) + 33) * (M : ℝ)) / (10 * ((Q - 1 : ℕ) : ℝ)) := by
      field_simp
    rw [hrew, le_div_iff₀ hden]
    linarith
  set b : ℝ := 7 / (10 * ((Q - 1 : ℕ) : ℝ))
  have ht_r_le : (t : ℝ) ≤ b * (M : ℝ) := by
    have h1 : t * (10 * (Q - 1)) ≤ 7 * M := Nat.div_mul_le_self (7 * M) (10 * (Q - 1))
    have h2 : (t : ℝ) * (10 * ((Q - 1 : ℕ) : ℝ)) ≤ 7 * (M : ℝ) := by exact_mod_cast h1
    dsimp only [b]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have ht_r_ge : b * (M : ℝ) - 1 ≤ (t : ℝ) := by
    have h1 : 7 * M < (t + 1) * (10 * (Q - 1)) := by
      have := Nat.lt_div_mul_add (a := 7 * M) (by omega : 0 < 10 * (Q - 1))
      dsimp only [t]; linarith
    have h2 : 7 * (M : ℝ) < ((t : ℝ) + 1) * (10 * ((Q - 1 : ℕ) : ℝ)) := by exact_mod_cast h1
    dsimp only [b]; rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have ht0_ge_989 : (989 / 1000 : ℝ) * b * (M : ℝ) ≤ (t0 : ℝ) := by
    have h1 : 99 * t < (t0 + 1) * 100 := by
      have := Nat.lt_div_mul_add (a := 99 * t) (by omega : 0 < 100)
      dsimp only [t0]; linarith
    have h2 : (99 : ℝ) * (t : ℝ) < ((t0 : ℝ) + 1) * 100 := by exact_mod_cast h1
    have h3 : (70000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
    linarith
  have ht01_ge_989 : (989 / 1000 : ℝ) * b * (M : ℝ) ≤ ((t0 + 1 : ℕ) : ℝ) := by
    have : (t0 : ℝ) ≤ ((t0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t0
    linarith
  have ht01_le_R't : ((t0 + 1 : ℕ) : ℝ) ≤ (R' : ℝ) - (t : ℝ) := by
    have : t0 + 1 + t ≤ R' := by omega
    have hcast : ((t0 + 1 : ℕ) : ℝ) + (t : ℝ) ≤ (R' : ℝ) := by exact_mod_cast this
    linarith
  have hQ1_ge2 : (2 : ℝ) ≤ (Q : ℝ) - 1 := by
    have : (7 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ7
    linarith
  have hmono := r_mono_step ((Q : ℝ) - 1) ((t0 + 1 : ℕ) : ℝ) (R' : ℝ) (r' * (M : ℝ)) (t : ℝ)
    hQ1_ge2 (by positivity) ht01_le_R't hR'_le
  -- Eigenvalue gap at R' = r'*M is > (1/50) * M
  have heig_const :
      (1 / 50 : ℝ) < ((Q : ℝ) - 2) * (989 / 1000 : ℝ) * b +
        2 * (998 / 1000 : ℝ) * Real.sqrt (((Q : ℝ) - 1) * (989 / 1000 : ℝ) * b * (r' - b)) -
        (((Q : ℝ) - 1) * r' - (Q : ℝ)) := by
    have hrhs_eq : ((Q : ℝ) - 1) * r' - (Q : ℝ) = 23 / 10 := by
      dsimp only [r']; rw [← hQ1_eq]; field_simp; rw [hQ1_eq]; ring
    have hprod_eq : ((Q : ℝ) - 1) * (989 / 1000 : ℝ) * b = (989 / 1000 : ℝ) * (7 / 10 : ℝ) := by
      dsimp only [b]; rw [← hQ1_eq]; field_simp
    have hr'b_eq : r' - b = 1 + 26 / (10 * ((Q - 1 : ℕ) : ℝ)) := by
      dsimp only [r', b]; ring
    have hfirst_eq : ((Q : ℝ) - 2) * (989 / 1000 : ℝ) * b =
        (((Q : ℝ) - 2) / ((Q - 1 : ℕ) : ℝ)) * ((989 / 1000 : ℝ) * (7 / 10 : ℝ)) := by
      dsimp only [b]; ring
    rw [hrhs_eq, hprod_eq, hr'b_eq, hfirst_eq]
    by_cases hQ25 : 25 ≤ Q
    · have hfrac : (23 / 24 : ℝ) ≤ ((Q : ℝ) - 2) / ((Q - 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hQm1_pos, hQ1_eq]
        have : (25 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ25
        linarith
      have hsq : (832 / 1000 : ℝ) < Real.sqrt ((989 / 1000 : ℝ) * (7 / 10 : ℝ) * (1 + 26 / (10 * ((Q - 1 : ℕ) : ℝ)))) := by
        rw [Real.lt_sqrt (by norm_num)]
        have hpos : 0 < 26 / (10 * ((Q - 1 : ℕ) : ℝ)) := by positivity
        nlinarith
      nlinarith
    · have hQ24 : Q ≤ 24 := by omega
      have hfrac : (5 / 6 : ℝ) ≤ ((Q : ℝ) - 2) / ((Q - 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hQm1_pos, hQ1_eq]
        have : (7 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ7
        linarith
      have h26 : (11 / 100 : ℝ) ≤ 26 / (10 * ((Q - 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : ((Q - 1 : ℕ) : ℝ) ≤ 23 := by exact_mod_cast (show Q - 1 ≤ 23 by omega)
        linarith
      have hsq : (876 / 1000 : ℝ) < Real.sqrt ((989 / 1000 : ℝ) * (7 / 10 : ℝ) * (1 + 26 / (10 * ((Q - 1 : ℕ) : ℝ)))) := by
        rw [Real.lt_sqrt (by norm_num)]
        nlinarith
      nlinarith
  have hsqrt_lb :
      (M : ℝ) * Real.sqrt (((Q : ℝ) - 1) * (989 / 1000 : ℝ) * b * (r' - b)) ≤
      Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * (r' * (M : ℝ) - (t : ℝ))) := by
    conv_lhs => rw [← Real.sqrt_sq (le_of_lt hM_r_pos), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hr_sub : (r' - b) * (M : ℝ) ≤ r' * (M : ℝ) - (t : ℝ) := by linarith
    have hr_gt_b : 0 ≤ r' - b := by
      rw [show r' - b = 1 + 26 / (10 * ((Q - 1 : ℕ) : ℝ)) by dsimp only [r', b]; ring]
      positivity
    calc (M : ℝ) ^ 2 * (((Q : ℝ) - 1) * (989 / 1000 : ℝ) * b * (r' - b))
        = ((Q : ℝ) - 1) * ((989 / 1000 : ℝ) * b * (M : ℝ)) * ((r' - b) * (M : ℝ)) := by ring
      _ ≤ ((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * (r' * (M : ℝ) - (t : ℝ)) := by
          apply mul_le_mul _ hr_sub (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left ht01_ge_989 (by linarith)
  have hRt_eq : ((R' - t : ℕ) : ℝ) = (R' : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_R'
  have hsqrt_comm : Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R' - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) =
      Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * ((R' : ℝ) - (t : ℝ))) := by
    rw [hQ1_eq, hRt_eq]; congr 1; ring
  have heig_gap :
      (1 / 50 : ℝ) * (M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) ≤
      ((t - t0 + 1 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) +
      2 * ((t - t0 : ℕ) : ℝ) * Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R' - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) -
      (((Q : ℝ) - 1) * (R' : ℝ) - (Q : ℝ) * (M : ℝ)) * ((t - t0 + 1 : ℕ) : ℝ) := by
    rw [hsqrt_comm]
    have h1 : 2 * ((998 / 1000 : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) *
        Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * ((R' : ℝ) - (t : ℝ))) ≤
        2 * ((t - t0 : ℕ) : ℝ) *
        Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * ((R' : ℝ) - (t : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_ge (by norm_num)) (Real.sqrt_nonneg _)
    have h2 : ((Q : ℝ) - 2) * ((989 / 1000 : ℝ) * b * (M : ℝ)) ≤ ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) := by
      rw [hQ2_eq]; exact mul_le_mul_of_nonneg_left ht0_ge_989 (by linarith)
    have hper : (1 / 50 : ℝ) * (M : ℝ) ≤
        ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) +
        2 * (998 / 1000 : ℝ) * Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * ((R' : ℝ) - (t : ℝ))) -
        (((Q : ℝ) - 1) * (R' : ℝ) - (Q : ℝ) * (M : ℝ)) := by
      have heigM : (1 / 50 : ℝ) * (M : ℝ) <
          (((Q : ℝ) - 2) * (989 / 1000 : ℝ) * b +
           2 * (998 / 1000 : ℝ) * Real.sqrt (((Q : ℝ) - 1) * (989 / 1000 : ℝ) * b * (r' - b)) -
           (((Q : ℝ) - 1) * r' - (Q : ℝ))) * (M : ℝ) :=
        mul_lt_mul_of_pos_right heig_const hM_r_pos
      linarith
    have hmul := mul_le_mul_of_nonneg_right hper (le_of_lt hL_pos)
    linarith
  have hcomb : (Q : ℝ) ^ K * ((1 / 50 : ℝ) * (M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) ≤
      (Q : ℝ) * (M : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' / x ^ t) * ((t - t0 + 1 : ℕ) : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left heig_gap (by positivity)) hns
  have hcancel : (Q : ℝ) ^ K * (1 / 50 : ℝ) ≤ (Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' / x ^ t) := by
    have hML_pos : 0 < (M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) := mul_pos hM_r_pos hL_pos
    have : ((Q : ℝ) ^ K * (1 / 50 : ℝ)) * ((M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) ≤
        ((Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' / x ^ t)) * ((M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_right this hML_pos
  -- Volume bound: (1 + (Q-1)*x)^R' / (x^t * Q^K) <= (Q / x) * ρ^M
  have hbase_le_exp : 1 + ((Q - 1 : ℕ) : ℝ) * x ≤ Real.exp (7 / (10 * ((Q - 1 : ℕ) : ℝ))) := by
    have heq : ((Q - 1 : ℕ) : ℝ) * x = 7 / (10 * ((Q - 1 : ℕ) : ℝ)) := by
      dsimp only [x]; field_simp
    rw [heq, add_comm]
    exact Real.add_one_le_exp _
  have hnum_ub : (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' ≤
      (Real.exp (7 + 231 / (10 * ((Q - 1 : ℕ) : ℝ)))) ^ ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ))) := by
    have h1 : (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' ≤ Real.exp (7 / (10 * ((Q - 1 : ℕ) : ℝ))) ^ R' :=
      pow_le_pow_left₀ (by positivity) hbase_le_exp R'
    rw [← Real.exp_nat_mul] at h1
    rw [← Real.exp_mul]
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 : (R' : ℝ) * (7 / (10 * ((Q - 1 : ℕ) : ℝ))) ≤ (r' * (M : ℝ)) * (7 / (10 * ((Q - 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right hR'_le (by positivity)
    have h3 : (r' * (M : ℝ)) * (7 / (10 * ((Q - 1 : ℕ) : ℝ))) =
        (7 + 231 / (10 * ((Q - 1 : ℕ) : ℝ))) * ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ))) := by
      dsimp only [r']; field_simp; ring
    linarith
  have hxt_lb : x * (((10 / 7 : ℝ) ^ 7 * ((Q - 1 : ℕ) : ℝ) ^ 14) ^ ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ))))⁻¹ ≤ x ^ t := by
    have hx_inv : x⁻¹ = (10 / 7 : ℝ) * ((Q - 1 : ℕ) : ℝ) ^ 2 := by
      dsimp only [x]; field_simp
    have hpow7 : ((10 / 7 : ℝ) ^ 7 * ((Q - 1 : ℕ) : ℝ) ^ 14) = (x⁻¹) ^ (7 : ℕ) := by
      rw [hx_inv, mul_pow, ← pow_mul]
    rw [hpow7, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity),
      Real.inv_rpow (le_of_lt hx0), Real.rpow_neg (le_of_lt hx0), inv_inv]
    have hexp : (7 : ℝ) * ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ))) = b * (M : ℝ) := by
      dsimp only [b]; ring
    push_cast
    rw [hexp, ← Real.rpow_natCast]
    have h1 : x * x ^ (b * (M : ℝ)) = x ^ (b * (M : ℝ) + 1) := by
      rw [Real.rpow_add hx0, Real.rpow_one, mul_comm]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
  have hQK_lb : (Q : ℝ)⁻¹ * ((Q : ℝ) ^ 20) ^ ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ))) ≤ (Q : ℝ) ^ K := by
    have hK_ge : 2 * (M : ℝ) / ((Q - 1 : ℕ) : ℝ) - 1 ≤ (K : ℝ) := by
      have h1 : 2 * M < (K + 1) * (Q - 1) := by
        have := Nat.lt_div_mul_add (a := 2 * M) (by omega : 0 < Q - 1)
        dsimp only [K]; linarith
      have h2 : 2 * (M : ℝ) < ((K : ℝ) + 1) * ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ hQm1_pos]; linarith
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (20 : ℝ) * ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ))) = 2 * (M : ℝ) / ((Q - 1 : ℕ) : ℝ) := by
      field_simp; ring
    push_cast
    rw [hexp]
    have h1 : (Q : ℝ)⁻¹ * (Q : ℝ) ^ (2 * (M : ℝ) / ((Q - 1 : ℕ) : ℝ)) =
        (Q : ℝ) ^ (2 * (M : ℝ) / ((Q - 1 : ℕ) : ℝ) - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; ring_nf
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Q)) hK_ge
  have hρM_eq :
      (Real.exp (7 + 231 / (10 * ((Q - 1 : ℕ) : ℝ)))) ^ ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ))) *
      ((10 / 7 : ℝ) ^ 7 * ((Q - 1 : ℕ) : ℝ) ^ 14) ^ ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ))) /
      ((Q : ℝ) ^ 20) ^ ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ))) = ρ ^ M := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.div_rpow (by positivity) (by positivity)]
    dsimp only [ρ, ρ10]
    conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    · ring
    · ring
  have hfrac_ub : (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' / (x ^ t * (Q : ℝ) ^ K) ≤ ((Q : ℝ) / x) * ρ ^ M := by
    set E := (Real.exp (7 + 231 / (10 * ((Q - 1 : ℕ) : ℝ)))) ^ ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ)))
    set P := ((10 / 7 : ℝ) ^ 7 * ((Q - 1 : ℕ) : ℝ) ^ 14) ^ ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ)))
    set D := ((Q : ℝ) ^ 20) ^ ((M : ℝ) / (10 * ((Q - 1 : ℕ) : ℝ)))
    have hden_pos : 0 < (x * P⁻¹) * ((Q : ℝ)⁻¹ * D) := by positivity
    calc (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' / (x ^ t * (Q : ℝ) ^ K)
        ≤ E / ((x * P⁻¹) * ((Q : ℝ)⁻¹ * D)) := by
          apply div_le_div₀ (by positivity) hnum_ub hden_pos
          exact mul_le_mul hxt_lb hQK_lb (by positivity) (by positivity)
      _ = ((Q : ℝ) / x) * (E * P / D) := by field_simp
      _ = ((Q : ℝ) / x) * ρ ^ M := by rw [hρM_eq]
  have hQK_pos : (0 : ℝ) < (Q : ℝ) ^ K := by positivity
  have h1 : (1 / 50 : ℝ) ≤ (Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' / (x ^ t * (Q : ℝ) ^ K)) := by
    have := div_le_div_of_nonneg_right hcancel (le_of_lt hQK_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hQK_pos)] at this
    calc (1 / 50 : ℝ) ≤ (Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' / x ^ t) / (Q : ℝ) ^ K := this
      _ = (Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R' / (x ^ t * (Q : ℝ) ^ K)) := by field_simp
  have h2 : (1 / 50 : ℝ) ≤ C_const * ρ ^ M := by
    calc (1 / 50 : ℝ) ≤ (Q : ℝ) * (((Q : ℝ) / x) * ρ ^ M) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hfrac_ub (by positivity))
      _ = C_const * ρ ^ M := by dsimp only [C_const]; ring
  have h3 : ρ ^ M ≤ ρ ^ M_exp := pow_le_pow_of_le_one hρ0 (le_of_lt hρ1) hM_ge_exp
  have h4 : C_const * ρ ^ M < 1 / 50 := by
    have hlt' : ρ ^ M < (1 / 50 : ℝ) / C_const := lt_of_le_of_lt h3 hM_exp
    rwa [lt_div_iff₀' hC_pos] at hlt'
  linarith


set_option maxHeartbeats 800000 in
private lemma small_field_case
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hQ3 : 3 ≤ Fintype.card F)
    (b_num b_den : ℕ) (x : ℝ)
    (hb_pos : 0 < b_num) (hb_half : 2 * b_num ≤ b_den) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (heig : let b : ℝ := (b_num : ℝ) / (b_den : ℝ)
      let r : ℝ := (20 * (Fintype.card F : ℝ) - 7) / (10 * ((Fintype.card F : ℝ) - 1))
      (1 / 100 : ℝ) < ((Fintype.card F : ℝ) - 2) * (989 / 1000 : ℝ) * b +
        2 * (998 / 1000 : ℝ) * Real.sqrt (((Fintype.card F : ℝ) - 1) * (989 / 1000 : ℝ) * b * (r - b)) -
        (((Fintype.card F : ℝ) - 1) * r - (Fintype.card F : ℝ)))
    (hvol : let b : ℝ := (b_num : ℝ) / (b_den : ℝ)
      let r : ℝ := (20 * (Fintype.card F : ℝ) - 7) / (10 * ((Fintype.card F : ℝ) - 1))
      (1 + ((Fintype.card F - 1 : ℕ) : ℝ) * x) ^ r / (x ^ b * (Fintype.card F : ℝ)) < 1) :
    ∃ M0 : Nat, ∀ M R : Nat, M0 ≤ M →
      ∀ mul : (Fin 2 → Fin M → F) → (Fin M → F),
      (∀ xv : Fin 2 → Fin M → F, (∀ j : Fin 2, ∃ i : Fin M, xv j i ≠ 0) → ∃ o : Fin M, mul xv o ≠ 0) →
      ∀ (A : Fin 2 → Fin R → Fin M → F) (C : Fin R → Fin M → F),
      (∀ xv : Fin 2 → Fin M → F, ∀ o : Fin M, Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.prod (Finset.univ : Finset (Fin 2)) (fun j ↦ Finset.sum (Finset.univ : Finset (Fin M)) (fun i ↦ A j l i * xv j i))) * C l o) = mul xv o) →
      (20 * Fintype.card F - 7) * M ≤ 10 * (Fintype.card F - 1) * R := by
  let Q := Fintype.card F
  have hb_den_pos : 0 < b_den := by omega
  have hQ_pos : 0 < Q := by omega
  set b : ℝ := (b_num : ℝ) / (b_den : ℝ)
  set r : ℝ := (20 * (Q : ℝ) - 7) / (10 * ((Q : ℝ) - 1))
  set ρ : ℝ := (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ r / (x ^ b * (Q : ℝ))
  have hb0 : 0 < b := by positivity
  have hb_le_half : b ≤ 1 / 2 := by
    dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 * b_num : ℝ) ≤ (b_den : ℝ) := by exact_mod_cast hb_half
    linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := hvol
  obtain ⟨M_exp, hM_exp⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 / 100 : ℝ) / ((Q : ℝ) / x) by positivity) hρ1
  refine ⟨max M_exp (100000 * b_den), fun M R hM mul hzdf A C hcomp => ?_⟩
  by_contra hlt
  push Not at hlt
  have hM_ge_exp : M_exp ≤ M := le_trans (le_max_left _ _) hM
  have hM_big : 100000 * b_den ≤ M := le_trans (le_max_right _ _) hM
  have hM_pos : 0 < M := by omega
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hmin := bilinear_peel_off_min_weight F M R mul hzdf A C hcomp
  have hMR : M ≤ R := by
    let e0 : Fin M → F := Function.update 0 ⟨0, hM_pos⟩ 1
    have he0 : e0 ≠ 0 := by intro h0; have := congrFun h0 ⟨0, hM_pos⟩; simp [e0] at this
    have h1 := hmin e0 he0
    have h2 : (Finset.univ.filter (fun l : Fin R => ∑ i : Fin M, A 0 l i * e0 i ≠ 0)).card ≤ R := by
      calc _ ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
        _ = R := by simp
    omega
  set t : ℕ := b_num * M / b_den
  set t0 : ℕ := 99 * t / 100
  have ht_ge : 100000 ≤ t := by
    have : 100000 * b_den ≤ b_num * M := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have ht_le_halfM : 2 * t ≤ M := by
    have h1 : t * b_den ≤ b_num * M := Nat.div_mul_le_self (b_num * M) b_den
    have h2 : 2 * (t * b_den) ≤ (2 * b_num) * M := by nlinarith
    have h3 : (2 * b_num) * M ≤ b_den * M := Nat.mul_le_mul_right M hb_half
    have h4 : (2 * t) * b_den ≤ M * b_den := by linarith
    exact Nat.le_of_mul_le_mul_right h4 (by omega)
  have ht0_lt_t : t0 < t := by omega
  have ht_le_R : t ≤ R := by omega
  have hns := navon_samorodnitsky_code_bound F M R M t0 t ht0_lt_t ht_le_R (A 0) hmin x hx0 hx1
  dsimp only at hns
  have hL_pos : (0 : ℝ) < ((t - t0 + 1 : ℕ) : ℝ) := by positivity
  have hfrac_ge : (998 / 1000 : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) ≤ ((t - t0 : ℕ) : ℝ) := by
    have : 998 * (t - t0 + 1) ≤ 1000 * (t - t0) := by omega
    have hcast : (998 : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) ≤ 1000 * ((t - t0 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hQ1_eq : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ Q)]; norm_num
  have hQ2_eq : ((Q - 2 : ℕ) : ℝ) = (Q : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ Q)]; norm_num
  have hQ1_ge2 : (2 : ℝ) ≤ (Q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ3
    linarith
  have hR_le : (R : ℝ) ≤ r * (M : ℝ) := by
    have hlt_r : (10 * ((Q - 1 : ℕ) : ℝ)) * (R : ℝ) < ((20 * Q - 7 : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast hlt
    have h20Q : ((20 * Q - 7 : ℕ) : ℝ) = 20 * (Q : ℝ) - 7 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hQ1_eq, h20Q] at hlt_r
    dsimp only [r]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have ht_r_le : (t : ℝ) ≤ b * (M : ℝ) := by
    have h1 : (t * b_den : ℕ) ≤ b_num * M := Nat.div_mul_le_self (b_num * M) b_den
    have h2 : (t : ℝ) * (b_den : ℝ) ≤ (b_num : ℝ) * (M : ℝ) := by exact_mod_cast h1
    dsimp only [b]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have ht_r_ge : b * (M : ℝ) - 1 ≤ (t : ℝ) := by
    have h1 : b_num * M < (t + 1) * b_den := by
      have := Nat.lt_div_mul_add (a := b_num * M) (by omega : 0 < b_den)
      dsimp only [t]; linarith
    have h2 : (b_num : ℝ) * (M : ℝ) < ((t : ℝ) + 1) * (b_den : ℝ) := by exact_mod_cast h1
    dsimp only [b]; rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have ht0_ge_989 : (989 / 1000 : ℝ) * b * (M : ℝ) ≤ (t0 : ℝ) := by
    have h1 : 99 * t < (t0 + 1) * 100 := by
      have := Nat.lt_div_mul_add (a := 99 * t) (by omega : 0 < 100)
      dsimp only [t0]; linarith
    have h2 : (99 : ℝ) * (t : ℝ) < ((t0 : ℝ) + 1) * 100 := by exact_mod_cast h1
    have h3 : (100000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
    linarith
  have ht01_ge_989 : (989 / 1000 : ℝ) * b * (M : ℝ) ≤ ((t0 + 1 : ℕ) : ℝ) := by
    have : (t0 : ℝ) ≤ ((t0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t0
    linarith
  have ht01_le_Rt : ((t0 + 1 : ℕ) : ℝ) ≤ (R : ℝ) - (t : ℝ) := by
    have : t0 + 1 + t ≤ R := by omega
    have hcast : ((t0 + 1 : ℕ) : ℝ) + (t : ℝ) ≤ (R : ℝ) := by exact_mod_cast this
    linarith
  have hmono := r_mono_step ((Q : ℝ) - 1) ((t0 + 1 : ℕ) : ℝ) (R : ℝ) (r * (M : ℝ)) (t : ℝ)
    hQ1_ge2 (by positivity) ht01_le_Rt hR_le
  have hsqrt_lb :
      (M : ℝ) * Real.sqrt (((Q : ℝ) - 1) * (989 / 1000 : ℝ) * b * (r - b)) ≤
      Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * (r * (M : ℝ) - (t : ℝ))) := by
    conv_lhs => rw [← Real.sqrt_sq (le_of_lt hM_r_pos), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hr_sub : (r - b) * (M : ℝ) ≤ r * (M : ℝ) - (t : ℝ) := by linarith
    have hr_gt_b : 0 ≤ r - b := by
      have : (1 : ℝ) ≤ r := by
        dsimp only [r]; rw [one_le_div (by linarith)]; linarith
      linarith
    calc (M : ℝ) ^ 2 * (((Q : ℝ) - 1) * (989 / 1000 : ℝ) * b * (r - b))
        = ((Q : ℝ) - 1) * ((989 / 1000 : ℝ) * b * (M : ℝ)) * ((r - b) * (M : ℝ)) := by ring
      _ ≤ ((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * (r * (M : ℝ) - (t : ℝ)) := by
          apply mul_le_mul _ hr_sub (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left ht01_ge_989 (by linarith)
  have hRt_eq : ((R - t : ℕ) : ℝ) = (R : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_R
  have hsqrt_comm : Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) =
      Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * ((R : ℝ) - (t : ℝ))) := by
    rw [hQ1_eq, hRt_eq]; congr 1; ring
  have heig_gap :
      (1 / 100 : ℝ) * (M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) ≤
      ((t - t0 + 1 : ℕ) : ℝ) * ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) +
      2 * ((t - t0 : ℕ) : ℝ) * Real.sqrt (((t0 + 1 : ℕ) : ℝ) * ((R - t : ℕ) : ℝ) * ((Q - 1 : ℕ) : ℝ)) -
      (((Q : ℝ) - 1) * (R : ℝ) - (Q : ℝ) * (M : ℝ)) * ((t - t0 + 1 : ℕ) : ℝ) := by
    rw [hsqrt_comm]
    have h1 : 2 * ((998 / 1000 : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) *
        Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * ((R : ℝ) - (t : ℝ))) ≤
        2 * ((t - t0 : ℕ) : ℝ) *
        Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * ((R : ℝ) - (t : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_ge (by norm_num)) (Real.sqrt_nonneg _)
    have h2 : ((Q : ℝ) - 2) * ((989 / 1000 : ℝ) * b * (M : ℝ)) ≤ ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) := by
      rw [hQ2_eq]; exact mul_le_mul_of_nonneg_left ht0_ge_989 (by linarith)
    have hper : (1 / 100 : ℝ) * (M : ℝ) ≤
        ((Q - 2 : ℕ) : ℝ) * (t0 : ℝ) +
        2 * (998 / 1000 : ℝ) * Real.sqrt (((Q : ℝ) - 1) * ((t0 + 1 : ℕ) : ℝ) * ((R : ℝ) - (t : ℝ))) -
        (((Q : ℝ) - 1) * (R : ℝ) - (Q : ℝ) * (M : ℝ)) := by
      have heigM : (1 / 100 : ℝ) * (M : ℝ) <
          (((Q : ℝ) - 2) * (989 / 1000 : ℝ) * b +
           2 * (998 / 1000 : ℝ) * Real.sqrt (((Q : ℝ) - 1) * (989 / 1000 : ℝ) * b * (r - b)) -
           (((Q : ℝ) - 1) * r - (Q : ℝ))) * (M : ℝ) :=
        mul_lt_mul_of_pos_right heig hM_r_pos
      linarith
    have hmul := mul_le_mul_of_nonneg_right hper (le_of_lt hL_pos)
    linarith
  have hcomb : (Q : ℝ) ^ M * ((1 / 100 : ℝ) * (M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) ≤
      (Q : ℝ) * (M : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / x ^ t) * ((t - t0 + 1 : ℕ) : ℝ) := by
    exact le_trans (mul_le_mul_of_nonneg_left heig_gap (by positivity)) hns
  -- Cancel M * (t - t0 + 1) > 0
  have hcancel : (Q : ℝ) ^ M * (1 / 100 : ℝ) ≤ (Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / x ^ t) := by
    have hML_pos : 0 < (M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ) := mul_pos hM_r_pos hL_pos
    have : ((Q : ℝ) ^ M * (1 / 100 : ℝ)) * ((M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) ≤
        ((Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / x ^ t)) * ((M : ℝ) * ((t - t0 + 1 : ℕ) : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_right this hML_pos
  -- Upper bound (1 + (Q-1)*x)^R / (x^t * Q^M) <= (1/x) * ρ^M
  have hbase_ge1 : (1 : ℝ) ≤ 1 + ((Q - 1 : ℕ) : ℝ) * x := by
    have : 0 ≤ ((Q - 1 : ℕ) : ℝ) * x := by positivity
    linarith
  have hnum_ub : (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R ≤ ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ r) ^ M := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hR_le
  have hden_lb : x * (x ^ b) ^ M ≤ x ^ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx0)]
    have h1 : x ^ (1 : ℝ) * x ^ (b * (M : ℝ)) = x ^ (b * (M : ℝ) + 1) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rw [Real.rpow_one] at h1
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
  have hfrac_ub : (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / (x ^ t * (Q : ℝ) ^ M) ≤ (1 / x) * ρ ^ M := by
    have hρM : ρ ^ M = ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ r) ^ M / ((x ^ b) ^ M * (Q : ℝ) ^ M) := by
      dsimp only [ρ]; rw [div_pow, mul_pow]
    rw [hρM]
    have hden_pos : 0 < x * (x ^ b) ^ M * (Q : ℝ) ^ M := by positivity
    calc (1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / (x ^ t * (Q : ℝ) ^ M)
        ≤ ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ r) ^ M / (x * (x ^ b) ^ M * (Q : ℝ) ^ M) := by
          apply div_le_div₀ (by positivity) hnum_ub hden_pos
          exact mul_le_mul_of_nonneg_right hden_lb (by positivity)
      _ = (1 / x) * (((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ r) ^ M / ((x ^ b) ^ M * (Q : ℝ) ^ M)) := by
          field_simp
  have hQM_pos : (0 : ℝ) < (Q : ℝ) ^ M := by positivity
  have h1 : (1 / 100 : ℝ) ≤ (Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / (x ^ t * (Q : ℝ) ^ M)) := by
    have := div_le_div_of_nonneg_right hcancel (le_of_lt hQM_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hQM_pos)] at this
    calc (1 / 100 : ℝ) ≤ (Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / x ^ t) / (Q : ℝ) ^ M := this
      _ = (Q : ℝ) * ((1 + ((Q - 1 : ℕ) : ℝ) * x) ^ R / (x ^ t * (Q : ℝ) ^ M)) := by field_simp
  have h2 : (1 / 100 : ℝ) ≤ ((Q : ℝ) / x) * ρ ^ M := by
    calc (1 / 100 : ℝ) ≤ (Q : ℝ) * ((1 / x) * ρ ^ M) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hfrac_ub (by positivity))
      _ = ((Q : ℝ) / x) * ρ ^ M := by ring
  have h3 : ρ ^ M ≤ ρ ^ M_exp := pow_le_pow_of_le_one hρ0 (le_of_lt hρ1) hM_ge_exp
  have h4 : ((Q : ℝ) / x) * ρ ^ M < 1 / 100 := by
    have hlt' : ρ ^ M < (1 / 100 : ℝ) / ((Q : ℝ) / x) := lt_of_le_of_lt h3 hM_exp
    rwa [lt_div_iff₀' (by positivity : (0 : ℝ) < (Q : ℝ) / x)] at hlt'
  linarith
  -- Split by Q = 3, 4, 5 vs Q >= 7

theorem OG.S3bf856695d842855b44dd8a28dfff2d4 : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], (Fintype.card F ≠ 2) → let Q := Fintype.card F; ∃ M0 : Nat, ∀ (M R : Nat), M0 ≤ M → ∀ (mul : (Fin 2 → Fin M → F) → (Fin M → F)), (∀ x : Fin 2 → Fin M → F, (∀ j : Fin 2, ∃ i : Fin M, x j i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0) → ∀ (A : Fin 2 → Fin R → Fin M → F) (C : Fin R → Fin M → F), (∀ x : Fin 2 → Fin M → F, ∀ o : Fin M, Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.prod (Finset.univ : Finset (Fin 2)) (fun j ↦ Finset.sum (Finset.univ : Finset (Fin M)) (fun i ↦ A j l i * x j i))) * C l o) = mul x o) → (20 * Q - 7) * M ≤ 10 * (Q - 1) * R := by
  intro F _ _ _ hQne2 Q
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hQ3 : 3 ≤ Q := by omega
  have hQne6 : Q ≠ 6 := no_field_card_six F
  -- Small-field helper (Q = 3, 4, 5): K = M, no peel-off
  by_cases hQ3eq : Fintype.card F = 3
  · apply small_field_case F hQ3 1 4 (13 / 250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · dsimp only; rw [hQ3eq]; push_cast
      have hsq : (107 / 100 : ℝ) < Real.sqrt (((3 : ℝ) - 1) * (989 / 1000 : ℝ) * (1 / 4 : ℝ) * ((20 * 3 - 7) / (10 * (3 - 1)) - 1 / 4)) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · dsimp only; rw [hQ3eq]
      have hr : (20 * ((3 : ℕ) : ℝ) - 7) / (10 * (((3 : ℕ) : ℝ) - 1)) = (53 : ℝ) / 20 := by norm_num
      have hb : ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = (1 : ℝ) / 4 := by norm_num
      rw [hr, hb]
      simpa using small_field_vol_Q3
  by_cases hQ4eq : Fintype.card F = 4
  · apply small_field_case F hQ3 3 10 (47 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · dsimp only; rw [hQ4eq]; push_cast
      have hsq : (137 / 100 : ℝ) < Real.sqrt (((4 : ℝ) - 1) * (989 / 1000 : ℝ) * (3 / 10 : ℝ) * ((20 * 4 - 7) / (10 * (4 - 1)) - 3 / 10)) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · dsimp only; rw [hQ4eq]
      have hr : (20 * ((4 : ℕ) : ℝ) - 7) / (10 * (((4 : ℕ) : ℝ) - 1)) = (73 : ℝ) / 30 := by norm_num
      have hb : ((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = (3 : ℝ) / 10 := by norm_num
      rw [hr, hb]
      simpa using small_field_vol_Q4
  by_cases hQ5eq : Fintype.card F = 5
  · apply small_field_case F hQ3 7 20 (23 / 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · dsimp only; rw [hQ5eq]; push_cast
      have hsq : (165 / 100 : ℝ) < Real.sqrt (((5 : ℝ) - 1) * (989 / 1000 : ℝ) * (7 / 20 : ℝ) * ((20 * 5 - 7) / (10 * (5 - 1)) - 7 / 20)) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · dsimp only; rw [hQ5eq]
      have hr : (20 * ((5 : ℕ) : ℝ) - 7) / (10 * (((5 : ℕ) : ℝ) - 1)) = (93 : ℝ) / 40 := by norm_num
      have hb : ((7 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = (7 : ℝ) / 20 := by norm_num
      rw [hr, hb]
      simpa using small_field_vol_Q5
  exact large_field_case F (by omega)

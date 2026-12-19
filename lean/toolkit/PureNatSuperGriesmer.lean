import Mathlib

/-!
# Pure-Nat Volume-to-Length Reduction for Universal Super-Griesmer Base Case (Q ≥ 7)

Proves pnp row `44e0a671d210` (L2 t2 r1 30p, defs `none`, Front 50 C bridge 2/2 for
`og-64c726bf6933`): for any `Q ≥ 7`, there exists `M0 : ℕ` such that for all `M ≥ M0` and
`R ≥ W` with `L = M / (2 * (Q - 1))` and `W = M + 57 * M / (20 * (Q - 1))`,
`Q ^ M ≤ Q ^ (R - W) * Q * M * Vol_Q(W, L)` implies `(20 * Q - 7) * M ≤ 10 * (Q - 1) * R`.

DMP / PDL IM frame (brick 2ju):
- COUNT: one Chernoff-binomial volume bound in pure `ℕ` using rational parameter `t = 1 / (2 * q^2)`
  (`q = Q - 1 ≥ 6`), plus one real exponential comparison via `Real.add_one_le_exp` and
  `Real.exp_one_lt_d9`.
- WHY-LINKS:
  1. Pure-`ℕ` Chernoff bound: `Vol_Q(W, L) * (2*q)^W ≤ (2*q + 1)^W * (2*q^2)^L` via `add_pow`.
  2. Floor-division gap: `10*q*R < (20*q+13)*M` implies `R - W + 31*k ≤ M` where `k = M / (20*q)`.
  3. Per-step base ratio: `2 * (272/100)^15 * (2*q^2)^10 ≤ (q+1)^31` for all `q ≥ 6`
     (checked for `q = 6, 7` by `norm_num` and for `q ≥ 8` via `(q+1)^31 ≥ q^11 * q^20 ≥ 8^11 * q^20`).
  4. Exponential beat: `2^k > B * (k + 1)` for `k ≥ 2 * B + 10`.
- BREAK ATTEMPT: at `Q = 6` (`q = 5`), `(6^31) / ((272/100)^15 * 1024 * 5^20) ≈ 1.89`,
  leaving no factor-of-2 headroom under the `exp(15)` relaxation; at `Q = 7` (`q = 6`), the
  exact base ratio is `> 12.8`, so `Q ≥ 7` is cleanly separated.

Created with AI assistance.
-/

namespace PureNatSuperGriesmer

lemma vol_chernoff_nat (q W L : ℕ) (hq : 1 ≤ q) :
    (Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j)) * (2 * q) ^ W ≤
      (2 * q + 1) ^ W * (2 * q ^ 2) ^ L := by
  rw [Finset.sum_mul]
  have h1 : ∀ j ∈ Finset.range (L + 1),
      Nat.choose W j * q ^ j * (2 * q) ^ W ≤
        if j ≤ W then Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ L else 0 := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjW : j ≤ W
    · simp only [hjW, ↓reduceIte]
      have hpow : (2 * q) ^ W = (2 * q) ^ (W - j) * (2 * q) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjW]
      have hpowL : (2 * q ^ 2) ^ L = (2 * q ^ 2) ^ j * (2 * q ^ 2) ^ (L - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjL]
      have hge1 : 1 ≤ (2 * q ^ 2) ^ (L - j) := Nat.one_le_pow _ _ (by positivity)
      have hq2 : q ^ j * (2 * q) ^ j = (2 * q ^ 2) ^ j := by
        rw [← mul_pow]
        congr 1
        ring
      calc Nat.choose W j * q ^ j * (2 * q) ^ W
          = Nat.choose W j * (2 * q) ^ (W - j) * (q ^ j * (2 * q) ^ j) := by rw [hpow]; ring
        _ = Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ j := by rw [hq2]
        _ = Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ j * 1 := by ring
        _ ≤ Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ j * (2 * q ^ 2) ^ (L - j) :=
            Nat.mul_le_mul_left _ hge1
        _ = Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ L := by rw [hpowL]; ring
    · simp only [hjW, ↓reduceIte]
      have h0 : Nat.choose W j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjW)
      simp [h0]
  calc Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j * (2 * q) ^ W)
      ≤ Finset.sum (Finset.range (L + 1))
          (fun j => if j ≤ W then Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ L else 0) :=
        Finset.sum_le_sum h1
    _ ≤ Finset.sum (Finset.range (W + 1))
          (fun j => Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ L) := by
        by_cases hLW : L ≤ W
        · have hsub : Finset.range (L + 1) ⊆ Finset.range (W + 1) :=
            Finset.range_mono (Nat.succ_le_succ hLW)
          calc Finset.sum (Finset.range (L + 1))
                (fun j => if j ≤ W then Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ L else 0)
              = Finset.sum (Finset.range (L + 1))
                  (fun j => Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ L) := by
                apply Finset.sum_congr rfl
                intro j hj
                have hjW : j ≤ W := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hLW
                simp [hjW]
            _ ≤ Finset.sum (Finset.range (W + 1))
                  (fun j => Nat.choose W j * (2 * q) ^ (W - j) * (2 * q ^ 2) ^ L) :=
                Finset.sum_le_sum_of_subset hsub
        · have hWL : W ≤ L := le_of_not_ge hLW
          have hsub : Finset.range (W + 1) ⊆ Finset.range (L + 1) :=
            Finset.range_mono (Nat.succ_le_succ hWL)
          rw [← Finset.sum_subset hsub]
          · apply le_of_eq
            apply Finset.sum_congr rfl
            intro j hj
            have hjW : j ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp [hjW]
          · intro j _ hjnot
            have : ¬ j ≤ W := fun h => hjnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
            simp [this]
    _ = (Finset.sum (Finset.range (W + 1)) (fun j => Nat.choose W j * (2 * q) ^ (W - j))) *
          (2 * q ^ 2) ^ L := by
        rw [Finset.sum_mul]
    _ = (2 * q + 1) ^ W * (2 * q ^ 2) ^ L := by
        congr 1
        have hbin := add_pow (1 : ℕ) (2 * q) W
        rw [add_comm 1 (2 * q)] at hbin
        rw [hbin]
        apply Finset.sum_congr rfl
        intro j _
        simp [Nat.cast_id]
        ring

lemma gap_le_M (q M R : ℕ) (hq : 1 ≤ q)
    (hWR : M + 57 * M / (20 * q) ≤ R)
    (hbad : ¬ (20 * (q + 1) - 7) * M ≤ 10 * q * R) :
    R - (M + 57 * M / (20 * q)) + 31 * (M / (20 * q)) ≤ M := by
  set W := M + 57 * M / (20 * q)
  set k := M / (20 * q)
  have h10 : 10 * q * R < (20 * q + 13) * M := by
    have : 20 * (q + 1) - 7 = 20 * q + 13 := by omega
    rw [this] at hbad
    omega
  have hmod : 57 * M ≤ 20 * q * (57 * M / (20 * q)) + 20 * q := by
    have hdiv := Nat.div_add_mod (57 * M) (20 * q)
    have hlt : 57 * M % (20 * q) < 20 * q := Nat.mod_lt _ (by omega)
    omega
  have hkM : 20 * q * k ≤ M := Nat.mul_div_le M (20 * q)
  have hW : 20 * q * W + 20 * q ≥ (20 * q + 57) * M := by
    have hmul : 20 * q * W = 20 * q * M + 20 * q * (57 * M / (20 * q)) := by
      dsimp [W]; ring
    nlinarith
  have hRW : 20 * q * (R - W) + 20 * q * W = 20 * q * R := by
    rw [← mul_add, Nat.sub_add_cancel hWR]
  have h31 : 20 * q * (31 * k) ≤ 31 * M := by nlinarith
  have hkey : 20 * q * (R - W + 31 * k) < 20 * q * (M + 1) := by
    have h20R : 20 * q * R + 2 ≤ (40 * q + 26) * M := by
      have : 20 * q * R = 2 * (10 * q * R) := by ring
      have : (40 * q + 26) * M = 2 * ((20 * q + 13) * M) := by ring
      omega
    have heq1 : 20 * q * (R - W + 31 * k) = 20 * q * (R - W) + 20 * q * (31 * k) := by ring
    have heq2 : 20 * q * (M + 1) = 20 * q * M + 20 * q := by ring
    have hstep : 20 * q * (R - W) + (20 * q + 57) * M + 2 ≤ (40 * q + 26) * M + 20 * q := by nlinarith
    have hexp : (20 * q + 57) * M = 20 * q * M + 57 * M := by ring
    have hexp2 : (40 * q + 26) * M = 40 * q * M + 26 * M := by ring
    have hstep2 : 20 * q * (R - W) + 31 * M + 2 ≤ 20 * q * M + 20 * q := by nlinarith
    omega
  have hlt : R - W + 31 * k < M + 1 := Nat.lt_of_mul_lt_mul_left hkey
  omega

lemma base_ratio_ge_two (q : ℕ) (hq : 6 ≤ q) :
    2 * ((272 / 100 : ℝ) ^ 15 * (2 * (q : ℝ) ^ 2) ^ 10) ≤ ((q : ℝ) + 1) ^ 31 := by
  have h1 : (272 / 100 : ℝ) ^ 15 * (2 : ℝ) ^ 10 ≤ (3400000000 : ℝ) := by norm_num
  have h2 : (2 * (q : ℝ) ^ 2) ^ 10 = (2 : ℝ) ^ 10 * (q : ℝ) ^ 20 := by ring
  rw [h2]
  have h3 : 2 * ((272 / 100 : ℝ) ^ 15 * ((2 : ℝ) ^ 10 * (q : ℝ) ^ 20)) ≤
      (6800000000 : ℝ) * (q : ℝ) ^ 20 := by
    have hq20 : 0 ≤ (q : ℝ) ^ 20 := by positivity
    nlinarith
  refine le_trans h3 ?_
  by_cases hq6 : q = 6
  · subst hq6; norm_num
  · by_cases hq7 : q = 7
    · subst hq7; norm_num
    · have hq8 : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 8 ≤ q)
      have hq11 : (6800000000 : ℝ) ≤ (q : ℝ) ^ 11 := by
        have h8 : (6800000000 : ℝ) ≤ (8 : ℝ) ^ 11 := by norm_num
        exact le_trans h8 (pow_le_pow_left₀ (by norm_num) hq8 11)
      have hq31 : (q : ℝ) ^ 31 ≤ ((q : ℝ) + 1) ^ 31 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 31
      calc (6800000000 : ℝ) * (q : ℝ) ^ 20
          ≤ (q : ℝ) ^ 11 * (q : ℝ) ^ 20 := by
            exact mul_le_mul_of_nonneg_right hq11 (by positivity)
        _ = (q : ℝ) ^ 31 := by ring
        _ ≤ ((q : ℝ) + 1) ^ 31 := hq31

lemma two_mul_add_two_le_two_pow (m : ℕ) (hm : 3 ≤ m) : 2 * m + 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ≤ 2 ^ n := by
      have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    calc 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by ring
      _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih h2
      _ = 2 ^ (n + 1) := by ring

lemma exp_beats_linear (B k : ℕ) (hk : 2 * B + 10 ≤ k) : B * (k + 1) < 2 ^ k := by
  set m := k / 2
  have hm3 : 3 ≤ m := by omega
  have hBm : B < m := by omega
  have hBpow : B < 2 ^ m := lt_trans hBm Nat.lt_two_pow_self
  have hk1 : k + 1 ≤ 2 * m + 2 := by omega
  have hkpow : k + 1 ≤ 2 ^ m := le_trans hk1 (two_mul_add_two_le_two_pow m hm3)
  have h2m : 2 * m ≤ k := by omega
  calc B * (k + 1)
      < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_lt_of_le hBpow hkpow (by positivity)
    _ = 2 ^ (2 * m) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h2m

end PureNatSuperGriesmer

theorem t_44e0a671d210 :
    ∀ (Q : Nat), 7 ≤ Q → ∃ M0 : Nat, ∀ (M R : Nat), M0 ≤ M →
      let L : Nat := M / (2 * (Q - 1));
      let W : Nat := M + 57 * M / (20 * (Q - 1));
      W ≤ R →
      Q ^ M ≤ Q ^ (R - W) * Q * M * Finset.sum (Finset.range (L + 1)) (fun j ↦ Nat.choose W j * (Q - 1) ^ j) →
      (20 * Q - 7) * M ≤ 10 * (Q - 1) * R := by
  intro Q hQ
  set q := Q - 1
  have hq6 : 6 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hQeq : Q = q + 1 := by omega
  set B : ℕ := Q * (20 * q) * 3 ^ 15 * (2 * q ^ 2) ^ 9 + 1
  refine ⟨20 * q * (2 * B + 10), ?_⟩
  intro M R hM0 L W hWR hvol
  by_contra hbad
  set k := M / (20 * q)
  have hkB : 2 * B + 10 ≤ k := by
    dsimp [k]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 20 * q)).mpr (by rw [mul_comm]; exact hM0)
  have hgap : R - W + 31 * k ≤ M := by
    have hbad' : ¬ (20 * (q + 1) - 7) * M ≤ 10 * q * R := by rwa [← hQeq]
    exact PureNatSuperGriesmer.gap_le_M q M R hq1 hWR hbad'
  have hQpow : Q ^ (R - W) * Q ^ (31 * k) ≤ Q ^ M := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) hgap
  have hQpos : 0 < Q ^ (R - W) := Nat.pow_pos (by omega)
  have hstep1 : Q ^ (31 * k) ≤ Q * M * Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j) := by
    have hcomb : Q ^ (R - W) * Q ^ (31 * k) ≤
        Q ^ (R - W) * (Q * M * Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j)) := by
      calc Q ^ (R - W) * Q ^ (31 * k) ≤ Q ^ M := hQpow
        _ ≤ Q ^ (R - W) * Q * M * Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j) := hvol
        _ = Q ^ (R - W) * (Q * M * Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j)) := by ring
    exact Nat.le_of_mul_le_mul_left hcomb hQpos
  have hcher := PureNatSuperGriesmer.vol_chernoff_nat q W L hq1
  have hstep2 : Q ^ (31 * k) * (2 * q) ^ W ≤ Q * M * ((2 * q + 1) ^ W * (2 * q ^ 2) ^ L) := by
    calc Q ^ (31 * k) * (2 * q) ^ W
        ≤ (Q * M * Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j)) * (2 * q) ^ W :=
          Nat.mul_le_mul_right _ hstep1
      _ = Q * M * ((Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j)) * (2 * q) ^ W) := by ring
      _ ≤ Q * M * ((2 * q + 1) ^ W * (2 * q ^ 2) ^ L) :=
          Nat.mul_le_mul_left _ hcher
  have hMlt_strict : M < 20 * q * (k + 1) := Nat.lt_mul_div_succ M (by omega : 0 < 20 * q)
  have hMlt : M ≤ 20 * q * (k + 1) := le_of_lt hMlt_strict
  have hLle : L ≤ 10 * k + 9 := by
    have hlt : M < 2 * q * (10 * k + 10) := by
      have heq : 20 * q * (k + 1) = 2 * q * (10 * k + 10) := by ring
      omega
    have hdiv : L < 10 * k + 10 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * q)).mpr (by rw [mul_comm]; exact hlt)
    omega
  have hWle : W ≤ (20 * q + 57) * (k + 1) := by
    have h57 : 57 * M / (20 * q) ≤ 57 * (k + 1) := by
      apply Nat.div_le_of_le_mul
      nlinarith
    dsimp [W]
    nlinarith
  have hstep2R : ((Q : ℝ) ^ 31) ^ k * ((2 * (q : ℝ)) ^ W) ≤
      (Q : ℝ) * (M : ℝ) * ((2 * (q : ℝ) + 1) ^ W * (2 * (q : ℝ) ^ 2) ^ L) := by
    have hcast : ((Q ^ (31 * k) * (2 * q) ^ W : ℕ) : ℝ) ≤
        ((Q * M * ((2 * q + 1) ^ W * (2 * q ^ 2) ^ L) : ℕ) : ℝ) := by
      exact_mod_cast hstep2
    push_cast at hcast
    rw [pow_mul] at hcast
    exact hcast
  have h2qWpos : (0 : ℝ) < (2 * (q : ℝ)) ^ W := by positivity
  have hdivR : ((Q : ℝ) ^ 31) ^ k ≤
      (Q : ℝ) * (M : ℝ) * ((1 + 1 / (2 * (q : ℝ))) ^ W * (2 * (q : ℝ) ^ 2) ^ L) := by
    have hfrac : ((2 * (q : ℝ) + 1) ^ W) / ((2 * (q : ℝ)) ^ W) = (1 + 1 / (2 * (q : ℝ))) ^ W := by
      rw [← div_pow]
      congr 1
      have h2qne : (2 * (q : ℝ)) ≠ 0 := by positivity
      field_simp
    have h1 := (le_div_iff₀ h2qWpos).mpr hstep2R
    calc ((Q : ℝ) ^ 31) ^ k
        ≤ (Q : ℝ) * (M : ℝ) * ((2 * (q : ℝ) + 1) ^ W * (2 * (q : ℝ) ^ 2) ^ L) / (2 * (q : ℝ)) ^ W := h1
      _ = (Q : ℝ) * (M : ℝ) * (((2 * (q : ℝ) + 1) ^ W / (2 * (q : ℝ)) ^ W) * (2 * (q : ℝ) ^ 2) ^ L) := by ring
      _ = (Q : ℝ) * (M : ℝ) * ((1 + 1 / (2 * (q : ℝ))) ^ W * (2 * (q : ℝ) ^ 2) ^ L) := by rw [hfrac]
  have hexpW : (1 + 1 / (2 * (q : ℝ))) ^ W ≤ ((272 / 100 : ℝ) ^ 15) ^ (k + 1) := by
    have h1 : 1 + 1 / (2 * (q : ℝ)) ≤ Real.exp (1 / (2 * (q : ℝ))) := by
      linarith [Real.add_one_le_exp (1 / (2 * (q : ℝ)))]
    have h2 : (1 + 1 / (2 * (q : ℝ))) ^ W ≤ (Real.exp (1 / (2 * (q : ℝ)))) ^ W :=
      pow_le_pow_left₀ (by positivity) h1 W
    rw [← Real.exp_nat_mul] at h2
    have hW_div : (W : ℝ) * (1 / (2 * (q : ℝ))) ≤ 15 * ((k : ℝ) + 1) := by
      have hWR' : (W : ℝ) ≤ (20 * (q : ℝ) + 57) * ((k : ℝ) + 1) := by exact_mod_cast hWle
      have hq6R : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq6
      have h2qpos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
      rw [mul_one_div, div_le_iff₀ h2qpos]
      nlinarith
    have h3 : Real.exp ((W : ℝ) * (1 / (2 * (q : ℝ)))) ≤ Real.exp (15 * ((k : ℝ) + 1)) :=
      Real.exp_le_exp.mpr hW_div
    have h4 : Real.exp (15 * ((k : ℝ) + 1)) = (Real.exp 1) ^ (15 * (k + 1)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have he : Real.exp 1 ≤ (272 / 100 : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h5 : (Real.exp 1) ^ (15 * (k + 1)) ≤ (272 / 100 : ℝ) ^ (15 * (k + 1)) :=
      pow_le_pow_left₀ (by positivity) he _
    exact le_trans h2 (le_trans h3 (by rw [h4, ← pow_mul]; exact h5))
  have hLpow : (2 * (q : ℝ) ^ 2) ^ L ≤ (2 * (q : ℝ) ^ 2) ^ 9 * ((2 * (q : ℝ) ^ 2) ^ 10) ^ k := by
    have hbase : (1 : ℝ) ≤ 2 * (q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      nlinarith
    calc (2 * (q : ℝ) ^ 2) ^ L
        ≤ (2 * (q : ℝ) ^ 2) ^ (10 * k + 9) := pow_le_pow_right₀ hbase hLle
      _ = (2 * (q : ℝ) ^ 2) ^ 9 * ((2 * (q : ℝ) ^ 2) ^ 10) ^ k := by
          rw [pow_add, pow_mul]; ring
  have hbase_ratio : 2 * ((272 / 100 : ℝ) ^ 15 * (2 * (q : ℝ) ^ 2) ^ 10) ≤ (Q : ℝ) ^ 31 := by
    have hQR : (Q : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hQeq
    rw [hQR]
    exact PureNatSuperGriesmer.base_ratio_ge_two q hq6
  set C : ℝ := (272 / 100 : ℝ) ^ 15 * (2 * (q : ℝ) ^ 2) ^ 10
  have hCpos : 0 < C := by positivity
  have hCpow : (2 : ℝ) ^ k * C ^ k ≤ ((Q : ℝ) ^ 31) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase_ratio k
  have hMleR : (M : ℝ) ≤ 20 * (q : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hMlt
  have h272le3 : (272 / 100 : ℝ) ^ 15 ≤ (3 : ℝ) ^ 15 :=
    pow_le_pow_left₀ (by positivity) (by norm_num) 15
  have hfinal : (2 : ℝ) ^ k * C ^ k ≤ (B : ℝ) * ((k : ℝ) + 1) * C ^ k := by
    have hBge : (Q : ℝ) * (20 * (q : ℝ)) * (272 / 100 : ℝ) ^ 15 * (2 * (q : ℝ) ^ 2) ^ 9 ≤ (B : ℝ) := by
      have hBR : (B : ℝ) = (Q : ℝ) * (20 * (q : ℝ)) * (3 : ℝ) ^ 15 * (2 * (q : ℝ) ^ 2) ^ 9 + 1 := by
        dsimp [B]; push_cast; ring
      rw [hBR]
      have hnn : 0 ≤ (Q : ℝ) * (20 * (q : ℝ)) * (2 * (q : ℝ) ^ 2) ^ 9 := by positivity
      nlinarith
    have h1 : ((Q : ℝ) ^ 31) ^ k ≤
        (Q : ℝ) * (20 * (q : ℝ) * ((k : ℝ) + 1)) *
          (((272 / 100 : ℝ) ^ 15) ^ (k + 1) * ((2 * (q : ℝ) ^ 2) ^ 9 * ((2 * (q : ℝ) ^ 2) ^ 10) ^ k)) := by
      refine le_trans hdivR ?_
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hMleR (by positivity)
      · exact mul_le_mul hexpW hLpow (by positivity) (by positivity)
      · positivity
      · positivity
    have h2 : (Q : ℝ) * (20 * (q : ℝ) * ((k : ℝ) + 1)) *
          (((272 / 100 : ℝ) ^ 15) ^ (k + 1) * ((2 * (q : ℝ) ^ 2) ^ 9 * ((2 * (q : ℝ) ^ 2) ^ 10) ^ k)) =
        ((Q : ℝ) * (20 * (q : ℝ)) * (272 / 100 : ℝ) ^ 15 * (2 * (q : ℝ) ^ 2) ^ 9) *
          ((k : ℝ) + 1) * C ^ k := by
      have hCpow_eq : C ^ k = ((272 / 100 : ℝ) ^ 15) ^ k * ((2 * (q : ℝ) ^ 2) ^ 10) ^ k := mul_pow _ _ k
      rw [hCpow_eq, pow_succ]
      ring
    calc (2 : ℝ) ^ k * C ^ k ≤ ((Q : ℝ) ^ 31) ^ k := hCpow
      _ ≤ ((Q : ℝ) * (20 * (q : ℝ)) * (272 / 100 : ℝ) ^ 15 * (2 * (q : ℝ) ^ 2) ^ 9) *
            ((k : ℝ) + 1) * C ^ k := by rw [← h2]; exact h1
      _ ≤ (B : ℝ) * ((k : ℝ) + 1) * C ^ k := by
          have hkC : 0 ≤ ((k : ℝ) + 1) * C ^ k := by positivity
          nlinarith
  have h2k_le : (2 : ℝ) ^ k ≤ (B : ℝ) * ((k : ℝ) + 1) :=
    le_of_mul_le_mul_right hfinal (pow_pos hCpos k)
  have h2k_gt : (B : ℝ) * ((k : ℝ) + 1) < (2 : ℝ) ^ k := by
    exact_mod_cast PureNatSuperGriesmer.exp_beats_linear B k hkB
  linarith

#print axioms t_44e0a671d210

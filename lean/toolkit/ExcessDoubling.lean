import Mathlib

/-!
# All-Order r-Tensor Asymptotic Excess Doubling from Punctured MRRW1

Proves pnp tier-2 certified-cut rows 459bb1608ec6 (piece 1 of 2, r = 3) and
014c5ddd40ae (piece 2 of 2, 4 <= r) of Front 50 C (189f29ee01c9, L2 t2 r1 30p, defs none).

DMP / PDL IM frame (brick 2jy, ExcessDoubling):
- COUNT: four self-contained bridges composed into one all-order r >= 3 theorem:
  1. Strict Griesmer superiority (strict_griesmer_superiority) via geom_sum2_mul in Int.
  2. Localized parabolic-tent Krawtchouk spectral gap (krawtchouk_spectral_gap) supported on
     [L - 8k + 1, L] with g(j) = t*(8k + 1 - t) / (Q - 1)^t, giving gap eps = 1.
  3. Pure-Nat + Real Chernoff volume-to-length reduction (vol_to_length_excess) with
     t = 1 / (Q - 1)^2 and (1 + 1/q)^W <= exp(2L) < 8^L, beating 8^(2k) < 256^k < Q.
  4. One-step code bound via Singleton (W <= D + M - 1 <= R) + all-order r-tensor peel-off
     induction from base case r = 2 (M <= R) using ceiling distance D = ceil(N_{r-2}*M / K_{r-2}).
- WHY-LINKS:
  - Every r-tensor peel-off at nonzero u in F^M yields an (r-1)-tensor of rank |supp(A_0 u)|.
  - Exact telescoping (a + b) * ((a + b)^m - a^m) + a * b * a^(m-1) = (a + b)^(m+1) - a^(m+1)
    eliminates rounding loss in the inductive lift.
- BREAK ATTEMPT: at k = 1, 2k - 1 = k = 1, so strict Griesmer superiority is an equality
  (hence 2 <= k is tight); at Q < 256^k, the per-step Chernoff ratio Q / 8^(2k) drops below 4^k.

Created with AI assistance.
-/

namespace ExcessDoubling

section StrictGriesmer

lemma strict_griesmer_superiority (r k Q : ℕ) (hr : 3 ≤ r) (hk : 2 ≤ k) (hQ : 2 ≤ Q) :
    (2 * k - 1) * k ^ (r - 2) * (Q ^ (r - 1) - (Q - 1) ^ (r - 1)) <
      (k * (Q - 1) + (2 * k - 1)) ^ (r - 1) - (k * (Q - 1)) ^ (r - 1) := by
  set n : ℕ := r - 1
  have hn : 2 ≤ n := by omega
  have hr2 : r - 2 = n - 1 := by omega
  rw [hr2]
  have hQ1 : Q - 1 ≤ Q := Nat.sub_le Q 1
  have hpowQ : (Q - 1) ^ n ≤ Q ^ n := Nat.pow_le_pow_left hQ1 n
  have hpowK : (k * (Q - 1)) ^ n ≤ (k * (Q - 1) + (2 * k - 1)) ^ n :=
    Nat.pow_le_pow_left (Nat.le_add_right _ _) n
  have h1Q : 1 ≤ Q := by omega
  have h12k : 1 ≤ 2 * k := by omega
  zify [hpowQ, hpowK, h1Q, h12k]
  set qz : ℤ := (Q : ℤ)
  set kz : ℤ := (k : ℤ)
  set a : ℤ := kz * (qz - 1)
  set b : ℤ := 2 * kz - 1
  have hb_pos : (0 : ℤ) < b := by omega
  have ha_pos : (0 : ℤ) < a := by
    have : (1 : ℤ) ≤ qz - 1 := by omega
    nlinarith
  have hlt_ab : a + kz < a + b := by omega
  have hgeom1 : qz ^ n - (qz - 1) ^ n =
      ∑ i ∈ Finset.range n, qz ^ i * (qz - 1) ^ (n - 1 - i) := by
    have h := geom_sum₂_mul qz (qz - 1) n
    have hsub : qz - (qz - 1) = 1 := by ring
    rw [hsub, mul_one] at h
    exact h.symm
  have hgeom2 : (a + b) ^ n - a ^ n =
      b * ∑ i ∈ Finset.range n, (a + b) ^ i * a ^ (n - 1 - i) := by
    have h := geom_sum₂_mul (a + b) a n
    have hsub : (a + b) - a = b := by ring
    rw [hsub] at h
    linarith
  rw [hgeom1, hgeom2]
  have hlhs : b * kz ^ (n - 1) * ∑ i ∈ Finset.range n, qz ^ i * (qz - 1) ^ (n - 1 - i) =
      b * ∑ i ∈ Finset.range n, (a + kz) ^ i * a ^ (n - 1 - i) := by
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ n - 1 := by
      have := Finset.mem_range.mp hi
      omega
    have hsplit : kz ^ (n - 1) = kz ^ i * kz ^ (n - 1 - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have ha_eq : a + kz = kz * qz := by dsimp [a]; ring
    rw [hsplit, ha_eq, mul_pow, mul_pow]
    ring
  rw [hlhs]
  apply mul_lt_mul_of_pos_left _ hb_pos
  apply Finset.sum_lt_sum
  · intro i _
    have h1 : (a + kz) ^ i ≤ (a + b) ^ i :=
      pow_le_pow_left₀ (by linarith) (le_of_lt hlt_ab) i
    have h2 : (0 : ℤ) ≤ a ^ (n - 1 - i) := pow_nonneg (le_of_lt ha_pos) _
    exact mul_le_mul_of_nonneg_right h1 h2
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    have h2 : (0 : ℤ) < a ^ (n - 1 - 1) := pow_pos ha_pos _
    simpa only [pow_one] using mul_lt_mul_of_pos_right hlt_ab h2

end StrictGriesmer

section SpectralGap

lemma pow_ge_mul_16 (k : ℕ) (hk : 1 ≤ k) : 16 * k ≤ 256 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m' =>
      have hm : 1 ≤ m' + 1 := by omega
      have h := ih hm
      calc 16 * (m' + 1 + 1) ≤ 16 * (m' + 1) * 2 := by omega
        _ ≤ 256 ^ (m' + 1) * 256 := Nat.mul_le_mul h (by norm_num)
        _ = 256 ^ (m' + 1 + 1) := by ring

lemma krawtchouk_spectral_gap (k Q : ℕ) (hk : 1 ≤ k) (hQ : 256 ^ k + 16 ≤ Q) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D →
      let L : ℕ := D / (Q - 1)
      let W : ℕ := D + (8 * k - 1) * L / (2 * k)
      L ≤ W ∧ Q * L ≤ (Q - 1) * W ∧
      ∃ g : ℕ → ℚ,
        (∀ j : ℕ, 0 ≤ g j) ∧
        (∀ j : ℕ, L + 1 ≤ j → g j = 0) ∧
        (∃ j : ℕ, j ≤ L ∧ 0 ≤ g j ∧ g j ≠ 0) ∧
        (∀ j : ℕ, j ≤ L →
          let q : ℚ := (Q : ℚ)
          (1 : ℚ) * g j ≤
            (q * (D : ℚ) - (q - 1) * (W : ℚ) + (j : ℚ) * (q - 2)) * g j +
            (if j = 0 then 0 else (j : ℚ) * g (j - 1)) +
            (q - 1) * ((W - j : ℕ) : ℚ) * g (j + 1)) := by
  refine ⟨256 * k * k * Q + 16 * k * Q, ?_⟩
  intro D hD
  set p : ℕ := Q - 1
  have hp_ge : 16 * k + 15 ≤ p := by
    have := pow_ge_mul_16 k hk
    omega
  have hp_pos : 0 < p := by omega
  have hQp : Q = p + 1 := by omega
  set L : ℕ := D / p
  set W : ℕ := D + (8 * k - 1) * L / (2 * k)
  have hL_le_D : L ≤ D := Nat.div_le_self D p
  have hL_le_W : L ≤ W := le_trans hL_le_D (Nat.le_add_right _ _)
  have hL_le_div : L ≤ (8 * k - 1) * L / (2 * k) := by
    have : 2 * k * L ≤ (8 * k - 1) * L := Nat.mul_le_mul_right L (by omega)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by simpa [mul_comm] using this)
  have hQL_le : Q * L ≤ p * W := by
    have h1 : p * L ≤ D := Nat.mul_div_le D p
    have h3 : D + L ≤ W := Nat.add_le_add_left hL_le_div D
    calc Q * L = p * L + L := by rw [hQp]; ring
      _ ≤ D + L := Nat.add_le_add_right h1 L
      _ ≤ W := h3
      _ ≤ p * W := Nat.le_mul_of_pos_left W hp_pos
  refine ⟨hL_le_W, hQL_le, ?_⟩
  set m : ℕ := 8 * k
  have hm_pos : 1 ≤ m := by omega
  have hL_ge : m + 2 ≤ L := by
    have hmul : p * (m + 2) ≤ D := by
      have hm16 : m + 2 ≤ 16 * k := by omega
      have h1 : p * (m + 2) ≤ Q * (16 * k) := Nat.mul_le_mul (by omega) hm16
      have h2 : Q * (16 * k) = 16 * k * Q := by ring
      omega
    exact (Nat.le_div_iff_mul_le hp_pos).mpr (by simpa [mul_comm] using hmul)
  let g : ℕ → ℚ := fun j =>
    if L - m + 1 ≤ j ∧ j ≤ L then
      let t : ℕ := j + m - L
      ((t * (m + 1 - t) : ℕ) : ℚ) / ((p : ℚ) ^ t)
    else 0
  have hg_nonneg : ∀ j, 0 ≤ g j := by
    intro j
    dsimp [g]
    split_ifs <;> positivity
  have hg_zero : ∀ j, L + 1 ≤ j → g j = 0 := by
    intro j hj
    dsimp [g]
    have hnot : ¬ (L - m + 1 ≤ j ∧ j ≤ L) := by omega
    simp only [hnot, ↓reduceIte]
  have hg_pos_L : 0 < g L := by
    dsimp [g]
    have hcond : L - m + 1 ≤ L ∧ L ≤ L := by omega
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    have ht : L + m - L = m := by omega
    rw [ht]
    have h1 : m + 1 - m = 1 := by omega
    rw [h1, mul_one]
    have hm0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos
    positivity
  refine ⟨g, hg_nonneg, hg_zero, ⟨L, le_rfl, le_of_lt hg_pos_L, ne_of_gt hg_pos_L⟩, ?_⟩
  intro j hjL
  dsimp only
  by_cases hsupp : L - m + 1 ≤ j
  · set t : ℕ := j + m - L
    have ht1 : 1 ≤ t := by omega
    have htm : t ≤ m := by omega
    have hne0 : j ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    have hgj : g j = ((t * (m + 1 - t) : ℕ) : ℚ) / ((p : ℚ) ^ t) := by
      dsimp [g]; simp [hsupp, hjL, t]
    have hgj_prev : g (j - 1) = (((t - 1) * (m + 1 - (t - 1)) : ℕ) : ℚ) / ((p : ℚ) ^ (t - 1)) := by
      dsimp [g]
      by_cases h1 : t = 1
      · have hnot : ¬ (L - m + 1 ≤ j - 1 ∧ j - 1 ≤ L) := by omega
        simp only [hnot, ↓reduceIte, h1, Nat.sub_self, zero_mul, Nat.cast_zero, zero_div]
      · have hcond : L - m + 1 ≤ j - 1 ∧ j - 1 ≤ L := by omega
        have ht' : j - 1 + m - L = t - 1 := by omega
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte, ht']
    have hgj_next : g (j + 1) = (((t + 1) * (m + 1 - (t + 1)) : ℕ) : ℚ) / ((p : ℚ) ^ (t + 1)) := by
      dsimp [g]
      by_cases h1 : t = m
      · have hnot : ¬ (L - m + 1 ≤ j + 1 ∧ j + 1 ≤ L) := by omega
        simp only [hnot, ↓reduceIte, h1, Nat.sub_self, mul_zero, Nat.cast_zero, zero_div]
      · have hcond : L - m + 1 ≤ j + 1 ∧ j + 1 ≤ L := by omega
        have ht' : j + 1 + m - L = t + 1 := by omega
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte, ht']
    rw [hgj, hgj_prev, hgj_next]
    have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos
    have hpt_pos : (0 : ℚ) < (p : ℚ) ^ t := pow_pos hpQ t
    have hQq : (Q : ℚ) = (p : ℚ) + 1 := by exact_mod_cast hQp
    have hpt_prev : (p : ℚ) ^ t = (p : ℚ) ^ (t - 1) * (p : ℚ) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht1]
      rw [pow_succ]
    have hpt_next : (p : ℚ) ^ (t + 1) = (p : ℚ) ^ t * (p : ℚ) := by rw [pow_succ]
    set T : ℚ := ((t * (m + 1 - t) : ℕ) : ℚ)
    set A : ℚ := (((t - 1) * (m + 1 - (t - 1)) : ℕ) : ℚ)
    set B : ℚ := (((t + 1) * (m + 1 - (t + 1)) : ℕ) : ℚ)
    suffices hcleared :
        T ≤ ((Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) + (j : ℚ) * ((Q : ℚ) - 2)) * T +
          (j : ℚ) * (p : ℚ) * A + ((W - j : ℕ) : ℚ) * B by
      have h1 : (1 : ℚ) * (T / (p : ℚ) ^ t) = T / (p : ℚ) ^ t := one_mul _
      have h2 :
          ((Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) + (j : ℚ) * ((Q : ℚ) - 2)) * (T / (p : ℚ) ^ t) +
          (j : ℚ) * (A / (p : ℚ) ^ (t - 1)) +
          ((Q : ℚ) - 1) * ((W - j : ℕ) : ℚ) * (B / (p : ℚ) ^ (t + 1)) =
          (((Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) + (j : ℚ) * ((Q : ℚ) - 2)) * T +
            (j : ℚ) * (p : ℚ) * A + ((W - j : ℕ) : ℚ) * B) / (p : ℚ) ^ t := by
        rw [hQq, hpt_next]
        have hpne : (p : ℚ) ≠ 0 := ne_of_gt hpQ
        have hptne : (p : ℚ) ^ t ≠ 0 := ne_of_gt hpt_pos
        have hptpne : (p : ℚ) ^ (t - 1) ≠ 0 := ne_of_gt (pow_pos hpQ (t - 1))
        field_simp [hpne, hptne, hptpne]
        rw [hpt_prev]
        ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right hcleared (le_of_lt hpt_pos)
    have hAB_sum : A + B = 2 * T - 2 := by
      dsimp [T, A, B]
      have h1 : m + 1 - (t - 1) = m + 2 - t := by omega
      have h2 : m + 1 - (t + 1) = m - t := by omega
      rw [h1, h2]
      have ht_lem1 : t ≤ m + 1 := by omega
      have ht_lem2 : t ≤ m + 2 := by omega
      push_cast [Nat.cast_sub ht1, Nat.cast_sub htm, Nat.cast_sub ht_lem1, Nat.cast_sub ht_lem2]
      ring
    have hT_ge_m : (m : ℚ) ≤ T := by
      dsimp [T]
      have hnat : m ≤ t * (m + 1 - t) := by
        have heq : t * (m + 1 - t) = m + (t - 1) * (m - t) := by
          zify [ht1, htm, (by omega : t ≤ m + 1)]
          ring
        omega
      exact_mod_cast hnat
    have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
    have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
    have hT_pos : 0 < T := lt_of_lt_of_le (by exact_mod_cast hm_pos) hT_ge_m
    have hW_sub_j : (D : ℚ) ≤ ((W - j : ℕ) : ℚ) := by
      have hDL : D + L ≤ W := Nat.add_le_add_left hL_le_div D
      have hnat : D ≤ W - j := by omega
      exact_mod_cast hnat
    have hjp_ge : (D : ℚ) - ((m + 1 : ℕ) : ℚ) * (p : ℚ) ≤ (j : ℚ) * (p : ℚ) := by
      have hD_lt : D < p * L + p := by
        have hda := Nat.div_add_mod D p
        have hml := Nat.mod_lt D hp_pos
        have : p * L = p * (D / p) := rfl
        omega
      have hj_ge : L - m ≤ j := by omega
      have hnat : D ≤ j * p + (m + 1) * p := by
        have h1 : p * (L - m) ≤ p * j := Nat.mul_le_mul_left p hj_ge
        have h2 : p * L ≤ p * (L - m) + p * m := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left p (by omega)
        have h3 : p * j = j * p := mul_comm p j
        have h4 : p * m + p = (m + 1) * p := by ring
        omega
      have hq : (D : ℚ) ≤ (j : ℚ) * (p : ℚ) + ((m + 1 : ℕ) : ℚ) * (p : ℚ) := by exact_mod_cast hnat
      linarith only [hq]
    have h2kpW : (2 * k : ℚ) * (p : ℚ) * (W : ℚ) ≤ (2 * k * (p : ℚ) + 8 * k - 1) * (D : ℚ) := by
      have h1 : 2 * k * ((8 * k - 1) * L / (2 * k)) ≤ (8 * k - 1) * L :=
        Nat.mul_div_le ((8 * k - 1) * L) (2 * k)
      have h2 : p * L ≤ D := Nat.mul_div_le D p
      have hnat : 2 * k * p * W ≤ 2 * k * p * D + (8 * k - 1) * D := by
        have h3 : 2 * k * p * ((8 * k - 1) * L / (2 * k)) =
            p * (2 * k * ((8 * k - 1) * L / (2 * k))) := by ring
        have h4 : p * (2 * k * ((8 * k - 1) * L / (2 * k))) ≤ p * ((8 * k - 1) * L) :=
          Nat.mul_le_mul_left p h1
        have h5 : p * ((8 * k - 1) * L) = (8 * k - 1) * (p * L) := by ring
        have h6 : (8 * k - 1) * (p * L) ≤ (8 * k - 1) * D := Nat.mul_le_mul_left (8 * k - 1) h2
        have hWdef : W = D + (8 * k - 1) * L / (2 * k) := rfl
        rw [hWdef, mul_add]
        omega
      have hq : ((2 * k * p * W : ℕ) : ℚ) ≤ ((2 * k * p * D + (8 * k - 1) * D : ℕ) : ℚ) := by
        exact_mod_cast hnat
      have h8k : 1 ≤ 8 * k := by omega
      push_cast [Nat.cast_sub h8k] at hq
      linarith only [hq]
    have h2kp_pos : (0 : ℚ) < 2 * (k : ℚ) * (p : ℚ) := by
      have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hoff : ((D : ℚ) - ((m + 1 : ℕ) : ℚ) * (p : ℚ)) * (2 * T - 2) ≤
        (j : ℚ) * (p : ℚ) * A + ((W - j : ℕ) : ℚ) * B := by
      have hB_lb : ((D : ℚ) - ((m + 1 : ℕ) : ℚ) * (p : ℚ)) ≤ ((W - j : ℕ) : ℚ) := by
        have hnn : (0 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) * (p : ℚ) := by positivity
        linarith only [hW_sub_j, hnn]
      calc ((D : ℚ) - ((m + 1 : ℕ) : ℚ) * (p : ℚ)) * (2 * T - 2)
          = ((D : ℚ) - ((m + 1 : ℕ) : ℚ) * (p : ℚ)) * (A + B) := by rw [hAB_sum]
        _ = ((D : ℚ) - ((m + 1 : ℕ) : ℚ) * (p : ℚ)) * A +
            ((D : ℚ) - ((m + 1 : ℕ) : ℚ) * (p : ℚ)) * B := by ring
        _ ≤ (j : ℚ) * (p : ℚ) * A + ((W - j : ℕ) : ℚ) * B :=
            add_le_add (mul_le_mul_of_nonneg_right hjp_ge hA_nonneg)
              (mul_le_mul_of_nonneg_right hB_lb hB_nonneg)
    have hdiag :
        ((-4 * (k : ℚ) * (p : ℚ) + (p : ℚ) - 2 * (k : ℚ)) * (D : ℚ) -
          2 * (k : ℚ) * ((p : ℚ) - 1) * ((m + 1 : ℕ) : ℚ) * (p : ℚ)) ≤
        2 * (k : ℚ) * (p : ℚ) *
          ((Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) + (j : ℚ) * ((Q : ℚ) - 2)) := by
      rw [hQq]
      have hp1_nonneg : (0 : ℚ) ≤ (p : ℚ) - 1 := by
        have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pos
        linarith only [this]
      have hjp1 : ((p : ℚ) - 1) * ((D : ℚ) - ((m + 1 : ℕ) : ℚ) * (p : ℚ)) ≤
          ((p : ℚ) - 1) * ((j : ℚ) * (p : ℚ)) :=
        mul_le_mul_of_nonneg_left hjp_ge hp1_nonneg
      have h2k_nonneg : (0 : ℚ) ≤ 2 * (k : ℚ) := by positivity
      have h2k_jp1 := mul_le_mul_of_nonneg_left hjp1 h2k_nonneg
      have hp_W := mul_le_mul_of_nonneg_left h2kpW (le_of_lt hpQ)
      linarith only [h2k_jp1, hp_W]
    suffices hfinal :
        2 * (k : ℚ) * (p : ℚ) * T ≤
        2 * (k : ℚ) * (p : ℚ) *
          (((Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) + (j : ℚ) * ((Q : ℚ) - 2)) * T +
            (j : ℚ) * (p : ℚ) * A + ((W - j : ℕ) : ℚ) * B) by
      exact le_of_mul_le_mul_left hfinal h2kp_pos
    have hdiagT := mul_le_mul_of_nonneg_right hdiag (le_of_lt hT_pos)
    have hoff2kp := mul_le_mul_of_nonneg_left hoff (le_of_lt h2kp_pos)
    have hcomb :
        2 * (k : ℚ) * (p : ℚ) * T ≤
        ((-4 * (k : ℚ) * (p : ℚ) + (p : ℚ) - 2 * (k : ℚ)) * (D : ℚ) -
          2 * (k : ℚ) * ((p : ℚ) - 1) * ((m + 1 : ℕ) : ℚ) * (p : ℚ)) * T +
        2 * (k : ℚ) * (p : ℚ) * (((D : ℚ) - ((m + 1 : ℕ) : ℚ) * (p : ℚ)) * (2 * T - 2)) := by
      have hm_eq : (m : ℚ) = 8 * (k : ℚ) := by dsimp [m]; push_cast; ring
      have hm1_eq : ((m + 1 : ℕ) : ℚ) = 8 * (k : ℚ) + 1 := by dsimp [m]; push_cast; ring
      rw [hm1_eq]
      have hk_ge1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have hp_geQ : 16 * (k : ℚ) + 15 ≤ (p : ℚ) := by exact_mod_cast hp_ge
      have hD_geQ : 256 * (k : ℚ) * (k : ℚ) * (p : ℚ) + 16 * (k : ℚ) * (p : ℚ) ≤ (D : ℚ) := by
        have hnat : 256 * k * k * p + 16 * k * p ≤ D := by
          have : 256 * k * k * p ≤ 256 * k * k * Q := Nat.mul_le_mul_left _ (by omega)
          have : 16 * k * p ≤ 16 * k * Q := Nat.mul_le_mul_left _ (by omega)
          omega
        exact_mod_cast hnat
      have hT_ge8k : 8 * (k : ℚ) ≤ T := by linarith only [hT_ge_m, hm_eq]
      have hD_nn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
      have hp_nn : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
      have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      have h1 : 4 * (k : ℚ) * (p : ℚ) * (D : ℚ) ≤ (1 / 2) * (p : ℚ) * (D : ℚ) * T := by
        have hpd_nn : (0 : ℚ) ≤ (p : ℚ) * (D : ℚ) := mul_nonneg hp_nn hD_nn
        have := mul_le_mul_of_nonneg_left hT_ge8k hpd_nn
        linarith only [this]
      have h2 : 2 * (k : ℚ) * (D : ℚ) * T ≤ (1 / 8) * (p : ℚ) * (D : ℚ) * T := by
        have hkp : 2 * (k : ℚ) ≤ (1 / 8) * (p : ℚ) := by linarith only [hp_geQ]
        have hdt_nn : (0 : ℚ) ≤ (D : ℚ) * T := mul_nonneg hD_nn (le_of_lt hT_pos)
        have := mul_le_mul_of_nonneg_right hkp hdt_nn
        linarith only [this]
      have h3 : 2 * (k : ℚ) * (p : ℚ) * (8 * (k : ℚ) + 1) * (3 * (p : ℚ)) + 2 * (k : ℚ) * (p : ℚ) ≤
          (3 / 8) * (p : ℚ) * (D : ℚ) := by
        have hD_mul := mul_le_mul_of_nonneg_left hD_geQ hp_nn
        have hkp1 : (k : ℚ) * (p : ℚ) ≤ (k : ℚ) * (k : ℚ) * (p : ℚ) * (p : ℚ) := by
          have h1k : (1 : ℚ) ≤ (k : ℚ) * (p : ℚ) := by nlinarith only [hk_ge1, hp_geQ]
          have := mul_le_mul_of_nonneg_left h1k (mul_nonneg hk_nn hp_nn)
          linarith only [this]
        have hkp2_nn : (0 : ℚ) ≤ (p : ℚ) ^ 2 * (k : ℚ) ^ 2 := by positivity
        ring_nf at hD_mul hkp1 ⊢
        linarith only [hD_mul, hkp1, hkp2_nn]
      have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hT_pos)
      have h5 : (0 : ℚ) ≤ 2 * (k : ℚ) * (p : ℚ) * (8 * (k : ℚ) + 1) * (T + 2 * (p : ℚ)) := by
        positivity
      ring_nf at h1 h2 h4 h5 ⊢
      linarith only [h1, h2, h4, h5]
    linarith only [hcomb, hdiagT, hoff2kp]
  · have hgj0 : g j = 0 := by
      dsimp [g]
      have hnot : ¬ (L - m + 1 ≤ j ∧ j ≤ L) := by omega
      simp only [hnot, ↓reduceIte]
    rw [hgj0]
    simp only [mul_zero, zero_add]
    have h1 : 0 ≤ (if j = 0 then (0 : ℚ) else (j : ℚ) * g (j - 1)) := by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (hg_nonneg _)
    have h2 : 0 ≤ ((Q : ℚ) - 1) * ((W - j : ℕ) : ℚ) * g (j + 1) := by
      have : (0 : ℚ) ≤ (Q : ℚ) - 1 := by
        have : (1 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast (by omega : 1 ≤ Q)
        linarith only [this]
      exact mul_nonneg (mul_nonneg this (Nat.cast_nonneg _)) (hg_nonneg _)
    linarith only [h1, h2]

end SpectralGap

section VolToLength

lemma vol_chernoff_q (q W L : ℕ) (hq : 1 ≤ q) :
    (Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j)) * q ^ W ≤
      (q + 1) ^ W * (q ^ 2) ^ L := by
  rw [Finset.sum_mul]
  have h1 : ∀ j ∈ Finset.range (L + 1),
      Nat.choose W j * q ^ j * q ^ W ≤
        if j ≤ W then Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ L else 0 := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjW : j ≤ W
    · simp only [hjW, ↓reduceIte]
      have hpow : q ^ W = q ^ (W - j) * q ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjW]
      have hpowL : (q ^ 2) ^ L = (q ^ 2) ^ j * (q ^ 2) ^ (L - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjL]
      have hge1 : 1 ≤ (q ^ 2) ^ (L - j) := Nat.one_le_pow _ _ (by positivity)
      have hq2 : q ^ j * q ^ j = (q ^ 2) ^ j := by
        rw [← mul_pow, sq]
      calc Nat.choose W j * q ^ j * q ^ W
          = Nat.choose W j * q ^ (W - j) * (q ^ j * q ^ j) := by rw [hpow]; ring
        _ = Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ j := by rw [hq2]
        _ = Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ j * 1 := by ring
        _ ≤ Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ j * (q ^ 2) ^ (L - j) :=
            Nat.mul_le_mul_left _ hge1
        _ = Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ L := by rw [hpowL]; ring
    · simp only [hjW, ↓reduceIte]
      have h0 : Nat.choose W j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjW)
      simp [h0]
  calc Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j * q ^ W)
      ≤ Finset.sum (Finset.range (L + 1))
          (fun j => if j ≤ W then Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ L else 0) :=
        Finset.sum_le_sum h1
    _ ≤ Finset.sum (Finset.range (W + 1))
          (fun j => Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ L) := by
        by_cases hLW : L ≤ W
        · have hsub : Finset.range (L + 1) ⊆ Finset.range (W + 1) :=
            Finset.range_mono (Nat.succ_le_succ hLW)
          calc Finset.sum (Finset.range (L + 1))
                (fun j => if j ≤ W then Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ L else 0)
              = Finset.sum (Finset.range (L + 1))
                  (fun j => Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ L) := by
                apply Finset.sum_congr rfl
                intro j hj
                have hjW : j ≤ W := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hLW
                simp [hjW]
            _ ≤ Finset.sum (Finset.range (W + 1))
                  (fun j => Nat.choose W j * q ^ (W - j) * (q ^ 2) ^ L) :=
                Finset.sum_le_sum_of_subset hsub
        · have hWL : W ≤ L := Nat.le_of_lt (Nat.lt_of_not_ge hLW)
          have hsub : Finset.range (W + 1) ⊆ Finset.range (L + 1) :=
            Finset.range_mono (Nat.succ_le_succ hWL)
          rw [← Finset.sum_subset hsub]
          · apply le_of_eq
            apply Finset.sum_congr rfl
            intro j hj
            have hjW : j ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp [hjW]
          · intro j _ hjnot
            have : ¬ j ≤ W := by
              intro hle
              exact hjnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
            simp [this]
    _ = (Finset.sum (Finset.range (W + 1)) (fun j => Nat.choose W j * q ^ (W - j))) * (q ^ 2) ^ L := by
        rw [Finset.sum_mul]
    _ = (q + 1) ^ W * (q ^ 2) ^ L := by
        congr 1
        have hbin := add_pow 1 q W
        rw [add_comm 1 q] at hbin
        rw [hbin]
        apply Finset.sum_congr rfl
        intro j _
        simp [mul_comm]

lemma vol_le_eight_pow (q W L : ℕ) (hq : 1 ≤ q) (hW : W ≤ 2 * q * L) :
    Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j) ≤
      8 ^ L * (q + 1) ^ (2 * L) := by
  have hch := vol_chernoff_q q W L hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hchR : ((Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j) : ℕ) : ℝ) *
      (q : ℝ) ^ W ≤ ((q + 1 : ℕ) : ℝ) ^ W * ((q ^ 2 : ℕ) : ℝ) ^ L := by
    exact_mod_cast hch
  have hdiv : (((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ W ≤ (8 : ℝ) ^ L := by
    have h1 : ((q + 1 : ℕ) : ℝ) / (q : ℝ) = 1 + 1 / (q : ℝ) := by
      push_cast
      field_simp [ne_of_gt hqR]
    rw [h1]
    have h2 : 1 + 1 / (q : ℝ) ≤ Real.exp (1 / (q : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (q : ℝ))]
    have h3 : (1 + 1 / (q : ℝ)) ^ W ≤ (Real.exp (1 / (q : ℝ))) ^ W :=
      pow_le_pow_left₀ (by positivity) h2 W
    have h4 : (Real.exp (1 / (q : ℝ))) ^ W = Real.exp ((W : ℝ) / (q : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h5 : (W : ℝ) / (q : ℝ) ≤ 2 * (L : ℝ) := by
      rw [div_le_iff₀ hqR]
      have hWR : (W : ℝ) ≤ 2 * (q : ℝ) * (L : ℝ) := by exact_mod_cast hW
      linarith only [hWR]
    have h6 : Real.exp ((W : ℝ) / (q : ℝ)) ≤ Real.exp (2 * (L : ℝ)) :=
      Real.exp_le_exp.mpr h5
    have h7 : Real.exp (2 * (L : ℝ)) = (Real.exp 1 ^ 2) ^ L := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      ring
    have h8 : Real.exp 1 ^ 2 ≤ (8 : ℝ) := by
      have hexp : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
      nlinarith only [hexp, hexp0]
    have h9 : (Real.exp 1 ^ 2) ^ L ≤ (8 : ℝ) ^ L :=
      pow_le_pow_left₀ (by positivity) h8 L
    linarith only [h3, h4, h6, h7, h9]
  have hqw_pos : (0 : ℝ) < (q : ℝ) ^ W := pow_pos hqR W
  have hvolR : ((Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j) : ℕ) : ℝ) ≤
      (8 : ℝ) ^ L * ((q + 1 : ℕ) : ℝ) ^ (2 * L) := by
    have hq2 : ((q ^ 2 : ℕ) : ℝ) ^ L ≤ ((q + 1 : ℕ) : ℝ) ^ (2 * L) := by
      have hnat : (q ^ 2) ^ L ≤ (q + 1) ^ (2 * L) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_succ q) (2 * L)
      exact_mod_cast hnat
    have hstep :
        ((Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j) : ℕ) : ℝ) ≤
        (((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ W * ((q ^ 2 : ℕ) : ℝ) ^ L := by
      have hle := (le_div_iff₀ hqw_pos).mpr hchR
      rw [div_pow, ← mul_div_right_comm]
      exact hle
    calc ((Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j) : ℕ) : ℝ)
        ≤ (((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ W * ((q ^ 2 : ℕ) : ℝ) ^ L := hstep
      _ ≤ (8 : ℝ) ^ L * ((q + 1 : ℕ) : ℝ) ^ (2 * L) :=
          mul_le_mul hdiv hq2 (by positivity) (by positivity)
  exact_mod_cast hvolR

lemma pow_two_gt_succ (n : ℕ) (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => norm_num
      | succ m'' =>
        have h := ih (by omega)
        have h2 : 2 ^ (m'' + 2 + 1) = 2 ^ (m'' + 2) * 2 := pow_succ 2 (m'' + 2)
        omega

lemma pow_four_gt_mul_succ (B u : ℕ) (hu : B + 2 ≤ u) : B * (u + 1) < 4 ^ u := by
  have h1 : B < 2 ^ u := lt_of_le_of_lt (by omega : B ≤ u) (Nat.lt_two_pow_self)
  have h2 : u + 1 < 2 ^ u := pow_two_gt_succ u (by omega)
  have h4 : 4 ^ u = 2 ^ u * 2 ^ u := by rw [← mul_pow]; norm_num
  rw [h4]
  exact Nat.mul_lt_mul'' h1 h2

lemma vol_to_length_excess (k Q : ℕ) (hk : 1 ≤ k) (hQ : 256 ^ k + 16 ≤ Q) :
    ∃ M0 : ℕ, ∀ M R D : ℕ, M0 ≤ M → M ≤ D →
      let L : ℕ := D / (Q - 1)
      let W : ℕ := D + (8 * k - 1) * L / (2 * k)
      W ≤ R →
      Q ^ M ≤ Q ^ (R - W) * Q * D * Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * (Q - 1) ^ j) →
      (k * (Q - 1) + (2 * k - 1)) * D + k * (Q - 1) * M ≤ k * (Q - 1) * R := by
  set q : ℕ := Q - 1
  have h256 : 16 * k ≤ 256 ^ k := pow_ge_mul_16 k hk
  have hq_ge : 256 ^ k + 15 ≤ q := by omega
  have hq_pos : 1 ≤ q := by omega
  have hQq : Q = q + 1 := by omega
  set B : ℕ := Q ^ (10 * k + 2) * (8 ^ (2 * k)) * (3 * k)
  set U0 : ℕ := B + 10 * k + 10
  refine ⟨2 * k * q * U0 + 2 * k * q, ?_⟩
  intro M R D hM hMD
  dsimp only
  intro hWR hvol
  by_contra hlt
  push Not at hlt
  set L : ℕ := D / q
  set W : ℕ := D + (8 * k - 1) * L / (2 * k)
  set u : ℕ := L / (2 * k)
  have hL_ge : 2 * k * U0 ≤ L := by
    have hmul : q * (2 * k * U0) ≤ D := by
      have : 2 * k * q * U0 = q * (2 * k * U0) := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by simpa [mul_comm] using hmul)
  have hu_ge : U0 ≤ u :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by simpa [mul_comm] using hL_ge)
  have hL_bounds : 2 * k * u ≤ L ∧ L < 2 * k * u + 2 * k := by
    have h1 : 2 * k * (L / (2 * k)) ≤ L := Nat.mul_div_le L (2 * k)
    have h2 : 2 * k * (L / (2 * k)) + L % (2 * k) = L := Nat.div_add_mod L (2 * k)
    have h3 : L % (2 * k) < 2 * k := Nat.mod_lt L (by omega : 0 < 2 * k)
    change 2 * k * (L / (2 * k)) ≤ L ∧ L < 2 * k * (L / (2 * k)) + 2 * k
    omega
  have hD_bounds : q * L ≤ D ∧ D < q * L + q := by
    have h1 : q * (D / q) ≤ D := Nat.mul_div_le D q
    have h2 : q * (D / q) + D % q = D := Nat.div_add_mod D q
    have h3 : D % q < q := Nat.mod_lt D (by omega : 0 < q)
    change q * (D / q) ≤ D ∧ D < q * (D / q) + q
    omega
  have hW_ge : D + (8 * k - 1) * u ≤ W := by
    have h1 : 2 * k * ((8 * k - 1) * u) ≤ (8 * k - 1) * L := by
      have hsub : (8 * k - 1) * (2 * k * u) ≤ (8 * k - 1) * L :=
        Nat.mul_le_mul_left (8 * k - 1) hL_bounds.1
      have heq : 2 * k * ((8 * k - 1) * u) = (8 * k - 1) * (2 * k * u) := by ring
      omega
    have h2 : (8 * k - 1) * u ≤ (8 * k - 1) * L / (2 * k) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by simpa [mul_comm] using h1)
    exact Nat.add_le_add_left h2 D
  have hW_le_2qL : W ≤ 2 * q * L := by
    have h1 : (8 * k - 1) * L / (2 * k) ≤ 4 * L := by
      apply Nat.div_le_of_le_mul
      have : (8 * k - 1) * L ≤ (8 * k) * L := Nat.mul_le_mul_right L (by omega)
      have : 2 * k * (4 * L) = 8 * k * L := by ring
      omega
    have hL1 : 1 ≤ L := by
      have : 1 ≤ U0 := by omega
      have : 2 * k * 1 ≤ 2 * k * U0 := Nat.mul_le_mul_left (2 * k) this
      omega
    have hq_ge5 : 5 ≤ q := by omega
    have h4L_q : 4 * L + q ≤ q * L := by
      have h5L : 5 * L ≤ q * L := Nat.mul_le_mul_right L hq_ge5
      have hqL : q * 1 ≤ q * L := Nat.mul_le_mul_left q hL1
      have h4L : 4 * L + q ≤ q * L := by
        have hq4 : 4 + 1 ≤ q := by omega
        have h_a : 4 * L + L ≤ q * L := by nlinarith only [hq_ge5, hL1]
        have : q ≤ q * L := by simpa using hqL
        -- Wait: we only need D + 4*L <= 2*q*L, i.e., q*L + q + 4*L <= 2*q*L, i.e., q + 4*L <= q*L.
        -- Since L >= 2*k*U0 >= 20 and q >= 31, q + 4*L <= q*(L - 4) + 4*q = q*L.
        have hL5 : 5 ≤ L := by
          have : 10 ≤ U0 := by omega
          have : 2 * k * 10 ≤ 2 * k * U0 := Nat.mul_le_mul_left (2 * k) this
          omega
        nlinarith only [hq_ge5, hL5]
      exact h4L
    have hWdef : W = D + (8 * k - 1) * L / (2 * k) := rfl
    have h2qL : 2 * q * L = q * L + q * L := by ring
    omega
  have hvol_ub : Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j) ≤
      8 ^ L * Q ^ (2 * L) := by
    rw [hQq]
    exact vol_le_eight_pow q W L hq_pos hW_le_2qL
  have hR_ub : R ≤ D + M + (4 * k - 2) * u + 6 * k := by
    have hD_u : D ≤ 2 * k * q * u + 3 * k * q := by
      have h1 : q * L ≤ q * (2 * k * u + 2 * k) := Nat.mul_le_mul_left q (by omega)
      have h2 : q * (2 * k * u + 2 * k) + q = 2 * k * q * u + 2 * k * q + q := by ring
      have h3 : q ≤ k * q := Nat.le_mul_of_pos_left q (by omega)
      have h4 : 2 * k * q + k * q = 3 * k * q := by ring
      omega
    have h2k1 : (2 * k - 1) * D ≤ k * q * ((4 * k - 2) * u + 6 * k) := by
      have h_a : (2 * k - 1) * (2 * k * q * u) = k * q * ((4 * k - 2) * u) := by
        zify [(by omega : 1 ≤ 2 * k), (by omega : 2 ≤ 4 * k)]
        ring
      have h_b : (2 * k - 1) * (3 * k * q) ≤ k * q * (6 * k) := by
        have : (2 * k - 1) * (3 * k * q) ≤ (2 * k) * (3 * k * q) :=
          Nat.mul_le_mul_right _ (by omega)
        have : (2 * k) * (3 * k * q) = k * q * (6 * k) := by ring
        omega
      have h_c : (2 * k - 1) * D ≤ (2 * k - 1) * (2 * k * q * u + 3 * k * q) :=
        Nat.mul_le_mul_left (2 * k - 1) hD_u
      rw [mul_add] at h_c
      rw [mul_add]
      omega
    have hlt_exp : k * q * R < k * q * D + (2 * k - 1) * D + k * q * M := by
      have : (k * q + (2 * k - 1)) * D = k * q * D + (2 * k - 1) * D := add_mul _ _ _
      omega
    have hmul_lt : k * q * R < k * q * (D + M + (4 * k - 2) * u + 6 * k) := by
      have hrhs : k * q * (D + M + (4 * k - 2) * u + 6 * k) =
          k * q * D + k * q * ((4 * k - 2) * u + 6 * k) + k * q * M := by ring
      omega
    have hkqp : 0 < k * q := by positivity
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_lt)
  have hexp_gap : (R - W) + 2 * L + (u - 10 * k) ≤ M := by
    have h2L : 2 * L ≤ 4 * k * u + 4 * k := by
      have : 2 * (2 * k * u + 2 * k) = 4 * k * u + 4 * k := by ring
      omega
    have hdiff_u : (4 * k + 1) * u + (4 * k - 2) * u = (8 * k - 1) * u := by
      zify [(by omega : 1 ≤ 8 * k), (by omega : 2 ≤ 4 * k)]
      ring
    have h4ku : (4 * k + 1) * u = 4 * k * u + u := by ring
    omega
  have hQ_pos : 0 < Q := by omega
  have hpow_lhs : Q ^ (R - W) * Q ^ (2 * L) * Q ^ (u - 10 * k) ≤ Q ^ M := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hQ_pos hexp_gap
  have hcomb : Q ^ (R - W) * Q ^ (2 * L) * Q ^ (u - 10 * k) ≤
      Q ^ (R - W) * Q ^ (2 * L) * (Q * D * 8 ^ L) := by
    calc Q ^ (R - W) * Q ^ (2 * L) * Q ^ (u - 10 * k)
        ≤ Q ^ M := hpow_lhs
      _ ≤ Q ^ (R - W) * Q * D * Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * q ^ j) := hvol
      _ ≤ Q ^ (R - W) * Q * D * (8 ^ L * Q ^ (2 * L)) := Nat.mul_le_mul_left _ hvol_ub
      _ = Q ^ (R - W) * Q ^ (2 * L) * (Q * D * 8 ^ L) := by ring
  have hcancel : Q ^ (u - 10 * k) ≤ Q * D * 8 ^ L := by
    have hpos : 0 < Q ^ (R - W) * Q ^ (2 * L) := by positivity
    exact Nat.le_of_mul_le_mul_left hcomb hpos
  have hQu : Q ^ u ≤ Q ^ (10 * k + 1) * D * 8 ^ L := by
    have h1 : Q ^ (10 * k) * Q ^ (u - 10 * k) = Q ^ u := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : 10 * k ≤ u)]
    calc Q ^ u = Q ^ (10 * k) * Q ^ (u - 10 * k) := h1.symm
      _ ≤ Q ^ (10 * k) * (Q * D * 8 ^ L) := Nat.mul_le_mul_left _ hcancel
      _ = Q ^ (10 * k + 1) * D * 8 ^ L := by rw [pow_succ]; ring
  have hD_lin : D ≤ 3 * k * Q * (u + 1) := by
    have hL_ub : L ≤ 2 * k * (u + 1) := by
      have : 2 * k * (u + 1) = 2 * k * u + 2 * k := by ring
      omega
    have hqL : q * L ≤ q * (2 * k * (u + 1)) := Nat.mul_le_mul_left q hL_ub
    have h1 : q * (2 * k * (u + 1)) + q ≤ 3 * k * Q * (u + 1) := by
      have hqQ : q ≤ Q := by omega
      have ha : q * (2 * k * (u + 1)) ≤ 2 * k * Q * (u + 1) := by
        have := Nat.mul_le_mul_right (2 * k * (u + 1)) hqQ
        have heq : Q * (2 * k * (u + 1)) = 2 * k * Q * (u + 1) := by ring
        omega
      have hb : q ≤ k * Q * (u + 1) := by
        have h1k : 1 ≤ k * (u + 1) := by nlinarith only [hk]
        calc q ≤ Q := hqQ
          _ = Q * 1 := (mul_one Q).symm
          _ ≤ Q * (k * (u + 1)) := Nat.mul_le_mul_left Q h1k
          _ = k * Q * (u + 1) := by ring
      have hc : 2 * k * Q * (u + 1) + k * Q * (u + 1) = 3 * k * Q * (u + 1) := by ring
      omega
    omega
  have h8L : 8 ^ L ≤ 8 ^ (2 * k) * (8 ^ (2 * k)) ^ u := by
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega : L ≤ 2 * k + 2 * k * u)
  have hQ_ge_4 : 4 * 8 ^ (2 * k) ≤ Q := by
    have h1 : 8 ^ (2 * k) = 64 ^ k := by
      rw [pow_mul]
      norm_num
    have h2 : 4 * 64 ^ k ≤ 256 ^ k := by
      have h4k : 4 ≤ 4 ^ k := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      calc 4 * 64 ^ k ≤ 4 ^ k * 64 ^ k := Nat.mul_le_mul_right _ h4k
        _ = (4 * 64) ^ k := by rw [← mul_pow]
        _ = 256 ^ k := by norm_num
    omega
  have h4u_mul : 4 ^ u * (8 ^ (2 * k)) ^ u ≤ Q ^ u := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hQ_ge_4 u
  have hRHS_ub : Q ^ (10 * k + 1) * D * 8 ^ L ≤ B * (u + 1) * (8 ^ (2 * k)) ^ u := by
    calc Q ^ (10 * k + 1) * D * 8 ^ L
        ≤ Q ^ (10 * k + 1) * (3 * k * Q * (u + 1)) * (8 ^ (2 * k) * (8 ^ (2 * k)) ^ u) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ hD_lin
          · exact h8L
      _ = (Q ^ (10 * k + 1) * Q) * (8 ^ (2 * k)) * (3 * k) * (u + 1) * (8 ^ (2 * k)) ^ u := by ring
      _ = Q ^ (10 * k + 2) * (8 ^ (2 * k)) * (3 * k) * (u + 1) * (8 ^ (2 * k)) ^ u := by
          rw [← pow_succ]
      _ = B * (u + 1) * (8 ^ (2 * k)) ^ u := rfl
  have h4u_le : 4 ^ u ≤ B * (u + 1) := by
    have hpos : 0 < (8 ^ (2 * k)) ^ u := by positivity
    exact Nat.le_of_mul_le_mul_right (le_trans h4u_mul (le_trans hQu hRHS_ub)) hpos
  have h4u_gt : B * (u + 1) < 4 ^ u := pow_four_gt_mul_succ B u (by omega)
  omega

end VolToLength

section OneStepCode

lemma singleton_bound {F : Type} [Fintype F] [DecidableEq F]
    (hQ : 2 ≤ Fintype.card F) (R M D : ℕ) (hM : 1 ≤ M) (hD : 1 ≤ D)
    (C : Finset (Fin R → F))
    (hcard : (Fintype.card F) ^ M ≤ C.card)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) :
    D + M - 1 ≤ R := by
  have hDR : D ≤ R := by
    by_contra hlt
    push Not at hlt
    have hsub : C.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hne
      have hd := hdist x hx y hy hne
      have hle : hammingDist x y ≤ R := by
        have := Finset.card_le_univ (Finset.univ.filter fun i : Fin R => x i ≠ y i)
        simpa [hammingDist] using this
      omega
    have h1lt : 1 < (Fintype.card F) ^ M := by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
        _ ≤ (Fintype.card F) ^ M := Nat.pow_le_pow_left hQ M
    omega
  set K : ℕ := R - D + 1
  let proj : (Fin R → F) → (Fin K → F) := fun x i => x ⟨i.1, by omega⟩
  have hinj : Set.InjOn proj (C : Set (Fin R → F)) := by
    intro x hx y hy hxy
    by_contra hne
    have hd := hdist x hx y hy hne
    have hsub : (Finset.univ.filter fun i : Fin R => x i ≠ y i) ⊆
        (Finset.univ.filter fun i : Fin R => K ≤ i.1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt
      push Not at hlt
      have heq := congrFun hxy ⟨i.1, hlt⟩
      exact hi heq
    have hcard_le : hammingDist x y ≤ (Finset.univ.filter fun i : Fin R => K ≤ i.1).card :=
      Finset.card_le_card hsub
    have hfilt_card : (Finset.univ.filter fun i : Fin R => K ≤ i.1).card ≤ R - K := by
      let f : {i : Fin R // K ≤ i.1} → Fin (R - K) := fun i => ⟨i.1.1 - K, by omega⟩
      have hf : Function.Injective f := by
        intro a b hab
        ext
        have hval : a.1.1 - K = b.1.1 - K := congrArg Fin.val hab
        have ha := a.2
        have hb := b.2
        omega
      have h1 := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin, Fintype.card_subtype] at h1
      exact h1
    omega
  have hle_card : C.card ≤ Fintype.card (Fin K → F) := by
    calc C.card = (C.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin K → F) := Finset.card_le_univ _
  simp only [Fintype.card_fun, Fintype.card_fin] at hle_card
  have hpow : (Fintype.card F) ^ M ≤ (Fintype.card F) ^ K := le_trans hcard hle_card
  have hMK : M ≤ K := (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card F)).mp hpow
  omega

abbrev MRRW1Hyp : Prop :=
  ∀ (F : Type) [Fintype F] [DecidableEq F], 2 ≤ Fintype.card F →
    ∀ (R W L D : ℕ), W ≤ R → L ≤ W →
      ∀ (C : Finset (Fin R → F)),
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) →
        ∀ (g : ℕ → ℚ) (eps : ℚ),
          (∀ k : ℕ, 0 ≤ g k) →
          (∀ k : ℕ, L + 1 ≤ k → g k = 0) →
          (∃ k : ℕ, k ≤ L ∧ 0 ≤ g k ∧ g k ≠ 0) →
          0 ≤ eps → eps ≠ 0 →
          (∀ k : ℕ, k ≤ L →
            let q : ℚ := (Fintype.card F : ℚ)
            eps * g k ≤
              (q * (D : ℚ) - (q - 1) * (W : ℚ) + (k : ℚ) * (q - 2)) * g k +
              (if k = 0 then 0 else (k : ℚ) * g (k - 1)) +
              (q - 1) * ((W - k : ℕ) : ℚ) * g (k + 1)) →
          let Q := Fintype.card F
          (C.card : ℚ) * eps ≤
            ((Q : ℚ) ^ (R - W)) * (Q : ℚ) * (D : ℚ) *
              Finset.sum (Finset.range (L + 1))
                (fun k => (Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k))

lemma one_step_code_bound (hMRRW1 : MRRW1Hyp)
    (k : ℕ) (hk : 1 ≤ k)
    (F : Type) [Fintype F] [DecidableEq F]
    (hQ : 256 ^ k + 16 ≤ Fintype.card F) :
    let Q := Fintype.card F
    ∃ M0 : ℕ, ∀ M R D : ℕ, M0 ≤ M → M ≤ D → 4 * D ≤ Q * M →
      ∀ C : Finset (Fin R → F), Q ^ M ≤ C.card →
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) →
        (k * (Q - 1) + (2 * k - 1)) * D + k * (Q - 1) * M ≤ k * (Q - 1) * R := by
  set Q := Fintype.card F
  obtain ⟨D0, hspec⟩ := krawtchouk_spectral_gap k Q hk hQ
  obtain ⟨M1, hvol⟩ := vol_to_length_excess k Q hk hQ
  refine ⟨max (max D0 M1) (max Q 1), ?_⟩
  intro M R D hM hMD h4D C hcard hdist
  have hD0 : D0 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hM hMD)
  have hM1 : M1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hMQ : Q ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM_pos : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have h256 : 16 * k ≤ 256 ^ k := pow_ge_mul_16 k hk
  have hQ2 : 2 ≤ Q := by omega
  set L : ℕ := D / (Q - 1)
  set W : ℕ := D + (8 * k - 1) * L / (2 * k)
  obtain ⟨hLW, _, g, hg_nn, hg_zero, hg_ex, hg_ineq⟩ := hspec D hD0
  have hSing : D + M - 1 ≤ R := singleton_bound hQ2 R M D hM_pos (by omega) C hcard hdist
  have hW_le_Sing : W ≤ D + M - 1 := by
    have h1 : 2 * k * ((8 * k - 1) * L / (2 * k)) ≤ (8 * k - 1) * L :=
      Nat.mul_div_le ((8 * k - 1) * L) (2 * k)
    have h2 : (Q - 1) * L ≤ D := Nat.mul_div_le D (Q - 1)
    have h3 : 8 * k * (Q - 1) * ((8 * k - 1) * L / (2 * k)) ≤ (8 * k - 1) * Q * M := by
      calc 8 * k * (Q - 1) * ((8 * k - 1) * L / (2 * k))
          = 4 * (Q - 1) * (2 * k * ((8 * k - 1) * L / (2 * k))) := by ring
        _ ≤ 4 * (Q - 1) * ((8 * k - 1) * L) := Nat.mul_le_mul_left (4 * (Q - 1)) h1
        _ = (8 * k - 1) * (4 * ((Q - 1) * L)) := by ring
        _ ≤ (8 * k - 1) * (4 * D) := Nat.mul_le_mul_left (8 * k - 1) (Nat.mul_le_mul_left 4 h2)
        _ ≤ (8 * k - 1) * (Q * M) := Nat.mul_le_mul_left (8 * k - 1) h4D
        _ = (8 * k - 1) * Q * M := by ring
    have h4 : (8 * k - 1) * Q * M + 8 * k * (Q - 1) ≤ 8 * k * (Q - 1) * M := by
      have hQ16 : 16 * k + 16 ≤ Q := by omega
      zify [(by omega : 1 ≤ 8 * k), (by omega : 1 ≤ Q)]
      nlinarith only [hk, hQ16, hMQ]
    have h5 : 8 * k * (Q - 1) * (((8 * k - 1) * L / (2 * k)) + 1) ≤ 8 * k * (Q - 1) * M := by
      rw [mul_add, mul_one]
      exact le_trans (Nat.add_le_add_right h3 _) h4
    have hpos8k : 0 < 8 * k * (Q - 1) := by
      have hQ1 : 0 < Q - 1 := by omega
      positivity
    have h6 : (8 * k - 1) * L / (2 * k) + 1 ≤ M :=
      Nat.le_of_mul_le_mul_left h5 hpos8k
    have hWdef : W = D + (8 * k - 1) * L / (2 * k) := rfl
    omega
  have hWR : W ≤ R := le_trans hW_le_Sing hSing
  have hmrrw := hMRRW1 F hQ2 R W L D hWR hLW C hdist g 1 hg_nn hg_zero hg_ex
    (by norm_num) (by norm_num) hg_ineq
  have hvol_nat : Q ^ M ≤ Q ^ (R - W) * Q * D *
      Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * (Q - 1) ^ j) := by
    have hcardQ : ((Q : ℚ) ^ M) ≤ (C.card : ℚ) * (1 : ℚ) := by
      rw [mul_one]
      exact_mod_cast hcard
    have hboundQ : ((Q ^ M : ℕ) : ℚ) ≤
        ((Q ^ (R - W) * Q * D *
          Finset.sum (Finset.range (L + 1)) (fun j => Nat.choose W j * (Q - 1) ^ j) : ℕ) : ℚ) := by
      push_cast
      exact le_trans hcardQ hmrrw
    exact_mod_cast hboundQ
  exact hvol M R D hM1 hMD hWR hvol_nat

end OneStepCode

section AllOrderLift

lemma geom_ratio_le_two (a b m : ℕ) (ha : 1 ≤ a) (hbm : 6 * b * m ≤ a) :
    (a + b) ^ m ≤ 2 * a ^ m := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h1 : ((a + b : ℕ) : ℝ) / (a : ℝ) = 1 + (b : ℝ) / (a : ℝ) := by
    push_cast
    field_simp [ne_of_gt haR]
  have h2 : (1 + (b : ℝ) / (a : ℝ)) ^ m ≤ Real.exp ((m : ℝ) * ((b : ℝ) / (a : ℝ))) := by
    calc (1 + (b : ℝ) / (a : ℝ)) ^ m
        ≤ (Real.exp ((b : ℝ) / (a : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((b : ℝ) / (a : ℝ))]) m
      _ = Real.exp ((m : ℝ) * ((b : ℝ) / (a : ℝ))) := by rw [← Real.exp_nat_mul]
  have h3 : (m : ℝ) * ((b : ℝ) / (a : ℝ)) ≤ 1 / 6 := by
    have hbmR : 6 * (b : ℝ) * (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast hbm
    rw [mul_div_assoc', div_le_iff₀ haR]
    linarith only [hbmR]
  have h4 : Real.exp ((m : ℝ) * ((b : ℝ) / (a : ℝ))) ≤ 2 := by
    have hle : Real.exp ((m : ℝ) * ((b : ℝ) / (a : ℝ))) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by linarith only [h3])
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 ≤ Real.exp (1 / 2) := le_of_lt (Real.exp_pos _)
    nlinarith only [hle, hsq, hexp, hpos]
  have h5 : (((a + b : ℕ) : ℝ) / (a : ℝ)) ^ m ≤ 2 := by rw [h1]; linarith only [h2, h4]
  rw [div_pow, div_le_iff₀ (pow_pos haR m)] at h5
  exact_mod_cast h5

lemma diff_pow_le_mul (a b m : ℕ) (hm : 1 ≤ m) :
    (a + b) ^ m - a ^ m ≤ m * b * (a + b) ^ (m - 1) := by
  have hle : a ^ m ≤ (a + b) ^ m := Nat.pow_le_pow_left (Nat.le_add_right a b) m
  zify [hle]
  have hgeom := geom_sum₂_mul ((a : ℤ) + (b : ℤ)) (a : ℤ) m
  have hsub : ((a : ℤ) + (b : ℤ)) - (a : ℤ) = (b : ℤ) := by ring
  rw [hsub] at hgeom
  rw [← hgeom]
  have hsum : ∑ i ∈ Finset.range m, ((a : ℤ) + (b : ℤ)) ^ i * (a : ℤ) ^ (m - 1 - i) ≤
      ∑ _i ∈ Finset.range m, ((a : ℤ) + (b : ℤ)) ^ (m - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi_le : i ≤ m - 1 := by
      have := Finset.mem_range.mp hi
      omega
    have h1 : (a : ℤ) ^ (m - 1 - i) ≤ ((a : ℤ) + (b : ℤ)) ^ (m - 1 - i) :=
      pow_le_pow_left₀ (by positivity) (by omega) _
    calc ((a : ℤ) + (b : ℤ)) ^ i * (a : ℤ) ^ (m - 1 - i)
        ≤ ((a : ℤ) + (b : ℤ)) ^ i * ((a : ℤ) + (b : ℤ)) ^ (m - 1 - i) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((a : ℤ) + (b : ℤ)) ^ (i + (m - 1 - i)) := by rw [← pow_add]
      _ = ((a : ℤ) + (b : ℤ)) ^ (m - 1) := by rw [Nat.add_sub_of_le hi_le]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hb_nn : (0 : ℤ) ≤ (b : ℤ) := by positivity
  nlinarith only [hsum, hb_nn]

lemma diff_pow_ge_mul (a b m : ℕ) (hm : 1 ≤ m) :
    b * a ^ (m - 1) ≤ (a + b) ^ m - a ^ m := by
  have hle : a ^ m ≤ (a + b) ^ m := Nat.pow_le_pow_left (Nat.le_add_right a b) m
  zify [hle]
  have hgeom := geom_sum₂_mul ((a : ℤ) + (b : ℤ)) (a : ℤ) m
  have hsub : ((a : ℤ) + (b : ℤ)) - (a : ℤ) = (b : ℤ) := by ring
  rw [hsub] at hgeom
  rw [← hgeom]
  have hterm : (a : ℤ) ^ (m - 1) ≤
      ∑ i ∈ Finset.range m, ((a : ℤ) + (b : ℤ)) ^ i * (a : ℤ) ^ (m - 1 - i) := by
    have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun i => ((a : ℤ) + (b : ℤ)) ^ i * (a : ℤ) ^ (m - 1 - i))
      (fun i _ => by positivity) h0
    simpa using hsingle
  have hb_nn : (0 : ℤ) ≤ (b : ℤ) := by positivity
  nlinarith only [hterm, hb_nn]

lemma excess_doubling_all_r (hMRRW1 : MRRW1Hyp) :
    ∀ (r k : ℕ), 2 ≤ r → 1 ≤ k →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        256 ^ k + 12 * r + 16 ≤ Fintype.card F →
        let Q := Fintype.card F
        ∃ M0 : ℕ, ∀ (M R : ℕ), M0 ≤ M →
          ∀ (mul : (Fin (r - 1) → Fin M → F) → (Fin M → F)),
            (∀ x : Fin (r - 1) → Fin M → F,
              (∀ a : Fin (r - 1), ∃ i : Fin M, x a i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0) →
            ∀ (A : Fin (r - 1) → Fin R → Fin M → F) (C : Fin R → Fin M → F),
              (∀ x : Fin (r - 1) → Fin M → F, ∀ o : Fin M,
                Finset.sum (Finset.univ : Finset (Fin R))
                  (fun l =>
                    (Finset.prod (Finset.univ : Finset (Fin (r - 1)))
                      (fun a => Finset.sum (Finset.univ : Finset (Fin M)) (fun i => A a l i * x a i))) *
                    C l o) = mul x o) →
              ((k * (Q - 1) + (2 * k - 1)) ^ (r - 1) - (k * (Q - 1)) ^ (r - 1)) * M ≤
                (2 * k - 1) * (k * (Q - 1)) ^ (r - 2) * R := by
  intro r
  induction r with
  | zero => intro k hr; omega
  | succ r' ih =>
    intro k hr hk F _ _ _ hQ
    set Q := Fintype.card F
    have h256 : 16 * k ≤ 256 ^ k := pow_ge_mul_16 k hk
    by_cases hr2 : r' = 1
    · subst hr2
      refine ⟨1, ?_⟩
      intro M R hM mul hmul A C hdecomp
      have hsub1 : 1 + 1 - 1 = 1 := rfl
      have hsub2 : 1 + 1 - 2 = 0 := rfl
      simp only [hsub1, hsub2, pow_one, pow_zero, mul_one, Nat.add_sub_cancel_left]
      apply Nat.mul_le_mul_left (2 * k - 1)
      let f : (Fin M → F) → (Fin R → F) := fun u l => ∑ i : Fin M, A 0 l i * u i
      have hf : Function.Injective f := by
        intro u1 u2 heq
        by_contra hne
        have hdiff : ∃ i : Fin M, u1 i - u2 i ≠ 0 := by
          by_contra hall
          apply hne
          funext i
          exact sub_eq_zero.mp (not_not.mp fun h => hall ⟨i, h⟩)
        let x : Fin 1 → Fin M → F := fun _ => fun i => u1 i - u2 i
        have hx : ∀ a : Fin 1, ∃ i : Fin M, x a i ≠ 0 := fun _ => hdiff
        obtain ⟨o, ho⟩ := hmul x hx
        have hzero : mul x o = 0 := by
          rw [← hdecomp x o]
          apply Finset.sum_eq_zero
          intro l _
          rw [Fin.prod_univ_one]
          have hfl : f u1 l = f u2 l := congrFun heq l
          have hl0 : ∑ i : Fin M, A 0 l i * (u1 i - u2 i) = 0 := by
            have hsub : ∑ i : Fin M, A 0 l i * (u1 i - u2 i) = f u1 l - f u2 l := by
              dsimp [f]
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
            rw [hsub]
            exact sub_eq_zero.mpr hfl
          simp [x, hl0]
        exact ho hzero
      have hcard := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fun, Fintype.card_fin] at hcard
      exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card)).mp hcard
    · cases r' with
      | zero => omega
      | succ r'' =>
      have hr'_ge2 : 2 ≤ r'' + 1 := by omega
      have hQ_prev : 256 ^ k + 12 * (r'' + 1) + 16 ≤ Q := by omega
      obtain ⟨M_ih, h_ih⟩ := ih k hr'_ge2 hk F hQ_prev
      have hQ_step : 256 ^ k + 16 ≤ Q := by omega
      obtain ⟨M_step, h_step⟩ := one_step_code_bound hMRRW1 k hk F hQ_step
      refine ⟨max (max M_ih M_step) 4, ?_⟩
      simp only [Nat.add_sub_cancel]
      intro M R hM mul hmul A C hdecomp
      have hM_ih : M_ih ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
      have hM_step : M_step ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
      have hM4 : 4 ≤ M := le_trans (le_max_right _ _) hM
      set a : ℕ := k * (Q - 1)
      set b : ℕ := 2 * k - 1
      let m : ℕ := r''
      have hm1 : 1 ≤ m := by omega
      set N : ℕ := (a + b) ^ m - a ^ m
      set K : ℕ := b * a ^ (m - 1)
      have ha_pos : 1 ≤ a := by
        have hQ1 : 1 ≤ Q - 1 := by omega
        exact Nat.mul_pos hk hQ1
      have hK_pos : 0 < K := by
        have hb_pos : 0 < b := by omega
        positivity
      set D : ℕ := (N * M + K - 1) / K
      have hMD : M ≤ D := by
        have hKN : K ≤ N := diff_pow_ge_mul a b m hm1
        have h1 : K * M ≤ N * M + K - 1 := by
          have : K * M ≤ N * M := Nat.mul_le_mul_right M hKN
          omega
        exact (Nat.le_div_iff_mul_le hK_pos).mpr (by simpa [mul_comm] using h1)
      have h4D : 4 * D ≤ Q * M := by
        have hD_le : D ≤ N * M / K + 1 := by
          have h1 : (N * M + K - 1) / K ≤ (N * M + K) / K :=
            Nat.div_le_div_right (by omega)
          rw [Nat.add_div_right _ hK_pos] at h1
          exact h1
        have hN_ub : 4 * N ≤ (Q - 1) * K := by
          have h1 : N ≤ m * b * (a + b) ^ (m - 1) := diff_pow_le_mul a b m hm1
          have hbm : 6 * b * (m - 1) ≤ a := by
            have h12 : 12 * (m - 1) ≤ Q - 1 := by omega
            have hb2k : b ≤ 2 * k := by omega
            have h_a : 6 * b * (m - 1) ≤ 6 * (2 * k) * (m - 1) :=
              Nat.mul_le_mul_right (m - 1) (Nat.mul_le_mul_left 6 hb2k)
            have h_b : 6 * (2 * k) * (m - 1) = k * (12 * (m - 1)) := by ring
            have h_c : k * (12 * (m - 1)) ≤ k * (Q - 1) := Nat.mul_le_mul_left k h12
            exact le_trans h_a (h_b.symm ▸ h_c)
          have h2 : (a + b) ^ (m - 1) ≤ 2 * a ^ (m - 1) := geom_ratio_le_two a b (m - 1) ha_pos hbm
          have h3 : 4 * N ≤ 8 * m * K := by
            calc 4 * N ≤ 4 * (m * b * (a + b) ^ (m - 1)) := Nat.mul_le_mul_left 4 h1
              _ ≤ 4 * (m * b * (2 * a ^ (m - 1))) :=
                  Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (m * b) h2)
              _ = 8 * m * (b * a ^ (m - 1)) := by ring
              _ = 8 * m * K := rfl
          have h8m : 8 * m ≤ Q - 1 := by omega
          exact le_trans h3 (Nat.mul_le_mul_right K h8m)
        have h4NM : 4 * (N * M / K) ≤ (Q - 1) * M := by
          have h1 : K * (N * M / K) ≤ N * M := Nat.mul_div_le (N * M) K
          have h2 : K * (4 * (N * M / K)) ≤ K * ((Q - 1) * M) := by
            calc K * (4 * (N * M / K)) = 4 * (K * (N * M / K)) := by ring
              _ ≤ 4 * (N * M) := Nat.mul_le_mul_left 4 h1
              _ = (4 * N) * M := by ring
              _ ≤ ((Q - 1) * K) * M := Nat.mul_le_mul_right M hN_ub
              _ = K * ((Q - 1) * M) := by ring
          exact Nat.le_of_mul_le_mul_left h2 hK_pos
        have hQ1 : 1 ≤ Q := by omega
        calc 4 * D ≤ 4 * (N * M / K + 1) := Nat.mul_le_mul_left 4 hD_le
          _ = 4 * (N * M / K) + 4 := by ring
          _ ≤ (Q - 1) * M + M := by omega
          _ = Q * M := by
              zify [hQ1]
              ring
      let v : (Fin M → F) → (Fin R → F) := fun u l => ∑ i : Fin M, A (0 : Fin (r'' + 1)) l i * u i
      have hv_inj : Function.Injective v := by
        intro u1 u2 heq
        by_contra hne
        have hdiff : ∃ i : Fin M, u1 i - u2 i ≠ 0 := by
          by_contra hall
          apply hne
          funext i
          exact sub_eq_zero.mp (not_not.mp fun h => hall ⟨i, h⟩)
        let e0 : Fin M → F := fun i => if i.1 = 0 then 1 else 0
        have he0 : ∃ i : Fin M, e0 i ≠ 0 := ⟨⟨0, by omega⟩, by simp [e0]⟩
        let x : Fin (r'' + 1) → Fin M → F := Fin.cons (α := fun _ => Fin M → F) (fun i => u1 i - u2 i) (fun _ => e0)
        have hx : ∀ j : Fin (r'' + 1), ∃ i : Fin M, x j i ≠ 0 := by
          intro j
          refine Fin.cases ?_ ?_ j
          · simpa [x] using hdiff
          · intro _; simpa [x] using he0
        obtain ⟨o, ho⟩ := hmul x hx
        have hzero : mul x o = 0 := by
          rw [← hdecomp x o]
          apply Finset.sum_eq_zero
          intro l _
          have hfl : v u1 l = v u2 l := congrFun heq l
          have hl0 : ∑ i : Fin M, A (0 : Fin (r'' + 1)) l i * x 0 i = 0 := by
            have hsub : ∑ i : Fin M, A (0 : Fin (r'' + 1)) l i * (u1 i - u2 i) = v u1 l - v u2 l := by
              dsimp [v]
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
            simpa [x] using (hsub.trans (sub_eq_zero.mpr hfl))
          have hprod0 : (∏ j : Fin (r'' + 1), ∑ i : Fin M, A j l i * x j i) = 0 := by
            rw [Fin.prod_univ_succ]
            simp [hl0]
          simp [hprod0]
        exact ho hzero
      let Ccode : Finset (Fin R → F) := Finset.univ.image v
      have hCcard : Q ^ M ≤ Ccode.card := by
        rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hCdist : ∀ x ∈ Ccode, ∀ y ∈ Ccode, x ≠ y → D ≤ hammingDist x y := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨u1, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨u2, _, rfl⟩
        have hu_ne : u1 ≠ u2 := fun h => hxy (congrArg v h)
        let u : Fin M → F := fun i => u1 i - u2 i
        have hu_nz : ∃ i : Fin M, u i ≠ 0 := by
          by_contra hall
          apply hu_ne
          funext i
          exact sub_eq_zero.mp (not_not.mp fun h => hall ⟨i, h⟩)
        let S : Finset (Fin R) := Finset.univ.filter fun l : Fin R => v u1 l ≠ v u2 l
        have hS_card : S.card = hammingDist (v u1) (v u2) := rfl
        have hS_eq : ∀ l : Fin R, l ∈ S ↔ v u l ≠ 0 := by
          intro l
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hsub : v u l = v u1 l - v u2 l := by
            dsimp [v, u]
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [hsub, sub_ne_zero]
        set R' : ℕ := S.card
        let e : Fin R' ≃ {l : Fin R // l ∈ S} := (Fintype.equivFinOfCardEq (by simp [R'])).symm
        let mul' : (Fin r'' → Fin M → F) → (Fin M → F) := fun x' =>
          mul (Fin.cons (α := fun _ => Fin M → F) u x')
        have hmul' : ∀ x' : Fin r'' → Fin M → F,
            (∀ j : Fin r'', ∃ i : Fin M, x' j i ≠ 0) → ∃ o : Fin M, mul' x' o ≠ 0 := by
          intro x' hx'
          apply hmul
          intro j
          refine Fin.cases ?_ ?_ j
          · simpa using hu_nz
          · intro j'; simpa using hx' j'
        let A' : Fin r'' → Fin R' → Fin M → F :=
          fun j l' i => A j.succ (e l').1 i
        let C' : Fin R' → Fin M → F :=
          fun l' o => v u (e l').1 * C (e l').1 o
        have hdecomp' : ∀ x' : Fin r'' → Fin M → F, ∀ o : Fin M,
            Finset.sum (Finset.univ : Finset (Fin R'))
              (fun l' =>
                (Finset.prod (Finset.univ : Finset (Fin r''))
                  (fun j => Finset.sum (Finset.univ : Finset (Fin M)) (fun i => A' j l' i * x' j i))) *
                C' l' o) = mul' x' o := by
          intro x' o
          dsimp [mul']
          rw [← hdecomp]
          have hsumS :
              ∑ l : Fin R,
                (∏ j : Fin (r'' + 1), ∑ i : Fin M, A j l i * Fin.cons (α := fun _ => Fin M → F) u x' j i) * C l o =
              ∑ l ∈ S,
                (∏ j : Fin (r'' + 1), ∑ i : Fin M, A j l i * Fin.cons (α := fun _ => Fin M → F) u x' j i) * C l o := by
            symm
            apply Finset.sum_subset (Finset.subset_univ S)
            intro l _ hl
            have hv0 : v u l = 0 := not_not.mp (mt (hS_eq l).mpr hl)
            rw [Fin.prod_univ_succ]
            have h0 : (∑ i : Fin M, A (0 : Fin (r'' + 1)) l i * Fin.cons (α := fun _ => Fin M → F) u x' 0 i) = 0 := by
              simpa [v] using hv0
            rw [h0, zero_mul, zero_mul]
          refine Eq.trans ?_ hsumS.symm
          rw [← Finset.sum_coe_sort S]
          rw [← Equiv.sum_comp e]
          apply Finset.sum_congr rfl
          intro l' _
          rw [Fin.prod_univ_succ]
          dsimp [A', C', v]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
        have hih_res := h_ih M R' hM_ih mul' hmul' A' C' hdecomp'
        have hDR' : D ≤ R' := by
          have h1 : N * M + K - 1 < K * (R' + 1) := by
            have : N * M ≤ K * R' := hih_res
            rw [mul_add, mul_one]
            omega
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hK_pos).mpr (by simpa [mul_comm] using h1))
        simpa [hS_card] using hDR'
      have hstep_res := h_step M R D hM_step hMD h4D Ccode hCcard hCdist
      have hKD : N * M ≤ K * D := by
        have h1 : K * D + (N * M + K - 1) % K = N * M + K - 1 := Nat.div_add_mod (N * M + K - 1) K
        have h2 : (N * M + K - 1) % K < K := Nat.mod_lt (N * M + K - 1) hK_pos
        omega
      have htele : (a + b) * N + a * K = (a + b) ^ (m + 1) - a ^ (m + 1) := by
        have hle1 : a ^ m ≤ (a + b) ^ m := Nat.pow_le_pow_left (Nat.le_add_right a b) m
        have hle2 : a ^ (m + 1) ≤ (a + b) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_add_right a b) (m + 1)
        have ham : a * a ^ (m - 1) = a ^ m := by
          conv_rhs => rw [← Nat.sub_add_cancel hm1]
          rw [pow_succ, mul_comm]
        dsimp [N, K]
        zify [hle1, hle2]
        have hamZ : (a : ℤ) * (a : ℤ) ^ (m - 1) = (a : ℤ) ^ m := by exact_mod_cast ham
        rw [pow_succ, pow_succ]
        linear_combination (b : ℤ) * hamZ
      have hfinal : ((a + b) ^ (m + 1) - a ^ (m + 1)) * M ≤ (a * K) * R := by
        calc ((a + b) ^ (m + 1) - a ^ (m + 1)) * M
            = ((a + b) * N + a * K) * M := by rw [htele]
          _ = (a + b) * (N * M) + a * K * M := by ring
          _ ≤ (a + b) * (K * D) + a * K * M := Nat.add_le_add_right (Nat.mul_le_mul_left (a + b) hKD) _
          _ = K * ((a + b) * D + a * M) := by ring
          _ ≤ K * (a * R) := Nat.mul_le_mul_left K hstep_res
          _ = (a * K) * R := by ring
      have hrm : r'' + 1 = m + 1 := rfl
      have haK : a * K = b * a ^ m := by
        dsimp [K]
        have ham : a * a ^ (m - 1) = a ^ m := by
          conv_rhs => rw [← Nat.sub_add_cancel hm1]
          rw [pow_succ, mul_comm]
        calc a * (b * a ^ (m - 1)) = b * (a * a ^ (m - 1)) := by ring
          _ = b * a ^ m := by rw [ham]
      rw [haK] at hfinal
      simpa [hrm, a, b] using hfinal

end AllOrderLift

end ExcessDoubling

theorem t_459bb1608ec6 :
    (∀ (F : Type) [Fintype F] [DecidableEq F], 2 ≤ Fintype.card F → ∀ (R W L D : Nat), W ≤ R → L ≤ W → ∀ (C : Finset (Fin R → F)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) → ∀ (g : Nat → Rat) (eps : Rat), (∀ k : Nat, 0 ≤ g k) → (∀ k : Nat, L + 1 ≤ k → g k = 0) → (∃ k : Nat, k ≤ L ∧ 0 ≤ g k ∧ g k ≠ 0) → 0 ≤ eps → eps ≠ 0 → (∀ k : Nat, k ≤ L → let q : Rat := (Fintype.card F : Rat); eps * g k ≤ (q * (D : Rat) - (q - 1) * (W : Rat) + (k : Rat) * (q - 2)) * g k + (if k = 0 then 0 else (k : Rat) * g (k - 1)) + (q - 1) * ((W - k : Nat) : Rat) * g (k + 1)) → let Q := Fintype.card F; (C.card : Rat) * eps ≤ ((Q : Rat) ^ (R - W)) * (Q : Rat) * (D : Rat) * Finset.sum (Finset.range (L + 1)) (fun k ↦ (Nat.choose W k : Rat) * (((Q - 1 : Nat) : Rat) ^ k))) → ∀ (r k : Nat), r = 3 → 1 ≤ k → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], 256 ^ k + 12 * r + 16 ≤ Fintype.card F → let Q := Fintype.card F; (2 ≤ k → Nat.lt ((2 * k - 1) * k ^ (r - 2) * (Q ^ (r - 1) - (Q - 1) ^ (r - 1))) ((k * (Q - 1) + (2 * k - 1)) ^ (r - 1) - (k * (Q - 1)) ^ (r - 1))) ∧ ∃ M0 : Nat, ∀ (M R : Nat), M0 ≤ M → ∀ (mul : (Fin (r - 1) → Fin M → F) → (Fin M → F)), (∀ x : Fin (r - 1) → Fin M → F, (∀ a : Fin (r - 1), ∃ i : Fin M, x a i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0) → ∀ (A : Fin (r - 1) → Fin R → Fin M → F) (C : Fin R → Fin M → F), (∀ x : Fin (r - 1) → Fin M → F, ∀ o : Fin M, Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.prod (Finset.univ : Finset (Fin (r - 1))) (fun a ↦ Finset.sum (Finset.univ : Finset (Fin M)) (fun i ↦ A a l i * x a i))) * C l o) = mul x o) → ((k * (Q - 1) + (2 * k - 1)) ^ (r - 1) - (k * (Q - 1)) ^ (r - 1)) * M ≤ (2 * k - 1) * (k * (Q - 1)) ^ (r - 2) * R := by
  intro hMRRW1 r k hr hk F _ _ _ hQ
  refine ⟨fun hk2 => ExcessDoubling.strict_griesmer_superiority r k (Fintype.card F) (by omega) hk2
      (by have := ExcessDoubling.pow_ge_mul_16 k hk; omega),
    ExcessDoubling.excess_doubling_all_r hMRRW1 r k (by omega) hk F hQ⟩

theorem t_014c5ddd40ae :
    (∀ (F : Type) [Fintype F] [DecidableEq F], 2 ≤ Fintype.card F → ∀ (R W L D : Nat), W ≤ R → L ≤ W → ∀ (C : Finset (Fin R → F)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) → ∀ (g : Nat → Rat) (eps : Rat), (∀ k : Nat, 0 ≤ g k) → (∀ k : Nat, L + 1 ≤ k → g k = 0) → (∃ k : Nat, k ≤ L ∧ 0 ≤ g k ∧ g k ≠ 0) → 0 ≤ eps → eps ≠ 0 → (∀ k : Nat, k ≤ L → let q : Rat := (Fintype.card F : Rat); eps * g k ≤ (q * (D : Rat) - (q - 1) * (W : Rat) + (k : Rat) * (q - 2)) * g k + (if k = 0 then 0 else (k : Rat) * g (k - 1)) + (q - 1) * ((W - k : Nat) : Rat) * g (k + 1)) → let Q := Fintype.card F; (C.card : Rat) * eps ≤ ((Q : Rat) ^ (R - W)) * (Q : Rat) * (D : Rat) * Finset.sum (Finset.range (L + 1)) (fun k ↦ (Nat.choose W k : Rat) * (((Q - 1 : Nat) : Rat) ^ k))) → ∀ (r k : Nat), 4 ≤ r → 1 ≤ k → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], 256 ^ k + 12 * r + 16 ≤ Fintype.card F → let Q := Fintype.card F; (2 ≤ k → Nat.lt ((2 * k - 1) * k ^ (r - 2) * (Q ^ (r - 1) - (Q - 1) ^ (r - 1))) ((k * (Q - 1) + (2 * k - 1)) ^ (r - 1) - (k * (Q - 1)) ^ (r - 1))) ∧ ∃ M0 : Nat, ∀ (M R : Nat), M0 ≤ M → ∀ (mul : (Fin (r - 1) → Fin M → F) → (Fin M → F)), (∀ x : Fin (r - 1) → Fin M → F, (∀ a : Fin (r - 1), ∃ i : Fin M, x a i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0) → ∀ (A : Fin (r - 1) → Fin R → Fin M → F) (C : Fin R → Fin M → F), (∀ x : Fin (r - 1) → Fin M → F, ∀ o : Fin M, Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.prod (Finset.univ : Finset (Fin (r - 1))) (fun a ↦ Finset.sum (Finset.univ : Finset (Fin M)) (fun i ↦ A a l i * x a i))) * C l o) = mul x o) → ((k * (Q - 1) + (2 * k - 1)) ^ (r - 1) - (k * (Q - 1)) ^ (r - 1)) * M ≤ (2 * k - 1) * (k * (Q - 1)) ^ (r - 2) * R := by
  intro hMRRW1 r k hr hk F _ _ _ hQ
  refine ⟨fun hk2 => ExcessDoubling.strict_griesmer_superiority r k (Fintype.card F) (by omega) hk2
      (by have := ExcessDoubling.pow_ge_mul_16 k hk; omega),
    ExcessDoubling.excess_doubling_all_r hMRRW1 r k (by omega) hk F hQ⟩

#print axioms t_459bb1608ec6
#print axioms t_014c5ddd40ae

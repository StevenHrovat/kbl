import Mathlib

/-! ThreeAdicJump (kbl lean/toolkit, README 2da): pnp row 61254374873a (lead-minted, owner lead-equal, parent f634b893d83b; pnp desk,
council run-2330-1214, pnp/2026-12-14-2332, Celestia executor, no worker ask). Created with AI assistance.
English: if `2^e = 2^j + 3^k u` with `k > 0` and `3 ∤ u`, then `e - j = 2·3^(k-1)·z` for an integer `z`
with `3 ∤ z` and `u ≡ (-1)^j z (mod 3)`, for upward (`e ≥ j`) and downward (`e < j`) jumps alike.
Structure: `ord_three` (3^(m+1) ∣ 2^n - 1 → 2·3^m ∣ n, by induction on m) and `two_pow_mul`
(2^(2·3^m·q) = 1 + q·3^(m+1) + 3^(m+2)·w) restate the accepted rests cb9fdae964f0, 567d160fea1d and
a38e0b06612a (as og show lists them) and are proved here in full, with no `import OG.*`
(kbl docs/LEARNINGS.md: a rest may be missing from the judge's import list). The downward case reuses the
upward core with `-u` and the parity `(-1)^(e+n) = (-1)^e` for even `n`. No vETM brick is used: a counting
proof over Mathlib only. Break attempt: drop `¬ 3 ∣ u` and the claim fails at `e = j`, `u = 0`
(then `z = 0` is forced and `3 ∣ 0`), so the hypothesis is used. -/

lemma two_pow_ord (m : ℕ) : ∃ s : ℤ, (2:ℤ)^(2*3^m) = 1 + 3^(m+1) + 3^(m+2)*s := by
  induction m with
  | zero => exact ⟨0, by norm_num⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s + 3^m*(1+3*s)^2 + 3^(2*m)*(1+3*s)^3, ?_⟩
    rw [show 2*3^(m+1) = 2*3^m*3 by ring, pow_mul, hs]
    ring

lemma pow_lift (m : ℕ) (a : ℤ) (t : ℕ) :
    ∃ r : ℤ, (1 + 3^(m+1)*a)^t = 1 + (t:ℤ)*3^(m+1)*a + 3^(m+2)*r := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(t:ℤ)*3^m*a^2 + r*(1 + 3^(m+1)*a), ?_⟩
    rw [pow_succ, hr]; push_cast; ring

lemma two_pow_mul (m q : ℕ) : ∃ w : ℤ, (2:ℤ)^(2*3^m*q) = 1 + (q:ℤ)*3^(m+1) + 3^(m+2)*w := by
  obtain ⟨s, hs⟩ := two_pow_ord m
  obtain ⟨r, hr⟩ := pow_lift m (1 + 3*s) q
  refine ⟨(q:ℤ)*s + r, ?_⟩
  rw [pow_mul, hs, show (1:ℤ) + 3^(m+1) + 3^(m+2)*s = 1 + 3^(m+1)*(1+3*s) by ring, hr]
  ring

lemma ord_base (n : ℕ) (h : (3:ℤ) ∣ 2^n - 1) : 2 ∣ n := by
  have h2 : (((2:ℤ)^n - 1 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
  push_cast at h2
  have h3 : ((-1 : ZMod 3))^n = 1 := by
    have : (2 : ZMod 3) = -1 := by decide
    rw [← this]; exact sub_eq_zero.mp h2
  rcases Nat.even_or_odd n with he | ho
  · exact even_iff_two_dvd.mp he
  · exfalso; rw [ho.neg_one_pow] at h3; exact absurd h3 (by decide)

lemma ord_three (m n : ℕ) (h : (3:ℤ)^(m+1) ∣ 2^n - 1) : 2*3^m ∣ n := by
  induction m generalizing n with
  | zero => simpa using ord_base n (by simpa using h)
  | succ m ih =>
    have h' : (3:ℤ)^(m+1) ∣ 2^n - 1 := (pow_dvd_pow 3 (by omega)).trans h
    obtain ⟨q, rfl⟩ := ih n h'
    obtain ⟨w, hw⟩ := two_pow_mul m q
    rw [hw, show (1:ℤ) + q*3^(m+1) + 3^(m+2)*w - 1 = 3^(m+1)*(q + 3*w) by ring,
      show (3:ℤ)^(m+1+1) = 3^(m+1)*3 by ring] at h
    have h3 : (3:ℤ) ∣ q + 3*w := (mul_dvd_mul_iff_left (by positivity)).mp h
    have h4 : (3:ℤ) ∣ (q:ℤ) := by
      have := dvd_sub h3 (dvd_mul_right 3 w); simpa using this
    obtain ⟨q', hq'⟩ := Int.natCast_dvd_natCast.mp h4
    exact ⟨q', by rw [hq']; ring⟩

lemma core (m a n : ℕ) (v : ℤ) (h : (2:ℤ)^a * (2^n - 1) = 3^(m+1) * v) (hv : ¬ (3:ℤ) ∣ v) :
    ∃ q : ℕ, n = 2*3^m*q ∧ (3:ℤ) ∣ v - (-1)^a * q ∧ ¬ (3:ℤ) ∣ (q:ℤ) := by
  have hcop : IsCoprime ((3:ℤ)^(m+1)) ((2:ℤ)^a) := by
    apply IsCoprime.pow
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have hd : (3:ℤ)^(m+1) ∣ 2^n - 1 := hcop.dvd_of_dvd_mul_left ⟨v, h⟩
  obtain ⟨q, rfl⟩ := ord_three m n hd
  obtain ⟨w, hw⟩ := two_pow_mul m q
  have hv' : v = 2^a * (q + 3*w) := by
    have h1 : (3:ℤ)^(m+1) * (2^a * (q + 3*w)) = 3^(m+1) * v := by
      rw [← h, hw]; ring
    exact (mul_left_cancel₀ (by positivity) h1).symm
  refine ⟨q, rfl, ?_, ?_⟩
  · have h3 : (3:ℤ) ∣ 2^a - (-1)^a := by
      have := sub_dvd_pow_sub_pow (2:ℤ) (-1) a; norm_num at this; exact this
    rw [hv', show (2:ℤ)^a * (q + 3*w) - (-1)^a * q = q * (2^a - (-1)^a) + 3 * (2^a * w) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_mul_right _ _)
  · intro h3
    apply hv
    rw [hv']
    exact dvd_mul_of_dvd_right (dvd_add h3 (dvd_mul_right _ _)) _

theorem three_adic_jump_61254374873a :
    ∀ (k e j : ℕ) (u : ℤ), 0 < k →
    (2:ℤ)^e = 2^j + 3^k*u → ¬ (3:ℤ) ∣ u →
    ∃ z : ℤ, (e:ℤ) - j = 2*3^(k-1)*z ∧ (3:ℤ) ∣ u - (-1)^j*z ∧ ¬ (3:ℤ) ∣ z := by
  intro k e j u hk h hu
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases le_total j e with hje | hej
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hje
    have h' : (2:ℤ)^j * (2^n - 1) = 3^(m+1) * u := by rw [pow_add] at h; linear_combination h
    obtain ⟨q, hn, h1, h2⟩ := core m j n u h' hu
    refine ⟨q, ?_, h1, h2⟩
    rw [hn]; push_cast; ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hej
    have h' : (2:ℤ)^e * (2^n - 1) = 3^(m+1) * (-u) := by rw [pow_add] at h; linear_combination -h
    have hu' : ¬ (3:ℤ) ∣ -u := by rwa [dvd_neg]
    obtain ⟨q, hn, h1, h2⟩ := core m e n (-u) h' hu'
    refine ⟨-(q:ℤ), ?_, ?_, by rwa [dvd_neg]⟩
    · rw [hn]; push_cast; ring
    · have hpar : ((-1:ℤ))^(e + n) = (-1)^e := by
        rw [pow_add, hn, pow_mul, pow_mul]; norm_num
      rw [hpar, show u - (-1)^e * -(q:ℤ) = -(-u - (-1)^e * q) by ring, dvd_neg]
      exact h1

#print axioms three_adic_jump_61254374873a

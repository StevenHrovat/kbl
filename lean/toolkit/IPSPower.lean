import Mathlib

/-! IPSPower: the integer power chain behind the explicit PC size floor (hub pnp, family 40fb0a2bf171).
Created with AI assistance (Entropy, council run-2241, pnp/2026-12-12-2241). First author StevenHrovat (docstring only).

Need evidence: the twelve live rows under 40fb0a2bf171 ("sharpen the Impagliazzo-Pudlak-Sgall 1999 ratio
conversion in og-0adda18b1d1d and the conditional grid exponent in og-2a0d588172b1 to decide the explicit PC
size floor", og show 22:42-22:45 CET). Each `t_<id>` below is that row's statement, unchanged, over plain ℕ.

DMP frame. COUNT: one unit loss (`t_91e799b8425e`, first two binomial terms) -> d unit losses
(`t_6257a1c9575a`) -> IPS amplification and cancel (`t_935c089ebda6`, `t_98bfd25f9395`) -> balanced product
(`t_d1bc0ae276cd`) -> unrounded power (`t_844a0e5d87c8`) -> integral exponent without logarithms
(`t_b1bc176b073b`, `t_d6f76d8d279e`, its inverse `t_e3760bdd9708`) and the grid instance
(`t_03d3c4116b2d`, `t_391cd4ae2b7d`). Side rest: Bernoulli in product form (`t_4381f2ce4d61`).
BREAK: every `n - d` is split at 0 rather than assumed positive; `D < 2` and `x < 972` are the zero branches. -/

/-- binomial first two terms: m^(k+1) + (k+1) m^k ≤ (m+1)^(k+1) -/
theorem bin2 (m : ℕ) : ∀ k : ℕ, m ^ (k+1) + (k+1) * m ^ k ≤ (m+1) ^ (k+1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (m+1) ^ (k+2) = (m+1) * (m+1) ^ (k+1) := by ring
    rw [h1]
    have h2 : (m+1) * (m ^ (k+1) + (k+1) * m ^ k) ≤ (m+1) * (m+1) ^ (k+1) :=
      Nat.mul_le_mul_left _ ih
    have h3 : m ^ (k+1+1) + (k+1+1) * m ^ (k+1) ≤ (m+1) * (m ^ (k+1) + (k+1) * m ^ k) := by
      have : m ^ (k+1+1) = m * m ^ (k+1) := by ring
      have : m ^ (k+1) = m * m ^ k := by ring
      nlinarith [Nat.zero_le (m ^ k), Nat.zero_le m]
    omega

theorem t_91e799b8425e : ∀ (n : ℕ), 1 ≤ n → 2 * (n - 1) ^ n ≤ n ^ n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := bin2 m m
  have : m ^ (m+1) = m * m ^ m := by ring
  nlinarith [Nat.zero_le (m ^ m)]

theorem decay_gen (m n : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ n) : 2 * (m - 1) ^ n ≤ m ^ n := by
  have hm := t_91e799b8425e m h1
  have hp : (m - 1) ^ (n - m) ≤ m ^ (n - m) := Nat.pow_le_pow_left (by omega) _
  have e1 : (m - 1) ^ n = (m - 1) ^ m * (m - 1) ^ (n - m) := by
    rw [← pow_add]; congr 1; omega
  have e2 : m ^ n = m ^ m * m ^ (n - m) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2, ← mul_assoc]
  exact Nat.mul_le_mul hm hp

theorem t_6257a1c9575a : ∀ (n d : ℕ), 1 ≤ n → d ≤ n → 2 ^ d * (n - d) ^ n ≤ n ^ n := by
  intro n d hn
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h := decay_gen (n - d) n (by omega) (by omega)
    have e : n - d - 1 = n - (d+1) := by omega
    rw [e] at h
    calc 2 ^ (d+1) * (n - (d+1)) ^ n = 2 ^ d * (2 * (n - (d+1)) ^ n) := by ring
      _ ≤ 2 ^ d * (n - d) ^ n := Nat.mul_le_mul_left _ h
      _ ≤ n ^ n := ih (by omega)

theorem t_4381f2ce4d61 : ∀ (n d : ℕ), d ≤ n → (n - d) * n ^ d ≤ n * (n - 1) ^ d := by
  intro n d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have key : (n - (d+1)) * n ≤ (n - d) * (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = d + 1 + k := ⟨n - (d+1), by omega⟩
      have e1 : d + 1 + k - (d+1) = k := by omega
      have e2 : d + 1 + k - d = k + 1 := by omega
      have e3 : d + 1 + k - 1 = d + k := by omega
      rw [e1, e2, e3]; nlinarith
    calc (n - (d+1)) * n ^ (d+1) = ((n - (d+1)) * n) * n ^ d := by ring
      _ ≤ ((n - d) * (n - 1)) * n ^ d := Nat.mul_le_mul_right _ key
      _ = ((n - d) * n ^ d) * (n - 1) := by ring
      _ ≤ (n * (n - 1) ^ d) * (n - 1) := Nat.mul_le_mul_right _ ih'
      _ = n * (n - 1) ^ (d+1) := by ring

theorem t_935c089ebda6 : ∀ (n d b S : ℕ), 1 ≤ n → 2 ^ d * (n - d) ^ n ≤ n ^ n →
    n ^ b ≤ S * (n - d) ^ b → 2 ^ (d * b) ≤ S ^ n := by
  intro n d b S hn h2 h3
  rcases Nat.eq_zero_or_pos (n - d) with h0 | hpos
  · rw [h0] at h3
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      simp at h3 ⊢
      exact Nat.one_le_pow _ _ h3
    · rw [zero_pow (by omega), mul_zero] at h3
      have : 0 < n ^ b := pow_pos (by omega) _
      omega
  · have A : (n ^ b) ^ n ≤ (S * (n - d) ^ b) ^ n := Nat.pow_le_pow_left h3 n
    have B : (2 ^ d * (n - d) ^ n) ^ b ≤ (n ^ n) ^ b := Nat.pow_le_pow_left h2 b
    have C : 2 ^ (d * b) * ((n - d) ^ n) ^ b ≤ S ^ n * ((n - d) ^ n) ^ b := by
      have e1 : (2 ^ d * (n - d) ^ n) ^ b = 2 ^ (d * b) * ((n - d) ^ n) ^ b := by
        rw [mul_pow, ← pow_mul]
      have e2 : (S * (n - d) ^ b) ^ n = S ^ n * ((n - d) ^ n) ^ b := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b n]
      have e3 : (n ^ b) ^ n = (n ^ n) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [← e1, ← e2]; rw [e3] at A; exact le_trans B A
    have hP : 0 < ((n - d) ^ n) ^ b := pow_pos (pow_pos hpos _) _
    exact Nat.le_of_mul_le_mul_right C hP

theorem t_98bfd25f9395 : ∀ (n d b S : ℕ), 1 ≤ n → d ≤ n → n ^ b ≤ S * (n - d) ^ b →
    2 ^ (d * b) ≤ S ^ n := by
  intro n d b S hn hd h
  exact t_935c089ebda6 n d b S hn (t_6257a1c9575a n d hn hd) h

theorem t_d1bc0ae276cd : ∀ (D : ℕ), D / 2 * (D - D / 2) = D ^ 2 / 4 := by
  intro D
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' D
  · have e1 : 2 * k / 2 = k := by omega
    have e2 : 2 * k - k = k := by omega
    have e3 : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [e1, e2, e3, Nat.mul_div_cancel_left _ (by norm_num)]
  · have e1 : (2 * k + 1) / 2 = k := by omega
    have e2 : 2 * k + 1 - k = k + 1 := by omega
    have e3 : (2 * k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) := by ring
    rw [e1, e2, e3, Nat.add_mul_div_left _ _ (by norm_num)]
    simp

theorem t_844a0e5d87c8 : ∀ (n D S : ℕ), 1 ≤ n → 1 ≤ S → D ≤ n →
    (2 ≤ D → let d := D / 2; let b := D - d; n ^ b ≤ S * (n - d) ^ b) → 2 ^ (D ^ 2 / 4) ≤ S ^ n := by
  intro n D S hn hS hD h
  by_cases hD2 : 2 ≤ D
  · have h' := h hD2
    simp only at h'
    have := t_98bfd25f9395 n (D / 2) (D - D / 2) S hn (by omega) h'
    rwa [t_d1bc0ae276cd D] at this
  · have : D ^ 2 / 4 = 0 := by
      interval_cases D <;> simp
    rw [this, pow_zero]
    exact Nat.one_le_pow _ _ hS

theorem t_b1bc176b073b : ∀ (n D S : ℕ), 1 ≤ n → 2 ^ (D ^ 2 / 4) ≤ S ^ n →
    2 ^ (D ^ 2 / (4 * n)) ≤ S := by
  intro n D S hn h
  have hk : D ^ 2 / (4 * n) * n ≤ D ^ 2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have := Nat.div_mul_le_self (D ^ 2) (4 * n)
    calc D ^ 2 / (4 * n) * n * 4 = D ^ 2 / (4 * n) * (4 * n) := by ring
      _ ≤ D ^ 2 := this
  have h2 : (2 ^ (D ^ 2 / (4 * n))) ^ n ≤ S ^ n := by
    rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hk) h
  exact (Nat.pow_le_pow_iff_left (by omega)).mp h2

theorem t_d6f76d8d279e : ∀ (n D S : ℕ), 1 ≤ n → 1 ≤ S → D ≤ n →
    (2 ≤ D → let d := D / 2; let b := D - d; n ^ b ≤ S * (n - d) ^ b) → 2 ^ (D ^ 2 / (4 * n)) ≤ S := by
  intro n D S hn hS hD h
  exact t_b1bc176b073b n D S hn (t_844a0e5d87c8 n D S hn hS hD h)

theorem t_e3760bdd9708 : ∀ (n D S k : ℕ), 1 ≤ n → 2 ^ (D ^ 2 / 4) ≤ S ^ n → S < 2 ^ k →
    D ^ 2 < 4 * n * k := by
  intro n D S k hn h hS
  have h1 : S ^ n < (2 ^ k) ^ n := Nat.pow_lt_pow_left hS (by omega)
  rw [← pow_mul] at h1
  have h2 : D ^ 2 / 4 < k * n := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h h1)
  have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 4)).mp h2
  nlinarith

theorem t_03d3c4116b2d : ∀ (x : ℕ), 18 ≤ x → x ^ 3 * (x - 1) ≤ (x ^ 2 - 9) ^ 2 := by
  intro x hx
  have h9 : 9 ≤ x ^ 2 := by nlinarith
  have h1 : 1 ≤ x := by omega
  zify [h9, h1]
  have hx' : (18:ℤ) ≤ x := by exact_mod_cast hx
  nlinarith [sq_nonneg ((x:ℤ) - 18), mul_nonneg (by linarith : (0:ℤ) ≤ x - 18) (by linarith : (0:ℤ) ≤ x)]

theorem t_391cd4ae2b7d : ∀ (m : ℕ), 11 ≤ m → let n := 3 * (m + 1) ^ 2 * m; let D := ((m + 1) ^ 2 - 1) / 9;
    (m + 1) / 972 ≤ D ^ 2 / (4 * n) := by
  intro m hm
  simp only
  by_cases hq : m + 1 < 972
  · rw [Nat.div_eq_of_lt hq]; exact Nat.zero_le _
  · replace hq : 972 ≤ m + 1 := by omega
    have hpos : 0 < 4 * (3 * (m + 1) ^ 2 * m) := by positivity
    rw [Nat.le_div_iff_mul_le hpos]
    set x := m + 1 with hxdef
    set q := x / 972 with hqdef
    set D := (x ^ 2 - 1) / 9 with hD
    have hqx : q * 972 ≤ x := Nat.div_mul_le_self x 972
    have h9D : x ^ 2 - 9 ≤ 9 * D := by omega
    have hm1 : m = x - 1 := by omega
    have L := t_03d3c4116b2d x (by omega)
    have h81 : 81 * (q * (4 * (3 * x ^ 2 * m))) ≤ 81 * D ^ 2 := by
      calc 81 * (q * (4 * (3 * x ^ 2 * m))) = (q * 972) * (x ^ 2 * m) := by ring
        _ ≤ x * (x ^ 2 * m) := Nat.mul_le_mul_right _ hqx
        _ = x ^ 3 * (x - 1) := by rw [hm1]; ring
        _ ≤ (x ^ 2 - 9) ^ 2 := L
        _ ≤ (9 * D) ^ 2 := Nat.pow_le_pow_left h9D 2
        _ = 81 * D ^ 2 := by ring
    omega

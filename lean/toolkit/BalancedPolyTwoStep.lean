import Mathlib

/-!
# Balanced multilinear factor rigidity via uniform two-step (r = 2) subcube averaging

Toolkit brick 2jl extending bricks 2ja (BalancedPolyFactor.lean), 2ji (BalancedPolyZeroEdge.lean),
2jj (BalancedPolySevenEight.lean), and 2jk (BalancedPolyNine.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

## Overview

Fix a ≥ 3, m + k = a with 1 ≤ m and 2 ≤ k, B ⊆ Aᶜ with |B| = k, and suppose every a-subset R
with |R ∩ Aᶜ| < k satisfies u R = 0 ∧ v R = 0. For any (m + 2)-subset S ⊆ A, every m-subset
T ⊆ S lies in exactly two (m + 1)-subsets S.erase x (x ∈ S), giving exact integer averaging
identities between S ∪ B and the family {(S.erase x) ∪ B : x ∈ S}.

Using the nonnegativity invariant 2^k * u(T ∪ B) + 2^m * v(T ∪ B) ≥ 0, every (m + r)-subset
S' ⊆ A (r ∈ {1, 2}) has F(S' ∪ B) = 2^p with either p = m + r (forcing u = v = 0 on all
m-subsets of S'), or p ≤ m - 1, or p ≥ m + r + 1.

This brick proves three pure integer-arithmetic exclusions for r = 2 averaging:
1. `r2_arith_no_neg` (uniform for all 1 ≤ m ≤ 9, all k ≥ 2): p(S ∪ B) ≤ m - 1 is impossible,
   via the mod-4 congruence 4 ∣ (N_t + N_s - K - 2) combined with 2^k ∣ ∑_{S_s} 2^(k - s_x).
2. `r2_arith_no_pos_le_three` (uniform for all m ≥ 1, all k ≥ 2): p(S ∪ B) = m + 2 + d for
   d ∈ {1, 2, 3} is impossible, via the weighted invariant
   W(p) = 8 * (2^k * (2^p - 2^(m+1)) + 4 * 2^m * (2^(m+k+1-p) - 2^k)) ≥ 0
   (d = 1 and d = 3 fail mod 3; d = 2 forces c2 = 6 hence df ≥ 36 > 24).
3. `r2_arith_no_d4_k5` (uniform for all 1 ≤ m ≤ 6, k = 5): p(S ∪ B) = m + 6 (d = 4) is
   impossible, via W(p) = 900 * 2^(m+5), 16 * dg = -30, and (2^p - 2^(m+1)) + 2^m * (2^(m+6-p) - 32) ≤ 0.

Geometric corollaries:
- `uv_eq_zero_of_m_le_nine_k_le_four`: uniform vanishing for all 1 ≤ m ≤ 9, 2 ≤ k ≤ 4
  (in particular uniform k = 3 for all 4 ≤ a ≤ 12 and uniform k = 4 for all 5 ≤ a ≤ 13).
- `uv_eq_zero_of_m_le_six_k_eq_five`: uniform vanishing for all 1 ≤ m ≤ 6, k = 5.
- `all_zero_of_a_eq_ten` / `no_neg_u_of_a_eq_ten` and
  `all_zero_of_a_eq_eleven` / `no_neg_u_of_a_eq_eleven`: complete proofs of row d3cc2a9dd8f7
  at a = 10 and a = 11 (taking only the uniform k = 1 vanishing theorem of brick 2ji as hypothesis).

Created with AI assistance.
-/

namespace BalancedPolyTwoStep

def F (a : ℕ) (A : Finset (Fin (2 * a))) (u : Finset (Fin (2 * a)) → ℤ)
    (X : Finset (Fin (2 * a))) : ℤ :=
  (2 : ℤ) ^ (X ∩ A).card + ∑ R ∈ X.powersetCard a, u R

def G (a : ℕ) (A : Finset (Fin (2 * a))) (v : Finset (Fin (2 * a)) → ℤ)
    (X : Finset (Fin (2 * a))) : ℤ :=
  (2 : ℤ) ^ (X ∩ Aᶜ).card + ∑ R ∈ X.powersetCard a, v R

def Valid (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) : Prop :=
  ∀ X : Finset (Fin (2 * a)),
    0 < F a A u X ∧ 0 < G a A v X ∧ F a A u X * G a A v X = (2 : ℤ) ^ X.card ∧
    (F a A u X = 1 ↔ X ⊆ Aᶜ) ∧ (G a A v X = 1 ↔ X ⊆ A)

/-! ### Basic set and power-of-two helpers -/

lemma card_Ac (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a) : Aᶜ.card = a := by
  have h := Finset.card_compl A
  rw [Fintype.card_fin, hA] at h
  omega

lemma card_inter_add_compl (a : ℕ) (A X : Finset (Fin (2 * a))) :
    (X ∩ A).card + (X ∩ Aᶜ).card = X.card := by
  have h1 : Disjoint (X ∩ A) (X ∩ Aᶜ) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp hz2).2) (Finset.mem_inter.mp hz1).2
  have h2 : (X ∩ A) ∪ (X ∩ Aᶜ) = X := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    exact ⟨fun h => h.elim And.left And.left, fun hz => by by_cases hA : z ∈ A <;> simp [hz, hA]⟩
  rw [← Finset.card_union_of_disjoint h1, h2]

lemma valid_symm (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hV : Valid a A u v) : Valid a Aᶜ v u := by
  intro X
  obtain ⟨hFp, hGp, hmul, hF1, hG1⟩ := hV X
  have hFc : F a Aᶜ v X = G a A v X := rfl
  have hGc : G a Aᶜ u X = F a A u X := by unfold G F; rw [compl_compl]
  rw [hFc, hGc, compl_compl]
  exact ⟨hGp, hFp, by rw [mul_comm]; exact hmul, hG1, hF1⟩

lemma nat_pow_two_of_mul_eq_pow_two {x y n : ℕ} (h : x * y = 2 ^ n) :
    ∃ p ≤ n, x = 2 ^ p ∧ y = 2 ^ (n - p) := by
  have hxdvd : x ∣ 2 ^ n := ⟨y, h.symm⟩
  obtain ⟨p, hp, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hxdvd
  refine ⟨p, hp, rfl, ?_⟩
  have hpos : 0 < 2 ^ p := by positivity
  have hpow : 2 ^ p * 2 ^ (n - p) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hp]
  exact Nat.eq_of_mul_eq_mul_left hpos (h.trans hpow.symm)

lemma int_pow_two_of_mul_eq_pow_two {x y : ℤ} {n : ℕ}
    (hx : 0 < x) (hy : 0 < y) (h : x * y = (2 : ℤ) ^ n) :
    ∃ p ≤ n, x = (2 : ℤ) ^ p ∧ y = (2 : ℤ) ^ (n - p) := by
  lift x to ℕ using le_of_lt hx
  lift y to ℕ using le_of_lt hy
  have hnat : x * y = 2 ^ n := by exact_mod_cast h
  obtain ⟨p, hp, rfl, rfl⟩ := nat_pow_two_of_mul_eq_pow_two hnat
  exact ⟨p, hp, by norm_cast, by norm_cast⟩

lemma pow_two_int_pos (n : ℕ) : (0 : ℤ) < (2 : ℤ) ^ n := by positivity

lemma pow_two_eq_two_mul_pred {n : ℕ} (hn : 1 ≤ n) : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
  have h : n = (n - 1) + 1 := by omega
  calc (2 : ℤ) ^ n = (2 : ℤ) ^ ((n - 1) + 1) := by rw [← h]
    _ = 2 * (2 : ℤ) ^ (n - 1) := by rw [pow_succ]; ring

lemma u_v_A_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : u A = 0 ∧ v A = 0 := by
  obtain ⟨_, _, hmul, _, hG1⟩ := hV A
  have hGA1 : G a A v A = 1 := hG1.mpr (Finset.Subset.refl A)
  have hFA_pow : F a A u A = (2 : ℤ) ^ a := by rw [hGA1, mul_one, hA] at hmul; exact hmul
  have hAA : A ∩ A = A := Finset.inter_self A
  have hAAc : A ∩ Aᶜ = ∅ := by ext z; simp
  have hps : A.powersetCard a = {A} := by convert Finset.powersetCard_self A; exact hA.symm
  simp only [F, G, hAA, hAAc, Finset.card_empty, hA, hps, Finset.sum_singleton, pow_zero] at hFA_pow hGA1
  exact ⟨by linarith, by linarith⟩

/-! ### Nonnegativity invariant on single a-subsets and exponent exclusion for (m + r)-subsets -/

lemma single_uv_nonneg {a m k : ℕ} (hmk : m + k = a) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hRA : (R ∩ A).card = m) :
    0 ≤ (2 : ℤ) ^ k * u R + (2 : ℤ) ^ m * v R ∧
    ((2 : ℤ) ^ k * u R + (2 : ℤ) ^ m * v R = 0 ↔ u R = 0 ∧ v R = 0) := by
  have hRAc : (R ∩ Aᶜ).card = k := by
    have := card_inter_add_compl a A R; omega
  obtain ⟨hFp, hGp, hmul, _, _⟩ := hV R
  have hps : R.powersetCard a = {R} := by convert Finset.powersetCard_self R; exact hR.symm
  have hFR : F a A u R = (2 : ℤ) ^ m + u R := by
    simp only [F, hRA, hps, Finset.sum_singleton]
  have hGR : G a A v R = (2 : ℤ) ^ k + v R := by
    simp only [G, hRAc, hps, Finset.sum_singleton]
  rw [hR] at hmul
  obtain ⟨p, hp, hF2, hG2⟩ := int_pow_two_of_mul_eq_pow_two hFp hGp hmul
  have hu : u R = (2 : ℤ) ^ p - (2 : ℤ) ^ m := by linarith
  have hv : v R = (2 : ℤ) ^ (a - p) - (2 : ℤ) ^ k := by linarith
  have hcomb : (2 : ℤ) ^ k * u R + (2 : ℤ) ^ m * v R =
      (2 : ℤ) ^ (k + p) + (2 : ℤ) ^ (m + (a - p)) - 2 * (2 : ℤ) ^ a := by
    rw [hu, hv, mul_sub, mul_sub, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have e1 : k + m = a := by omega
    rw [e1, hmk]; ring
  have hsum_nonneg : 2 * (2 : ℤ) ^ a ≤ (2 : ℤ) ^ (k + p) + (2 : ℤ) ^ (m + (a - p)) := by
    rcases lt_trichotomy p m with hlt | heq | hgt
    · have h1 : m + (a - p) ≥ a + 1 := by omega
      have h2 : (2 : ℤ) ^ (a + 1) ≤ (2 : ℤ) ^ (m + (a - p)) :=
        pow_le_pow_right₀ (by norm_num) h1
      rw [pow_succ] at h2
      linarith [pow_two_int_pos (k + p)]
    · rw [heq]
      have e1 : k + m = a := by omega
      have e2 : m + (a - m) = a := by omega
      rw [e1, e2]; linarith
    · have h1 : k + p ≥ a + 1 := by omega
      have h2 : (2 : ℤ) ^ (a + 1) ≤ (2 : ℤ) ^ (k + p) :=
        pow_le_pow_right₀ (by norm_num) h1
      rw [pow_succ] at h2
      linarith [pow_two_int_pos (m + (a - p))]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hz
    have heq : (2 : ℤ) ^ (k + p) + (2 : ℤ) ^ (m + (a - p)) = 2 * (2 : ℤ) ^ a := by linarith
    have hpm : p = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : m + (a - p) ≥ a + 1 := by omega
        have h2 : (2 : ℤ) ^ (a + 1) ≤ (2 : ℤ) ^ (m + (a - p)) :=
          pow_le_pow_right₀ (by norm_num) h1
        rw [pow_succ] at h2
        linarith [pow_two_int_pos (k + p)]
      · have h1 : k + p ≥ a + 1 := by omega
        have h2 : (2 : ℤ) ^ (a + 1) ≤ (2 : ℤ) ^ (k + p) :=
          pow_le_pow_right₀ (by norm_num) h1
        rw [pow_succ] at h2
        linarith [pow_two_int_pos (m + (a - p))]
    rw [hpm] at hu hv
    have e2 : a - m = k := by omega
    rw [hu, hv, e2]; simp
  · rintro ⟨hu0, hv0⟩; rw [hu0, hv0]; ring

lemma middle_pow_lt {m k r p : ℕ} (h1 : m < p) (h2 : p < m + r) :
    (2 : ℤ) ^ (k + p) + (2 : ℤ) ^ (2 * m + k + r - p) <
      ((2 : ℤ) ^ r + 1) * (2 : ℤ) ^ (m + k) := by
  have h1' : (0 : ℤ) < ((2 : ℤ) ^ p - (2 : ℤ) ^ m) * ((2 : ℤ) ^ (m + r) - (2 : ℤ) ^ p) := by
    apply mul_pos
    · linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) h1]
    · linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) h2]
  have hmul : ((2 : ℤ) ^ p + (2 : ℤ) ^ (2 * m + r - p)) * (2 : ℤ) ^ p =
      ((2 : ℤ) ^ (m + r) + (2 : ℤ) ^ m) * (2 : ℤ) ^ p -
      ((2 : ℤ) ^ p - (2 : ℤ) ^ m) * ((2 : ℤ) ^ (m + r) - (2 : ℤ) ^ p) := by
    have e1 : 2 * m + r - p + p = m + (m + r) := by omega
    have hpow : (2 : ℤ) ^ (2 * m + r - p) * (2 : ℤ) ^ p = (2 : ℤ) ^ m * (2 : ℤ) ^ (m + r) := by
      rw [← pow_add, ← pow_add, e1]
    nlinarith
  have hlt : (2 : ℤ) ^ p + (2 : ℤ) ^ (2 * m + r - p) < (2 : ℤ) ^ (m + r) + (2 : ℤ) ^ m := by
    have hp_pos : (0 : ℤ) < (2 : ℤ) ^ p := pow_two_int_pos p
    nlinarith
  have hmulk := mul_lt_mul_of_pos_left hlt (pow_two_int_pos k)
  have e2 : k + (2 * m + r - p) = 2 * m + k + r - p := by omega
  have e3 : k + (m + r) = r + (m + k) := by omega
  have e4 : k + m = m + k := by omega
  have h5 : (2 : ℤ) ^ k * ((2 : ℤ) ^ p + (2 : ℤ) ^ (2 * m + r - p)) =
      (2 : ℤ) ^ (k + p) + (2 : ℤ) ^ (2 * m + k + r - p) := by
    rw [mul_add, ← pow_add, ← pow_add, e2]
  have h6 : (2 : ℤ) ^ k * ((2 : ℤ) ^ (m + r) + (2 : ℤ) ^ m) =
      ((2 : ℤ) ^ r + 1) * (2 : ℤ) ^ (m + k) := by
    rw [mul_add, ← pow_add, ← pow_add, e3, e4, pow_add]; ring
  linarith

/-! ### Pure integer arithmetic exclusion 1: q ≤ m - 1 for all 1 ≤ m ≤ 9, k ≥ 2 -/

lemma sum_pow_div_cases {α : Type*} [DecidableEq α] {k : ℕ} (hk : 2 ≤ k)
    {Ss : Finset α} {s : α → ℕ}
    (hs1 : ∀ x ∈ Ss, 1 ≤ s x)
    {K : ℕ} (hK : ∑ x ∈ Ss, (2 : ℤ) ^ (k - s x) = (K : ℤ) * (2 : ℤ) ^ k)
    (hcard : Ss.card ≤ 3) :
    (Ss.card = 0 ∧ K = 0 ∧ ∑ x ∈ Ss, ((2 : ℤ) ^ (1 + s x) - 2) = 0) ∨
    (Ss.card = 2 ∧ K = 1 ∧ ∑ x ∈ Ss, ((2 : ℤ) ^ (1 + s x) - 2) = 4) ∨
    (Ss.card = 3 ∧ K = 1 ∧ 14 ≤ ∑ x ∈ Ss, ((2 : ℤ) ^ (1 + s x) - 2)) := by
  have hterm_le : ∀ x ∈ Ss, (2 : ℤ) ^ (k - s x) ≤ (2 : ℤ) ^ (k - 1) := by
    intro x hx
    exact pow_le_pow_right₀ (by norm_num) (by have := hs1 x hx; omega)
  have hterm_pos : ∀ x ∈ Ss, (0 : ℤ) < (2 : ℤ) ^ (k - s x) := fun x _ => pow_two_int_pos _
  have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_two_eq_two_mul_pred (by omega)
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := pow_two_int_pos (k - 1)
  have hcards : Ss.card = 0 ∨ Ss.card = 1 ∨ Ss.card = 2 ∨ Ss.card = 3 := by omega
  rcases hcards with h0 | h1 | h2 | h3
  · left
    rw [Finset.card_eq_zero] at h0
    subst h0
    simp only [Finset.sum_empty, Finset.card_empty] at hK ⊢
    have hK0 : K = 0 := by
      have : (K : ℤ) = 0 := by nlinarith [pow_two_int_pos k]
      exact_mod_cast this
    exact ⟨trivial, hK0, trivial⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton] at hK
    have hle := hterm_le x (Finset.mem_singleton_self x)
    have hpos := hterm_pos x (Finset.mem_singleton_self x)
    have hK0 : (K : ℤ) = 0 := by
      have : (K : ℤ) * (2 * (2 : ℤ) ^ (k - 1)) ≤ (2 : ℤ) ^ (k - 1) := by rw [← h2k]; linarith
      nlinarith
    rw [hK0, zero_mul] at hK
    linarith
  · right; left
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    simp only [Finset.sum_pair hxy] at hK ⊢
    have hx := hterm_le x (by simp)
    have hy := hterm_le y (by simp)
    have hxp := hterm_pos x (by simp)
    have hyp := hterm_pos y (by simp)
    have hK1 : K = 1 := by
      have h1' : (K : ℤ) * (2 * (2 : ℤ) ^ (k - 1)) ≤ 2 * (2 : ℤ) ^ (k - 1) := by rw [← h2k]; linarith
      have h0' : 0 < (K : ℤ) * (2 * (2 : ℤ) ^ (k - 1)) := by rw [← h2k]; linarith
      have hKlt2 : (K : ℤ) ≤ 1 := by nlinarith
      have hKgt0 : (0 : ℤ) < (K : ℤ) := by nlinarith
      omega
    subst hK1
    simp only [Nat.cast_one, one_mul] at hK
    have hx_eq : (2 : ℤ) ^ (k - s x) = (2 : ℤ) ^ (k - 1) := by rw [h2k] at hK; linarith
    have hy_eq : (2 : ℤ) ^ (k - s y) = (2 : ℤ) ^ (k - 1) := by rw [h2k] at hK; linarith
    have hsx : s x = 1 := by
      by_contra hne
      have : k - s x < k - 1 := by have := hs1 x (by simp); omega
      have := pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) this
      linarith
    have hsy : s y = 1 := by
      by_contra hne
      have : k - s y < k - 1 := by have := hs1 y (by simp); omega
      have := pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) this
      linarith
    refine ⟨by simp [hxy], rfl, ?_⟩
    rw [hsx, hsy]; norm_num
  · right; right
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
    have hsum_eq : ∑ w ∈ ({x, y, z} : Finset α), (2 : ℤ) ^ (k - s w) =
        (2 : ℤ) ^ (k - s x) + (2 : ℤ) ^ (k - s y) + (2 : ℤ) ^ (k - s z) := by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]; ring
    rw [hsum_eq] at hK
    have hx := hterm_le x (by simp)
    have hy := hterm_le y (by simp)
    have hz := hterm_le z (by simp)
    have hxp := hterm_pos x (by simp)
    have hyp := hterm_pos y (by simp)
    have hzp := hterm_pos z (by simp)
    have hK1 : K = 1 := by
      have h1' : (K : ℤ) * (2 * (2 : ℤ) ^ (k - 1)) ≤ 3 * (2 : ℤ) ^ (k - 1) := by rw [← h2k]; linarith
      have h0' : 0 < (K : ℤ) * (2 * (2 : ℤ) ^ (k - 1)) := by rw [← h2k]; linarith
      have hKlt2 : (K : ℤ) ≤ 1 := by nlinarith
      have hKgt0 : (0 : ℤ) < (K : ℤ) := by nlinarith
      omega
    subst hK1
    simp only [Nat.cast_one, one_mul] at hK
    rw [h2k] at hK
    have hnot2 : ¬ (s x = 1 ∧ s y = 1) := by
      rintro ⟨h1', h2'⟩; rw [h1', h2'] at hK; linarith
    have hnot3 : ¬ (s x = 1 ∧ s z = 1) := by
      rintro ⟨h1', h2'⟩; rw [h1', h2'] at hK; linarith
    have hnot4 : ¬ (s y = 1 ∧ s z = 1) := by
      rintro ⟨h1', h2'⟩; rw [h1', h2'] at hK; linarith
    have hbound : ∀ w ∈ ({x, y, z} : Finset α),
        (if s w = 1 then (2 : ℤ) else 6) ≤ (2 : ℤ) ^ (1 + s w) - 2 := by
      intro w hw
      split_ifs with h1'
      · rw [h1']; norm_num
      · have hge2 : 2 ≤ s w := by have := hs1 w hw; omega
        have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ (1 + s w) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    have hsum_df : ∑ w ∈ ({x, y, z} : Finset α), ((2 : ℤ) ^ (1 + s w) - 2) =
        ((2 : ℤ) ^ (1 + s x) - 2) + ((2 : ℤ) ^ (1 + s y) - 2) + ((2 : ℤ) ^ (1 + s z) - 2) := by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]; ring
    have hbx := hbound x (by simp)
    have hby := hbound y (by simp)
    have hbz := hbound z (by simp)
    refine ⟨by simp [hxy, hxz, hyz], rfl, ?_⟩
    rw [hsum_df]
    by_cases h1x : s x = 1 <;> by_cases h1y : s y = 1 <;> by_cases h1z : s z = 1 <;>
      simp_all <;> linarith

theorem r2_arith_no_neg {α : Type*} [DecidableEq α] {m k : ℕ}
    (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hk2 : 2 ≤ k)
    {S : Finset α} (hScard : S.card = m + 2)
    {p : α → ℕ}
    (hp_valid : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 1 ∨ (m + 2 ≤ p x ∧ p x ≤ m + k))
    {q : ℕ} (_hq1 : 1 ≤ q) (hqm : q ≤ m - 1)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) = 2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
            2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k)) : False := by
  let St := S.filter (fun x => p x ≤ m - 1)
  let Ss := S.filter (fun x => m + 2 ≤ p x)
  have hdisj : Disjoint St Ss := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [St, Ss, Finset.mem_filter] at hx1 hx2; omega
  have hsub : St ∪ Ss ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hNtNs : St.card + Ss.card ≤ m + 2 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans (le_of_eq hScard)
  have hF_split : ∑ x ∈ St, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) +
      ∑ x ∈ Ss, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
      2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := by
    rw [← Finset.sum_union hdisj, ← hF]
    apply Finset.sum_subset hsub
    intro x hx hnot
    simp only [St, Ss, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
    rcases hp_valid x hx with ⟨_, hle⟩ | heq | ⟨hge, _⟩
    · exact absurd hle (hnot.1 hx)
    · rw [heq, sub_self]
    · exact absurd hge (hnot.2 hx)
  have hG_split : ∑ x ∈ St, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) +
      ∑ x ∈ Ss, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
      2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k) := by
    rw [← Finset.sum_union hdisj, ← hG]
    apply Finset.sum_subset hsub
    intro x hx hnot
    simp only [St, Ss, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
    rcases hp_valid x hx with ⟨_, hle⟩ | heq | ⟨hge, _⟩
    · exact absurd hle (hnot.1 hx)
    · have e : m + k + 1 - p x = k := by omega
      rw [e, sub_self]
    · exact absurd hge (hnot.2 hx)
  let s : α → ℕ := fun x => p x - (m + 1)
  let t : α → ℕ := fun x => m - p x
  let pr : ℕ := m - q
  have hpr1 : 1 ≤ pr := by dsimp [pr]; omega
  have hSdf_eq : ∑ x ∈ Ss, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
      (2 : ℤ) ^ m * ∑ x ∈ Ss, ((2 : ℤ) ^ (1 + s x) - 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Ss, Finset.mem_filter] at hx
    have e1 : p x = m + (1 + s x) := by dsimp [s]; omega
    rw [e1, mul_sub, ← pow_add, pow_succ]
  let Sdf : ℤ := ∑ x ∈ Ss, ((2 : ℤ) ^ (1 + s x) - 2)
  have hSdf_even : 2 ∣ Sdf := by
    apply Finset.dvd_sum
    intro x hx
    simp only [Ss, Finset.mem_filter] at hx
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ (1 + s x) := dvd_pow_self 2 (by omega)
    exact dvd_sub h2 (dvd_refl 2)
  have hSdf_ge : 2 * (Ss.card : ℤ) ≤ Sdf := by
    calc 2 * (Ss.card : ℤ) = ∑ _x ∈ Ss, (2 : ℤ) := by simp [mul_comm]
      _ ≤ Sdf := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [Ss, Finset.mem_filter] at hx
        have hge2 : 2 ≤ 1 + s x := by dsimp [s]; omega
        have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hge2
        linarith
  have hF_sum_t : ∑ x ∈ St, (2 : ℤ) ^ (p x) =
      (2 * (St.card : ℤ) - 8 - Sdf) * (2 : ℤ) ^ m + (2 : ℤ) ^ (q + 1) := by
    have h1 : ∑ x ∈ St, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
        (∑ x ∈ St, (2 : ℤ) ^ (p x)) - (St.card : ℤ) * (2 : ℤ) ^ (m + 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, hSdf_eq] at hF_split
    have h2m1 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
    have h2m2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_succ, pow_succ]; ring
    have h2q1 : (2 : ℤ) ^ (q + 1) = 2 * (2 : ℤ) ^ q := by rw [pow_succ]; ring
    change (∑ x ∈ St, (2 : ℤ) ^ (p x)) - (St.card : ℤ) * (2 : ℤ) ^ (m + 1) + (2 : ℤ) ^ m * Sdf =
      2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) at hF_split
    linear_combination hF_split + (St.card : ℤ) * h2m1 + h2q1 - 2 * h2m2
  have hSt_pos_bound : (0 : ℤ) ≤ ∑ x ∈ St, (2 : ℤ) ^ (p x) :=
    Finset.sum_nonneg fun x _ => le_of_lt (pow_two_int_pos _)
  have hSt_upper : ∑ x ∈ St, (2 : ℤ) ^ (p x) ≤ (St.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
    calc ∑ x ∈ St, (2 : ℤ) ^ (p x) ≤ ∑ _x ∈ St, (2 : ℤ) ^ (m - 1) := by
          apply Finset.sum_le_sum; intro x hx
          simp only [St, Finset.mem_filter] at hx
          exact pow_le_pow_right₀ (by norm_num) hx.2
      _ = (St.card : ℤ) * (2 : ℤ) ^ (m - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2q1_le : (2 : ℤ) ^ (q + 1) ≤ (2 : ℤ) ^ m :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2q1_pos : (0 : ℤ) < (2 : ℤ) ^ (q + 1) := pow_two_int_pos (q + 1)
  have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ m := pow_two_int_pos m
  have h2m_eq : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := pow_two_eq_two_mul_pred hm1
  have hM_nonneg : 0 ≤ 2 * (St.card : ℤ) - 8 - Sdf := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc⟩ := hSdf_even
    have hle2 : 2 * (St.card : ℤ) - 8 - Sdf ≤ -2 := by omega
    have : (2 * (St.card : ℤ) - 8 - Sdf) * (2 : ℤ) ^ m + (2 : ℤ) ^ (q + 1) ≤ -(2 : ℤ) ^ m := by
      nlinarith
    linarith
  have hNt_upper : 3 * (St.card : ℤ) < 16 + 2 * Sdf := by
    have h1 : (2 * (St.card : ℤ) - 8 - Sdf) * (2 * (2 : ℤ) ^ (m - 1)) <
        (St.card : ℤ) * (2 : ℤ) ^ (m - 1) := by rw [← h2m_eq]; linarith
    have hpos' : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := pow_two_int_pos (m - 1)
    nlinarith
  have hNt_ge_Ns : (St.card : ℤ) ≥ 4 + (Ss.card : ℤ) := by linarith
  have hNs_le3 : Ss.card ≤ 3 := by omega
  have hGt_eq : ∑ x ∈ St, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
      (2 : ℤ) ^ k * (∑ x ∈ St, (2 : ℤ) ^ (1 + t x) - (St.card : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, Finset.mul_sum, mul_comm ((2 : ℤ) ^ k)]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    simp only [St, Finset.mem_filter] at hx
    have e : m + k + 1 - p x = k + (1 + t x) := by dsimp [t]; omega
    rw [e, pow_add]
  have hGs_eq : ∑ x ∈ Ss, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
      (∑ x ∈ Ss, (2 : ℤ) ^ (k - s x)) - (Ss.card : ℤ) * (2 : ℤ) ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Ss, Finset.mem_filter] at hx
    have e : m + k + 1 - p x = k - s x := by dsimp [s]; omega
    rw [e]
  have hGrhs : 2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k) =
      (2 : ℤ) ^ k * ((2 : ℤ) ^ (3 + pr) - 2) := by
    have e : m + k + 2 - q = k + (2 + pr) := by dsimp [pr]; omega
    rw [e, pow_add, mul_sub, show (3 + pr) = (2 + pr) + 1 by omega, pow_succ]; ring
  rw [hGt_eq, hGs_eq, hGrhs] at hG_split
  let Kz : ℤ := (2 : ℤ) ^ (3 + pr) - 2 + (St.card : ℤ) + (Ss.card : ℤ) - ∑ x ∈ St, (2 : ℤ) ^ (1 + t x)
  have hSs_sum : ∑ x ∈ Ss, (2 : ℤ) ^ (k - s x) = Kz * (2 : ℤ) ^ k := by
    dsimp only [Kz]
    linear_combination hG_split
  have hKz_nonneg : 0 ≤ Kz := by
    have hnn : (0 : ℤ) ≤ ∑ x ∈ Ss, (2 : ℤ) ^ (k - s x) :=
      Finset.sum_nonneg fun x _ => le_of_lt (pow_two_int_pos _)
    rw [hSs_sum] at hnn
    exact nonneg_of_mul_nonneg_left hnn (pow_two_int_pos k)
  lift Kz to ℕ using hKz_nonneg with K hK_eq
  have hdvd4_t : (4 : ℤ) ∣ ∑ x ∈ St, (2 : ℤ) ^ (1 + t x) := by
    apply Finset.dvd_sum
    intro x hx
    simp only [St, Finset.mem_filter] at hx
    have hge2 : 2 ≤ 1 + t x := by dsimp [t]; omega
    have : (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ (1 + t x) := pow_dvd_pow 2 hge2
    simpa using this
  have hdvd4_pr : (4 : ℤ) ∣ (2 : ℤ) ^ (3 + pr) := by
    have : (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ (3 + pr) := pow_dvd_pow 2 (by omega)
    simpa using this
  have hmod4 : (4 : ℤ) ∣ ((St.card : ℤ) + (Ss.card : ℤ) - (K : ℤ) - 2) := by
    have heq : (St.card : ℤ) + (Ss.card : ℤ) - (K : ℤ) - 2 =
        (∑ x ∈ St, (2 : ℤ) ^ (1 + t x)) - (2 : ℤ) ^ (3 + pr) := by
      have : (K : ℤ) = (2 : ℤ) ^ (3 + pr) - 2 + (St.card : ℤ) + (Ss.card : ℤ) -
          ∑ x ∈ St, (2 : ℤ) ^ (1 + t x) := hK_eq
      linarith
    rw [heq]
    exact dvd_sub hdvd4_t hdvd4_pr
  have hs1 : ∀ x ∈ Ss, 1 ≤ s x := by
    intro x hx; simp only [Ss, Finset.mem_filter] at hx; dsimp [s]; omega
  rcases sum_pow_div_cases hk2 hs1 hSs_sum hNs_le3 with
    ⟨hNs0, hK0, hSdf0⟩ | ⟨hNs2, hK1, hSdf4⟩ | ⟨hNs3, hK1, hSdf14⟩
  · have hSdf_eq0 : Sdf = 0 := hSdf0
    rw [hNs0, hK0] at hmod4
    obtain ⟨c, hc⟩ := hmod4
    omega
  · have hSdf_eq4 : Sdf = 4 := hSdf4
    rw [hNs2, hK1] at hmod4
    obtain ⟨c, hc⟩ := hmod4
    omega
  · have hSdf_ge14 : 14 ≤ Sdf := hSdf14
    omega

/-! ### Pure integer arithmetic exclusions 2 & 3: q = m + 2 + d for d ∈ {1, 2, 3} (all m, k)
    and d = 4 (m ≤ 6, k = 5) -/

def W (m k p : ℕ) : ℤ :=
  8 * ((2 : ℤ) ^ k * ((2 : ℤ) ^ p - (2 : ℤ) ^ (m + 1)) +
       4 * (2 : ℤ) ^ m * ((2 : ℤ) ^ (m + k + 1 - p) - (2 : ℤ) ^ k))

lemma W_expand (m k p : ℕ) :
    W m k p = 8 * (2 : ℤ) ^ (k + p) - 16 * (2 : ℤ) ^ (m + k) +
      32 * (2 : ℤ) ^ (m + (m + k + 1 - p)) - 32 * (2 : ℤ) ^ (m + k) := by
  unfold W
  have h1 : (2 : ℤ) ^ k * (2 : ℤ) ^ p = (2 : ℤ) ^ (k + p) := (pow_add 2 k p).symm
  have h2 : (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ (m + k) := by
    rw [← pow_add, show k + (m + 1) = (m + k) + 1 by omega, pow_succ]; ring
  have h3 : (2 : ℤ) ^ m * (2 : ℤ) ^ (m + k + 1 - p) = (2 : ℤ) ^ (m + (m + k + 1 - p)) :=
    (pow_add 2 m _).symm
  have h4 : (2 : ℤ) ^ m * (2 : ℤ) ^ k = (2 : ℤ) ^ (m + k) := (pow_add 2 m k).symm
  linear_combination 8 * h1 - 8 * h2 + 32 * h3 - 32 * h4

lemma W_eq_m1 (m k : ℕ) : W m k (m + 1) = 0 := by
  unfold W; rw [show m + k + 1 - (m + 1) = k by omega]; ring

lemma W_eq_m2 {m k : ℕ} (hk : 1 ≤ k) : W m k (m + 2) = 0 := by
  rw [W_expand, show m + k + 1 - (m + 2) = k - 1 by omega]
  have h1 : (2 : ℤ) ^ (k + (m + 2)) = 4 * (2 : ℤ) ^ (m + k) := by
    rw [show k + (m + 2) = (m + k) + 2 by omega, pow_succ, pow_succ]; ring
  have h3 : (2 : ℤ) ^ (m + k) = 2 * (2 : ℤ) ^ (m + (k - 1)) := by
    rw [show m + k = (m + (k - 1)) + 1 by omega, pow_succ]; ring
  linarith

lemma W_eq_m3 {m k : ℕ} (hk : 2 ≤ k) : W m k (m + 3) = 24 * (2 : ℤ) ^ (m + k) := by
  rw [W_expand, show m + k + 1 - (m + 3) = k - 2 by omega]
  have h1 : (2 : ℤ) ^ (k + (m + 3)) = 8 * (2 : ℤ) ^ (m + k) := by
    rw [show k + (m + 3) = (m + k) + 3 by omega, pow_succ, pow_succ, pow_succ]; ring
  have h3 : (2 : ℤ) ^ (m + k) = 4 * (2 : ℤ) ^ (m + (k - 2)) := by
    rw [show m + k = (m + (k - 2)) + 2 by omega, pow_succ, pow_succ]; ring
  linarith

lemma W_eq_m4 {m k : ℕ} (hk : 3 ≤ k) : W m k (m + 4) = 84 * (2 : ℤ) ^ (m + k) := by
  rw [W_expand, show m + k + 1 - (m + 4) = k - 3 by omega]
  have h1 : (2 : ℤ) ^ (k + (m + 4)) = 16 * (2 : ℤ) ^ (m + k) := by
    rw [show k + (m + 4) = (m + k) + 4 by omega, pow_succ, pow_succ, pow_succ, pow_succ]; ring
  have h3 : (2 : ℤ) ^ (m + k) = 8 * (2 : ℤ) ^ (m + (k - 3)) := by
    rw [show m + k = (m + (k - 3)) + 3 by omega, pow_succ, pow_succ, pow_succ]; ring
  linarith

lemma W_eq_m5 {m k : ℕ} (hk : 4 ≤ k) : W m k (m + 5) = 210 * (2 : ℤ) ^ (m + k) := by
  rw [W_expand, show m + k + 1 - (m + 5) = k - 4 by omega]
  have h1 : (2 : ℤ) ^ (k + (m + 5)) = 32 * (2 : ℤ) ^ (m + k) := by
    rw [show k + (m + 5) = (m + k) + 5 by omega, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]; ring
  have h3 : (2 : ℤ) ^ (m + k) = 16 * (2 : ℤ) ^ (m + (k - 4)) := by
    rw [show m + k = (m + (k - 4)) + 4 by omega, pow_succ, pow_succ, pow_succ, pow_succ]; ring
  linarith

lemma W_ge_m6 {m k p : ℕ} (hp : m + 6 ≤ p) : 464 * (2 : ℤ) ^ (m + k) ≤ W m k p := by
  rw [W_expand]
  have h1 : 64 * (2 : ℤ) ^ (m + k) ≤ (2 : ℤ) ^ (k + p) := by
    have : (2 : ℤ) ^ ((m + k) + 6) ≤ (2 : ℤ) ^ (k + p) := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [pow_succ] at this; linarith
  linarith [pow_two_int_pos (m + (m + k + 1 - p))]

lemma W_eq_sub1 {m k : ℕ} (hm : 1 ≤ m) : W m k (m - 1) = 84 * (2 : ℤ) ^ (m + k) := by
  rw [W_expand, show m + k + 1 - (m - 1) = k + 2 by omega]
  have h1 : (2 : ℤ) ^ (m + k) = 2 * (2 : ℤ) ^ (k + (m - 1)) := by
    rw [show m + k = (k + (m - 1)) + 1 by omega, pow_succ]; ring
  have h3 : (2 : ℤ) ^ (m + (k + 2)) = 4 * (2 : ℤ) ^ (m + k) := by
    rw [show m + (k + 2) = (m + k) + 2 by omega, pow_succ, pow_succ]; ring
  linarith

lemma W_eq_sub2 {m k : ℕ} (hm : 2 ≤ m) : W m k (m - 2) = 210 * (2 : ℤ) ^ (m + k) := by
  rw [W_expand, show m + k + 1 - (m - 2) = k + 3 by omega]
  have h1 : (2 : ℤ) ^ (m + k) = 4 * (2 : ℤ) ^ (k + (m - 2)) := by
    rw [show m + k = (k + (m - 2)) + 2 by omega, pow_succ, pow_succ]; ring
  have h3 : (2 : ℤ) ^ (m + (k + 3)) = 8 * (2 : ℤ) ^ (m + k) := by
    rw [show m + (k + 3) = (m + k) + 3 by omega, pow_succ, pow_succ, pow_succ]; ring
  linarith

lemma W_eq_sub3 {m k : ℕ} (hm : 3 ≤ m) : W m k (m - 3) = 465 * (2 : ℤ) ^ (m + k) := by
  rw [W_expand, show m + k + 1 - (m - 3) = k + 4 by omega]
  have h1 : (2 : ℤ) ^ (m + k) = 8 * (2 : ℤ) ^ (k + (m - 3)) := by
    rw [show m + k = (k + (m - 3)) + 3 by omega, pow_succ, pow_succ, pow_succ]; ring
  have h3 : (2 : ℤ) ^ (m + (k + 4)) = 16 * (2 : ℤ) ^ (m + k) := by
    rw [show m + (k + 4) = (m + k) + 4 by omega, pow_succ, pow_succ, pow_succ, pow_succ]; ring
  linarith

lemma W_ge_sub4 {m k p : ℕ} (hp : p + 4 ≤ m) : 976 * (2 : ℤ) ^ (m + k) ≤ W m k p := by
  rw [W_expand]
  have h1 : 32 * (2 : ℤ) ^ (m + k) ≤ (2 : ℤ) ^ (m + (m + k + 1 - p)) := by
    have : (2 : ℤ) ^ ((m + k) + 5) ≤ (2 : ℤ) ^ (m + (m + k + 1 - p)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [pow_succ] at this; linarith
  linarith [pow_two_int_pos (k + p)]

lemma W_nonneg {m k p : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hp : (1 ≤ p ∧ p ≤ m - 1) ∨ p = m + 1 ∨ (m + 2 ≤ p ∧ p ≤ m + k)) :
    0 ≤ W m k p := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (m + k) := pow_two_int_pos (m + k)
  rcases hp with ⟨hp1, hpm⟩ | rfl | ⟨hpm2, hpmk⟩
  · by_cases h1 : p = m - 1
    · rw [h1, W_eq_sub1 hm]; positivity
    · by_cases h2 : p = m - 2
      · rw [h2, W_eq_sub2 (by omega)]; positivity
      · by_cases h3 : p = m - 3
        · rw [h3, W_eq_sub3 (by omega)]; positivity
        · linarith [W_ge_sub4 (m := m) (k := k) (p := p) (by omega)]
  · rw [W_eq_m1]
  · by_cases h2 : p = m + 2
    · rw [h2, W_eq_m2 (by omega)]
    · by_cases h3 : p = m + 3
      · rw [h3, W_eq_m3 hk]; positivity
      · by_cases h4 : p = m + 4
        · rw [h4, W_eq_m4 (by omega)]; positivity
        · by_cases h5 : p = m + 5
          · rw [h5, W_eq_m5 (by omega)]; positivity
          · linarith [W_ge_m6 (m := m) (k := k) (p := p) (by omega)]

/-- Uniform arithmetic exclusion 2: for all m ≥ 1 and all k ≥ 2, r = 2 averaging forbids
    q = m + 2 + d for d ∈ {1, 2, 3}. -/
theorem r2_arith_no_pos_le_three {α : Type*} [DecidableEq α] {m k : ℕ}
    (hm1 : 1 ≤ m) (hk2 : 2 ≤ k)
    {S : Finset α}
    {p : α → ℕ}
    (hp_valid : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 1 ∨ (m + 2 ≤ p x ∧ p x ≤ m + k))
    {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3) (hdk : d ≤ k - 1)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
            2 * ((2 : ℤ) ^ (m + 2 + d) - (2 : ℤ) ^ (m + 2)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
            2 * ((2 : ℤ) ^ (k - d) - (2 : ℤ) ^ k)) : False := by
  have hWsum : ∑ x ∈ S, W m k (p x) =
      8 * ((2 : ℤ) ^ k * (2 * ((2 : ℤ) ^ (m + 2 + d) - (2 : ℤ) ^ (m + 2))) +
           4 * (2 : ℤ) ^ m * (2 * ((2 : ℤ) ^ (k - d) - (2 : ℤ) ^ k))) := by
    rw [← hF, ← hG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    rfl
  have hWnn : ∀ x ∈ S, 0 ≤ W m k (p x) := fun x hx => W_nonneg hm1 hk2 (hp_valid x hx)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (m + k) := pow_two_int_pos (m + k)
  have htarget : ∑ x ∈ S, W m k (p x) =
      (if d = 1 then 32 else if d = 2 then 144 else 392) * (2 : ℤ) ^ (m + k) := by
    rw [hWsum]
    rcases hd with rfl | rfl | rfl
    · simp only [ite_true]
      have h1 : (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 2 + 1) = 8 * (2 : ℤ) ^ (m + k) := by
        rw [← pow_add, show k + (m + 2 + 1) = (m + k) + 3 by omega, pow_succ, pow_succ, pow_succ]; ring
      have h2 : (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ (m + k) := by
        rw [← pow_add, show k + (m + 2) = (m + k) + 2 by omega, pow_succ, pow_succ]; ring
      have h3 : (2 : ℤ) ^ (m + k) = 2 * ((2 : ℤ) ^ m * (2 : ℤ) ^ (k - 1)) := by
        rw [← pow_add, show m + k = (m + (k - 1)) + 1 by omega, pow_succ]; ring
      have h4 : (2 : ℤ) ^ m * (2 : ℤ) ^ k = (2 : ℤ) ^ (m + k) := by rw [← pow_add]
      linarith
    · simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
      have h1 : (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 2 + 2) = 16 * (2 : ℤ) ^ (m + k) := by
        rw [← pow_add, show k + (m + 2 + 2) = (m + k) + 4 by omega, pow_succ, pow_succ, pow_succ, pow_succ]; ring
      have h2 : (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ (m + k) := by
        rw [← pow_add, show k + (m + 2) = (m + k) + 2 by omega, pow_succ, pow_succ]; ring
      have h3 : (2 : ℤ) ^ (m + k) = 4 * ((2 : ℤ) ^ m * (2 : ℤ) ^ (k - 2)) := by
        rw [← pow_add, show m + k = (m + (k - 2)) + 2 by omega, pow_succ, pow_succ]; ring
      have h4 : (2 : ℤ) ^ m * (2 : ℤ) ^ k = (2 : ℤ) ^ (m + k) := by rw [← pow_add]
      linarith
    · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false]
      have h1 : (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 2 + 3) = 32 * (2 : ℤ) ^ (m + k) := by
        rw [← pow_add, show k + (m + 2 + 3) = (m + k) + 5 by omega, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]; ring
      have h2 : (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ (m + k) := by
        rw [← pow_add, show k + (m + 2) = (m + k) + 2 by omega, pow_succ, pow_succ]; ring
      have h3 : (2 : ℤ) ^ (m + k) = 8 * ((2 : ℤ) ^ m * (2 : ℤ) ^ (k - 3)) := by
        rw [← pow_add, show m + k = (m + (k - 3)) + 3 by omega, pow_succ, pow_succ, pow_succ]; ring
      have h4 : (2 : ℤ) ^ m * (2 : ℤ) ^ k = (2 : ℤ) ^ (m + k) := by rw [← pow_add]
      linarith
  have hW_le_392 : ∀ x ∈ S, W m k (p x) ≤ 392 * (2 : ℤ) ^ (m + k) := by
    intro x hx
    have hle : W m k (p x) ≤ ∑ y ∈ S, W m k (p y) := Finset.single_le_sum hWnn hx
    have hT : (if d = 1 then (32 : ℤ) else if d = 2 then 144 else 392) ≤ 392 := by
      rcases hd with rfl | rfl | rfl <;> norm_num
    nlinarith
  have hno_big : ∀ x ∈ S,
      p x = m + 1 ∨ p x = m + 2 ∨ p x = m + 3 ∨
      p x = m + 4 ∨ p x = m - 1 ∨ p x = m + 5 ∨ p x = m - 2 := by
    intro x hx
    have hle := hW_le_392 x hx
    rcases hp_valid x hx with ⟨hp1, hpm⟩ | heq | ⟨hpm2, hpmk⟩
    · by_cases h1 : p x = m - 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · by_cases h2 : p x = m - 2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))
        · by_cases h3 : p x = m - 3
          · have := W_eq_sub3 (m := m) (k := k) (by omega); rw [h3] at hle; linarith
          · have := W_ge_sub4 (m := m) (k := k) (p := p x) (by omega); linarith
    · exact Or.inl heq
    · by_cases h2 : p x = m + 2
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : p x = m + 3
        · exact Or.inr (Or.inr (Or.inl h3))
        · by_cases h4 : p x = m + 4
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · by_cases h5 : p x = m + 5
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
            · have := W_ge_m6 (m := m) (k := k) (p := p x) (by omega); linarith
  let S2 := S.filter (fun x => p x = m + 3)
  let S3 := S.filter (fun x => p x = m + 4 ∨ p x = m - 1)
  let S4 := S.filter (fun x => p x = m + 5 ∨ p x = m - 2)
  have hsum_counts : ∑ x ∈ S, W m k (p x) =
      (24 * (S2.card : ℤ) + 84 * (S3.card : ℤ) + 210 * (S4.card : ℤ)) * (2 : ℤ) ^ (m + k) := by
    have hpt : ∀ x ∈ S, W m k (p x) =
        ((if p x = m + 3 then (24 : ℤ) else 0) +
         (if p x = m + 4 ∨ p x = m - 1 then 84 else 0) +
         (if p x = m + 5 ∨ p x = m - 2 then 210 else 0)) * (2 : ℤ) ^ (m + k) := by
      intro x hx
      rcases hno_big x hx with h | h | h | h | h | h | h
      · rw [h, W_eq_m1]; simp [show m + 1 ≠ m - 1 by omega, show m + 1 ≠ m - 2 by omega]
      · rw [h, W_eq_m2 (by omega)]; simp [show m + 2 ≠ m - 1 by omega, show m + 2 ≠ m - 2 by omega]
      · rw [h, W_eq_m3 hk2]; simp [show m + 3 ≠ m - 1 by omega, show m + 3 ≠ m - 2 by omega]
      · have hk3 : 3 ≤ k := by rcases hp_valid x hx with ⟨_, _⟩ | _ | ⟨_, _⟩ <;> omega
        rw [h, W_eq_m4 hk3]; simp [show m + 4 ≠ m - 2 by omega]
      · rw [h, W_eq_sub1 hm1]
        have hm1_ne : m - 1 ≠ m + 3 ∧ m - 1 ≠ m + 5 ∧ m - 1 ≠ m - 2 := by
          rcases hp_valid x hx with ⟨_, _⟩ | _ | ⟨_, _⟩ <;> omega
        simp [hm1_ne.1, hm1_ne.2.1, hm1_ne.2.2]
      · have hk4 : 4 ≤ k := by rcases hp_valid x hx with ⟨_, _⟩ | _ | ⟨_, _⟩ <;> omega
        rw [h, W_eq_m5 hk4]; simp [show m + 5 ≠ m - 1 by omega]
      · have hm2 : 2 ≤ m := by rcases hp_valid x hx with ⟨_, _⟩ | _ | ⟨_, _⟩ <;> omega
        rw [h, W_eq_sub2 hm2]
        simp [show m - 2 ≠ m + 3 by omega, show m - 2 ≠ m + 4 by omega, show m - 2 ≠ m - 1 by omega]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, S2, S3, S4]
    ring
  have hcount_eq : 24 * (S2.card : ℤ) + 84 * (S3.card : ℤ) + 210 * (S4.card : ℤ) =
      if d = 1 then 32 else if d = 2 then 144 else 392 := by
    have : (24 * (S2.card : ℤ) + 84 * (S3.card : ℤ) + 210 * (S4.card : ℤ)) * (2 : ℤ) ^ (m + k) =
        (if d = 1 then 32 else if d = 2 then 144 else 392) * (2 : ℤ) ^ (m + k) := by linarith
    exact mul_right_cancel₀ (ne_of_gt hpos) this
  rcases hd with rfl | rfl | rfl
  · simp only [ite_true] at hcount_eq; omega
  · simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true] at hcount_eq
    have hc4 : S4.card = 0 := by omega
    have hc3 : S3.card = 0 := by omega
    have hc2 : S2.card = 6 := by omega
    have hF_ge : 36 * (2 : ℤ) ^ m ≤ ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) := by
      have hterm : ∀ x ∈ S,
          (if p x = m + 3 then 6 * (2 : ℤ) ^ m else 0) ≤ (2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1) := by
        intro x hx
        have hnot3 : ¬ (p x = m + 4 ∨ p x = m - 1) := by
          intro h; have : x ∈ S3 := Finset.mem_filter.mpr ⟨hx, h⟩
          have := Finset.card_pos.mpr ⟨x, this⟩; omega
        have hnot4 : ¬ (p x = m + 5 ∨ p x = m - 2) := by
          intro h; have : x ∈ S4 := Finset.mem_filter.mpr ⟨hx, h⟩
          have := Finset.card_pos.mpr ⟨x, this⟩; omega
        rcases hno_big x hx with h | h | h | h | h | h | h
        · rw [h]; simp
        · rw [h]; simp
          have : (2 : ℤ) ^ (m + 1) ≤ (2 : ℤ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        · rw [h]; simp only [ite_true]
          have h1 : (2 : ℤ) ^ (m + 3) = 8 * (2 : ℤ) ^ m := by rw [pow_succ, pow_succ, pow_succ]; ring
          have h2 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
          linarith
        · exact absurd (Or.inl h) hnot3
        · exact absurd (Or.inr h) hnot3
        · exact absurd (Or.inl h) hnot4
        · exact absurd (Or.inr h) hnot4
      calc 36 * (2 : ℤ) ^ m = (S2.card : ℤ) * (6 * (2 : ℤ) ^ m) := by rw [hc2]; ring
        _ = ∑ x ∈ S, (if p x = m + 3 then 6 * (2 : ℤ) ^ m else 0) := by
            rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
        _ ≤ ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) := Finset.sum_le_sum hterm
    have hFrhs : 2 * ((2 : ℤ) ^ (m + 2 + 2) - (2 : ℤ) ^ (m + 2)) = 24 * (2 : ℤ) ^ m := by
      have h1 : (2 : ℤ) ^ (m + 2 + 2) = 16 * (2 : ℤ) ^ m := by
        rw [show m + 2 + 2 = m + 4 by omega, pow_succ, pow_succ, pow_succ, pow_succ]; ring
      have h2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_succ, pow_succ]; ring
      linarith
    linarith [pow_two_int_pos m]
  · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false] at hcount_eq
    omega

/-- Uniform arithmetic exclusion 3: for all 1 ≤ m ≤ 6 and k = 5, r = 2 averaging forbids
    q = m + 6 (d = 4). -/
theorem r2_arith_no_d4_k5 {α : Type*} [DecidableEq α] {m : ℕ}
    (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    {S : Finset α} (hScard : S.card = m + 2)
    {p : α → ℕ}
    (hp_valid : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 1 ∨ (m + 2 ≤ p x ∧ p x ≤ m + 5))
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
            2 * ((2 : ℤ) ^ (m + 6) - (2 : ℤ) ^ (m + 2)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + 6 - p x) - 32) = 2 * (2 - 32)) : False := by
  have hWsum : ∑ x ∈ S, W m 5 (p x) = 900 * (2 : ℤ) ^ (m + 5) := by
    have h1 : ∑ x ∈ S, W m 5 (p x) =
        8 * ((2 : ℤ) ^ 5 * (2 * ((2 : ℤ) ^ (m + 6) - (2 : ℤ) ^ (m + 2))) +
             4 * (2 : ℤ) ^ m * (2 * (2 - 32))) := by
      rw [← hF, ← hG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      unfold W; norm_num
    rw [h1]
    have hm6' : (2 : ℤ) ^ (m + 6) = 64 * (2 : ℤ) ^ m := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]; ring
    have hm5' : (2 : ℤ) ^ (m + 5) = 32 * (2 : ℤ) ^ m := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]; ring
    have hm2' : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_succ, pow_succ]; ring
    linarith
  have hWnn : ∀ x ∈ S, 0 ≤ W m 5 (p x) := fun x hx => W_nonneg hm1 (by omega) (hp_valid x hx)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (m + 5) := pow_two_int_pos (m + 5)
  have hno_sub4 : ∀ x ∈ S, ¬ (p x + 4 ≤ m) := by
    intro x hx hle
    have h1 : W m 5 (p x) ≤ 900 * (2 : ℤ) ^ (m + 5) := hWsum ▸ Finset.single_le_sum hWnn hx
    have h2 := W_ge_sub4 (m := m) (k := 5) (p := p x) hle
    linarith
  have hno_sub3 : ∀ x ∈ S, p x ≠ m - 3 := by
    let S2 := S.filter (fun x => p x = m + 3)
    let S3 := S.filter (fun x => p x = m + 4 ∨ p x = m - 1)
    let S4 := S.filter (fun x => p x = m + 5 ∨ p x = m - 2)
    let S5 := S.filter (fun x => p x = m - 3)
    have hpt : ∀ x ∈ S, W m 5 (p x) =
        ((if p x = m + 3 then (24 : ℤ) else 0) +
         (if p x = m + 4 ∨ p x = m - 1 then 84 else 0) +
         (if p x = m + 5 ∨ p x = m - 2 then 210 else 0) +
         (if p x = m - 3 then 465 else 0)) * (2 : ℤ) ^ (m + 5) := by
      intro x hx
      have hns4 := hno_sub4 x hx
      rcases hp_valid x hx with ⟨hp1, hpm⟩ | h | ⟨hpm2, hpm5⟩
      · have hcases : p x = m - 1 ∨ p x = m - 2 ∨ p x = m - 3 := by omega
        rcases hcases with h1 | h2 | h3
        · rw [h1, W_eq_sub1 hm1]
          simp [show m - 1 ≠ m + 3 by omega, show m - 1 ≠ m + 5 by omega,
            show m - 1 ≠ m - 2 by omega, show m - 1 ≠ m - 3 by omega]
        · rw [h2, W_eq_sub2 (by omega)]
          simp [show m - 2 ≠ m + 3 by omega, show m - 2 ≠ m + 4 by omega,
            show m - 2 ≠ m - 1 by omega, show m - 2 ≠ m - 3 by omega]
        · rw [h3, W_eq_sub3 (by omega)]
          simp [show m - 3 ≠ m + 3 by omega, show m - 3 ≠ m + 4 by omega,
            show m - 3 ≠ m - 1 by omega, show m - 3 ≠ m + 5 by omega, show m - 3 ≠ m - 2 by omega]
      · rw [h, W_eq_m1]
        simp [show m + 1 ≠ m - 1 by omega, show m + 1 ≠ m - 2 by omega, show m + 1 ≠ m - 3 by omega]
      · have hcases : p x = m + 2 ∨ p x = m + 3 ∨ p x = m + 4 ∨ p x = m + 5 := by omega
        rcases hcases with h2 | h3 | h4 | h5
        · rw [h2, W_eq_m2 (by omega)]
          simp [show m + 2 ≠ m - 1 by omega, show m + 2 ≠ m - 2 by omega, show m + 2 ≠ m - 3 by omega]
        · rw [h3, W_eq_m3 (by omega)]
          simp [show m + 3 ≠ m - 1 by omega, show m + 3 ≠ m - 2 by omega, show m + 3 ≠ m - 3 by omega]
        · rw [h4, W_eq_m4 (by omega)]
          simp [show m + 4 ≠ m - 2 by omega, show m + 4 ≠ m - 3 by omega]
        · rw [h5, W_eq_m5 (by omega)]
          simp [show m + 5 ≠ m - 1 by omega, show m + 5 ≠ m - 3 by omega]
    have hsum_c : (24 * (S2.card : ℤ) + 84 * (S3.card : ℤ) + 210 * (S4.card : ℤ) +
        465 * (S5.card : ℤ)) = 900 := by
      have h1 : (24 * (S2.card : ℤ) + 84 * (S3.card : ℤ) + 210 * (S4.card : ℤ) +
          465 * (S5.card : ℤ)) * (2 : ℤ) ^ (m + 5) = 900 * (2 : ℤ) ^ (m + 5) := by
        rw [← hWsum, Finset.sum_congr rfl hpt, ← Finset.sum_mul,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, S2, S3, S4, S5]
        ring
      exact mul_right_cancel₀ (ne_of_gt hpos) h1
    have hS50 : S5.card = 0 := by omega
    intro x hx h3
    have : x ∈ S5 := Finset.mem_filter.mpr ⟨hx, h3⟩
    have := Finset.card_pos.mpr ⟨x, this⟩
    omega
  have hG_lb : ∀ x ∈ S, (-30 : ℤ) ≤ (2 : ℤ) ^ (m + 6 - p x) - 32 := by
    intro x hx
    have hle : p x ≤ m + 5 := by rcases hp_valid x hx with ⟨_, h⟩ | h | ⟨_, h⟩ <;> omega
    have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (m + 6 - p x) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hno_sub2 : ∀ x ∈ S, p x ≠ m - 2 := by
    intro x hx h2
    have hgx : (2 : ℤ) ^ (m + 6 - p x) - 32 = 224 := by
      rw [h2, show m + 6 - (m - 2) = 8 by
        rcases hp_valid x hx with ⟨h1, _⟩ | h | ⟨h2', _⟩ <;> omega]
      norm_num
    have hrest : ((-30 : ℤ) * ((S.erase x).card : ℤ)) ≤
        ∑ y ∈ S.erase x, ((2 : ℤ) ^ (m + 6 - p y) - 32) := by
      calc (-30 : ℤ) * ((S.erase x).card : ℤ) = ∑ _y ∈ S.erase x, (-30 : ℤ) := by simp [mul_comm]
        _ ≤ ∑ y ∈ S.erase x, ((2 : ℤ) ^ (m + 6 - p y) - 32) :=
            Finset.sum_le_sum fun y hy => hG_lb y (Finset.mem_of_mem_erase hy)
    have hcard_e : (S.erase x).card = m + 1 := by
      rw [Finset.card_erase_of_mem hx, hScard]; omega
    have hsplit : ∑ y ∈ S, ((2 : ℤ) ^ (m + 6 - p y) - 32) =
        ((2 : ℤ) ^ (m + 6 - p x) - 32) + ∑ y ∈ S.erase x, ((2 : ℤ) ^ (m + 6 - p y) - 32) :=
      (Finset.add_sum_erase _ _ hx).symm
    rw [hcard_e] at hrest
    have hm_int : (m : ℤ) ≤ 6 := by exact_mod_cast hm6
    have hcard_int : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [hcard_int] at hrest
    linarith
  let T1 := S.filter (fun x => p x = m - 1)
  have hT1sub : T1 ⊆ S := Finset.filter_subset _ S
  have hT1_le1 : T1.card ≤ 1 := by
    by_contra hge2
    push Not at hge2
    have hG_ge : (T1.card : ℤ) * 96 + ((S \ T1).card : ℤ) * (-30) ≤
        ∑ x ∈ S, ((2 : ℤ) ^ (m + 6 - p x) - 32) := by
      rw [← Finset.sum_sdiff hT1sub]
      have h1 : (T1.card : ℤ) * 96 = ∑ x ∈ T1, ((2 : ℤ) ^ (m + 6 - p x) - 32) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl; intro x hx
        simp only [T1, Finset.mem_filter] at hx
        rw [hx.2, show m + 6 - (m - 1) = 7 by omega]; norm_num
      have h2 : ((S \ T1).card : ℤ) * (-30) ≤ ∑ x ∈ S \ T1, ((2 : ℤ) ^ (m + 6 - p x) - 32) := by
        calc ((S \ T1).card : ℤ) * (-30) = ∑ _x ∈ S \ T1, (-30 : ℤ) := by simp
          _ ≤ ∑ x ∈ S \ T1, ((2 : ℤ) ^ (m + 6 - p x) - 32) :=
              Finset.sum_le_sum fun x hx => hG_lb x (Finset.sdiff_subset hx)
      linarith
    have hcard_sdiff : (S \ T1).card + T1.card = m + 2 := by
      rw [Finset.card_sdiff_of_subset hT1sub, hScard]
      have hle : T1.card ≤ m + 2 := hScard ▸ Finset.card_le_card hT1sub
      omega
    have hcs_z : ((S \ T1).card : ℤ) + (T1.card : ℤ) = (m : ℤ) + 2 := by exact_mod_cast hcard_sdiff
    have hT1_z : (2 : ℤ) ≤ (T1.card : ℤ) := by exact_mod_cast hge2
    have hm_z : (m : ℤ) ≤ 6 := by exact_mod_cast hm6
    linarith
  have hT1_even : 2 ∣ (T1.card : ℤ) := by
    have h2m1 : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := pow_two_eq_two_mul_pred hm1
    have hdvd_rhs : (2 : ℤ) ^ m ∣ 2 * ((2 : ℤ) ^ (m + 6) - (2 : ℤ) ^ (m + 2)) := by
      have h1 : (2 : ℤ) ^ m ∣ (2 : ℤ) ^ (m + 6) := pow_dvd_pow 2 (by omega)
      have h2 : (2 : ℤ) ^ m ∣ (2 : ℤ) ^ (m + 2) := pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_right (dvd_sub h1 h2) 2
    have hdvd_rest : (2 : ℤ) ^ m ∣ ∑ x ∈ S \ T1, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) := by
      apply Finset.dvd_sum; intro x hx
      have hxS : x ∈ S := Finset.sdiff_subset hx
      have hnotT1 : p x ≠ m - 1 := by
        intro h; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxS, h⟩)
      have hge : m + 1 ≤ p x := by
        have hns4 := hno_sub4 x hxS
        have hns3 := hno_sub3 x hxS
        have hns2 := hno_sub2 x hxS
        rcases hp_valid x hxS with ⟨_, _⟩ | h | ⟨_, _⟩ <;> omega
      exact dvd_sub (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 2 (by omega))
    have hT1_sum : ∑ x ∈ T1, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
        -(3 * (T1.card : ℤ)) * (2 : ℤ) ^ (m - 1) := by
      have hpt : ∀ x ∈ T1, (2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1) = -3 * (2 : ℤ) ^ (m - 1) := by
        intro x hx
        simp only [T1, Finset.mem_filter] at hx
        rw [hx.2]
        have : (2 : ℤ) ^ (m + 1) = 4 * (2 : ℤ) ^ (m - 1) := by
          rw [show m + 1 = (m - 1) + 2 by omega, pow_succ, pow_succ]; ring
        linarith
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]; ring
    have hdvd_T1 : (2 : ℤ) ^ m ∣ -(3 * (T1.card : ℤ)) * (2 : ℤ) ^ (m - 1) := by
      rw [← hT1_sum]
      have hsplit : ∑ x ∈ S \ T1, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) +
          ∑ x ∈ T1, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
          2 * ((2 : ℤ) ^ (m + 6) - (2 : ℤ) ^ (m + 2)) := by
        rw [Finset.sum_sdiff (Finset.filter_subset _ S), hF]
      have : ∑ x ∈ T1, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
          2 * ((2 : ℤ) ^ (m + 6) - (2 : ℤ) ^ (m + 2)) -
          ∑ x ∈ S \ T1, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) := by linarith
      rw [this]; exact dvd_sub hdvd_rhs hdvd_rest
    rw [h2m1] at hdvd_T1
    obtain ⟨c, hc⟩ := hdvd_T1
    have hpos' : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := pow_two_int_pos (m - 1)
    have : -(3 * (T1.card : ℤ)) = 2 * c := by nlinarith
    exact ⟨-c - (T1.card : ℤ), by linarith⟩
  have hT1_zero : T1.card = 0 := by omega
  have hcomb_le : ∀ x ∈ S,
      ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) + (2 : ℤ) ^ m * ((2 : ℤ) ^ (m + 6 - p x) - 32) ≤ 0 := by
    intro x hx
    have hnotT1 : p x ≠ m - 1 := by
      intro h; have : x ∈ T1 := Finset.mem_filter.mpr ⟨hx, h⟩
      have := Finset.card_pos.mpr ⟨x, this⟩; omega
    have hge : m + 1 ≤ p x ∧ p x ≤ m + 5 := by
      have hns4 := hno_sub4 x hx
      have hns3 := hno_sub3 x hx
      have hns2 := hno_sub2 x hx
      rcases hp_valid x hx with ⟨_, _⟩ | h | ⟨_, _⟩ <;> omega
    have hcases : p x = m + 1 ∨ p x = m + 2 ∨ p x = m + 3 ∨ p x = m + 4 ∨ p x = m + 5 := by omega
    have h2m : (0 : ℤ) < (2 : ℤ) ^ m := pow_two_int_pos m
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · rw [h1, show m + 6 - (m + 1) = 5 by omega]; norm_num
    · rw [h2, show m + 6 - (m + 2) = 4 by omega,
          show (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m by rw [pow_succ, pow_succ]; ring,
          show (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m by rw [pow_succ]; ring]; linarith
    · rw [h3, show m + 6 - (m + 3) = 3 by omega,
          show (2 : ℤ) ^ (m + 3) = 8 * (2 : ℤ) ^ m by rw [pow_succ, pow_succ, pow_succ]; ring,
          show (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m by rw [pow_succ]; ring]; linarith
    · rw [h4, show m + 6 - (m + 4) = 2 by omega,
          show (2 : ℤ) ^ (m + 4) = 16 * (2 : ℤ) ^ m by rw [pow_succ, pow_succ, pow_succ, pow_succ]; ring,
          show (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m by rw [pow_succ]; ring]; linarith
    · rw [h5, show m + 6 - (m + 5) = 1 by omega,
          show (2 : ℤ) ^ (m + 5) = 32 * (2 : ℤ) ^ m by rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]; ring,
          show (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m by rw [pow_succ]; ring]; linarith
  have hsum_le : ∑ x ∈ S, (((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) +
      (2 : ℤ) ^ m * ((2 : ℤ) ^ (m + 6 - p x) - 32)) ≤ 0 :=
    Finset.sum_nonpos hcomb_le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hF, hG] at hsum_le
  have hm6' : (2 : ℤ) ^ (m + 6) = 64 * (2 : ℤ) ^ m := by
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]; ring
  have hm2' : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_succ, pow_succ]; ring
  linarith [pow_two_int_pos m]

/-! ### Geometric wrapper: r = 2 subcube averaging on (S ∪ B) -/

lemma sum_powerset_eq_sum_m {a m k : ℕ} (hmk : m + k = a)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S' : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k) (hS'sub : S' ⊆ A) :
    (∑ R ∈ (S' ∪ B).powersetCard a, u R = ∑ T ∈ S'.powersetCard m, u (T ∪ B)) ∧
    (∑ R ∈ (S' ∪ B).powersetCard a, v R = ∑ T ∈ S'.powersetCard m, v (T ∪ B)) := by
  have hdisj : Disjoint S' B := Finset.disjoint_left.mpr fun z hz1 hz2 =>
    (Finset.mem_compl.mp (hBsub hz2)) (hS'sub hz1)
  have hbiject : ∀ (w : Finset (Fin (2 * a)) → ℤ),
      (∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → w R = 0) →
      ∑ R ∈ (S' ∪ B).powersetCard a, w R = ∑ T ∈ S'.powersetCard m, w (T ∪ B) := by
    intro w hw
    let P := ((S' ∪ B).powersetCard a).filter (fun R => B ⊆ R)
    have hsub : ∑ R ∈ (S' ∪ B).powersetCard a, w R = ∑ R ∈ P, w R := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro R hR hnot
      have hR' := Finset.mem_powersetCard.mp hR
      have hnotB : ¬ B ⊆ R := fun hB => hnot (Finset.mem_filter.mpr ⟨hR, hB⟩)
      have hRAc_sub : R ∩ Aᶜ ⊆ B := by
        intro z hz
        rw [Finset.mem_inter] at hz
        rcases Finset.mem_union.mp (hR'.1 hz.1) with hzS | hzB
        · exact absurd (hS'sub hzS) (Finset.mem_compl.mp hz.2)
        · exact hzB
      have hRAc_ssub : R ∩ Aᶜ ⊂ B := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hRAc_sub, ?_⟩
        intro heq
        apply hnotB
        rw [← heq]
        exact Finset.inter_subset_left
      have hlt : (R ∩ Aᶜ).card < k := by
        rw [← hBcard]; exact Finset.card_lt_card hRAc_ssub
      exact hw R hR'.2 hlt
    rw [hsub]
    symm
    apply Finset.sum_nbij' (fun T => T ∪ B) (fun R => R ∩ A)
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset_union_left hT.1, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hT.1 hdisj), hT.2, hBcard, hmk]
    · intro R hR
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard] at hR
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        rw [Finset.mem_inter] at hz
        rcases Finset.mem_union.mp (hR.1.1 hz.1) with hzS | hzB
        · exact hzS
        · exact absurd hz.2 (Finset.mem_compl.mp (hBsub hzB))
      · have hRAc : R ∩ Aᶜ = B := by
          ext z; simp only [Finset.mem_inter]
          constructor
          · rintro ⟨hzR, hzAc⟩
            rcases Finset.mem_union.mp (hR.1.1 hzR) with hzS | hzB
            · exact absurd (hS'sub hzS) (Finset.mem_compl.mp hzAc)
            · exact hzB
          · intro hzB; exact ⟨hR.2 hzB, hBsub hzB⟩
        have hsum := card_inter_add_compl a A R
        rw [hRAc, hBcard, hR.1.2] at hsum
        omega
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hzT | hzB, hzA⟩
        · exact hzT
        · exact absurd hzA (Finset.mem_compl.mp (hBsub hzB))
      · intro hzT; exact ⟨Or.inl hzT, hS'sub (hT.1 hzT)⟩
    · intro R hR
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard] at hR
      ext z; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hzR, _⟩ | hzB)
        · exact hzR
        · exact hR.2 hzB
      · intro hzR
        rcases Finset.mem_union.mp (hR.1.1 hzR) with hzS | hzB
        · exact Or.inl ⟨hzR, hS'sub hzS⟩
        · exact Or.inr hzB
    · intro _ _; rfl
  exact ⟨hbiject u (fun R hR hlt => (hprev R hR hlt).1),
         hbiject v (fun R hR hlt => (hprev R hR hlt).2)⟩

lemma subcube_exp_dichotomy {a m k r : ℕ} (hmk : m + k = a) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S' : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hS'sub : S' ⊆ A) (hS'card : S'.card = m + r) :
    ∃ p : ℕ,
      ((1 ≤ p ∧ p ≤ m - 1) ∨ p = m + r ∨ (m + r + 1 ≤ p ∧ p ≤ m + k + r - 1)) ∧
      F a A u (S' ∪ B) = (2 : ℤ) ^ p ∧
      G a A v (S' ∪ B) = (2 : ℤ) ^ (m + k + r - p) ∧
      (p = m + r → ∀ T ∈ S'.powersetCard m, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0) := by
  have hdisj : Disjoint S' B := Finset.disjoint_left.mpr fun z hz1 hz2 =>
    (Finset.mem_compl.mp (hBsub hz2)) (hS'sub hz1)
  have hcardX : (S' ∪ B).card = m + k + r := by
    rw [Finset.card_union_of_disjoint hdisj, hS'card, hBcard]; omega
  have hXA : (S' ∪ B) ∩ A = S' := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
      fun hzS => ⟨Or.inl hzS, hS'sub hzS⟩⟩
  have hXAc : (S' ∪ B) ∩ Aᶜ = B := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hS'sub hzS) (Finset.mem_compl.mp hzAc)) id,
      fun hzB => ⟨Or.inr hzB, hBsub hzB⟩⟩
  obtain ⟨hFp, hGp, hmul, hF1, hG1⟩ := hV (S' ∪ B)
  rw [hcardX] at hmul
  obtain ⟨p, hp_le, hF2, hG2⟩ := int_pow_two_of_mul_eq_pow_two hFp hGp hmul
  have hFne1 : F a A u (S' ∪ B) ≠ 1 := by
    intro h1
    have hsubAc : S' ∪ B ⊆ Aᶜ := hF1.mp h1
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
    exact (Finset.mem_compl.mp (hsubAc (Finset.mem_union_left B hz))) (hS'sub hz)
  have hGne1 : G a A v (S' ∪ B) ≠ 1 := by
    intro h1
    have hsubA : S' ∪ B ⊆ A := hG1.mp h1
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact (Finset.mem_compl.mp (hBsub hz)) (hsubA (Finset.mem_union_right S' hz))
  have hp1 : 1 ≤ p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    rw [hp0, pow_zero] at hF2; exact hFne1 hF2
  have hp_lt : p ≤ m + k + r - 1 := by
    by_contra hge
    have hpeq : p = m + k + r := by omega
    rw [hpeq, Nat.sub_self, pow_zero] at hG2; exact hGne1 hG2
  obtain ⟨hsu, hsv⟩ := sum_powerset_eq_sum_m hmk A u v hprev B S' hBsub hBcard hS'sub
  have hF_expr : F a A u (S' ∪ B) = (2 : ℤ) ^ (m + r) + ∑ T ∈ S'.powersetCard m, u (T ∪ B) := by
    unfold F; rw [hXA, hS'card, hsu]
  have hG_expr : G a A v (S' ∪ B) = (2 : ℤ) ^ k + ∑ T ∈ S'.powersetCard m, v (T ∪ B) := by
    unfold G; rw [hXAc, hBcard, hsv]
  have hterm_nn : ∀ T ∈ S'.powersetCard m,
      0 ≤ (2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B) ∧
      ((2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B) = 0 ↔ u (T ∪ B) = 0 ∧ v (T ∪ B) = 0) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hTBcard : (T ∪ B).card = a := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hT.1 hdisj), hT.2, hBcard, hmk]
    have hTBA : (T ∪ B) ∩ A = T := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
        fun hzT => ⟨Or.inl hzT, hS'sub (hT.1 hzT)⟩⟩
    exact single_uv_nonneg hmk A u v hV (T ∪ B) hTBcard (by rw [hTBA, hT.2])
  have hcomb_eq : ∑ T ∈ S'.powersetCard m, ((2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B)) =
      (2 : ℤ) ^ (k + p) + (2 : ℤ) ^ (2 * m + k + r - p) - ((2 : ℤ) ^ r + 1) * (2 : ℤ) ^ (m + k) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsu' : ∑ T ∈ S'.powersetCard m, u (T ∪ B) = (2 : ℤ) ^ p - (2 : ℤ) ^ (m + r) := by linarith
    have hsv' : ∑ T ∈ S'.powersetCard m, v (T ∪ B) = (2 : ℤ) ^ (m + k + r - p) - (2 : ℤ) ^ k := by linarith
    rw [hsu', hsv', mul_sub, mul_sub, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have e1 : k + (m + r) = r + (m + k) := by omega
    have e2 : m + (m + k + r - p) = 2 * m + k + r - p := by omega
    rw [e1, e2, pow_add]; ring
  have hcomb_nn : 0 ≤ ∑ T ∈ S'.powersetCard m, ((2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B)) :=
    Finset.sum_nonneg fun T hT => (hterm_nn T hT).1
  have hnot_mid : ¬ (m ≤ p ∧ p < m + r) := by
    rintro ⟨hge, hlt⟩
    by_cases heq : p = m
    · have hcomb_zero : ∑ T ∈ S'.powersetCard m, ((2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B)) = 0 := by
        rw [hcomb_eq, heq]
        have e1 : k + m = m + k := by omega
        have e2 : 2 * m + k + r - m = r + (m + k) := by omega
        rw [e1, e2, pow_add]; ring
      have hall0 : ∀ T ∈ S'.powersetCard m, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0 := by
        intro T hT
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun T' hT' => (hterm_nn T' hT').1)).mp hcomb_zero T hT
        exact (hterm_nn T hT).2.mp this
      have hsu0 : ∑ T ∈ S'.powersetCard m, u (T ∪ B) = 0 :=
        Finset.sum_eq_zero fun T hT => (hall0 T hT).1
      rw [hsu0, add_zero] at hF_expr
      have hlt' : (2 : ℤ) ^ m < (2 : ℤ) ^ (m + r) := pow_lt_pow_right₀ (by norm_num) (by omega)
      rw [heq] at hF2; linarith
    · have := middle_pow_lt (m := m) (k := k) (r := r) (p := p) (by omega) hlt
      linarith
  refine ⟨p, by omega, hF2, hG2, ?_⟩
  intro hpmr T hT
  have hcomb_zero : ∑ T' ∈ S'.powersetCard m, ((2 : ℤ) ^ k * u (T' ∪ B) + (2 : ℤ) ^ m * v (T' ∪ B)) = 0 := by
    rw [hcomb_eq, hpmr]
    have e1 : k + (m + r) = r + (m + k) := by omega
    have e2 : 2 * m + k + r - (m + r) = m + k := by omega
    rw [e1, e2, pow_add]; ring
  have hT0 := (Finset.sum_eq_zero_iff_of_nonneg (fun T' hT' => (hterm_nn T' hT').1)).mp hcomb_zero T hT
  exact (hterm_nn T hT).2.mp hT0

lemma double_count_m_in_m1_of_m2 {α : Type*} [DecidableEq α] {m : ℕ}
    (S : Finset α) (hScard : S.card = m + 2) (f : Finset α → ℤ) :
    ∑ x ∈ S, ∑ T ∈ (S.erase x).powersetCard m, f T = 2 * ∑ T ∈ S.powersetCard m, f T := by
  have h1 : ∀ x ∈ S, ∑ T ∈ (S.erase x).powersetCard m, f T =
      ∑ T ∈ S.powersetCard m, if x ∉ T then f T else 0 := by
    intro x _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
    tauto
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_powersetCard] at hT
  have hfilt : S.filter (fun x => x ∉ T) = S \ T := by ext x; simp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hT.1, hScard, hT.2]
  norm_num

/-- Core r = 2 geometric setup: on any (m + 2)-subset S ⊆ A, extracts the exponents p_x and q
    and the exact F and G averaging equations. -/
lemma r2_setup {a m k : ℕ} (hmk : m + k = a) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hSsub : S ⊆ A) (hScard : S.card = m + 2) :
    ∃ (p : Fin (2 * a) → ℕ) (q : ℕ),
      (∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 1 ∨ (m + 2 ≤ p x ∧ p x ≤ m + k)) ∧
      ((1 ≤ q ∧ q ≤ m - 1) ∨ q = m + 2 ∨ (m + 3 ≤ q ∧ q ≤ m + k + 1)) ∧
      (∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) = 2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2))) ∧
      (∑ x ∈ S, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
        2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k)) ∧
      (q = m + 2 → ∀ T ∈ S.powersetCard m, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0) := by
  obtain ⟨q, hq_valid, hFq, hGq, hq_zero⟩ :=
    subcube_exp_dichotomy hmk hm (by omega) (by omega) A u v hV hprev B S hBsub hBcard hSsub hScard
  have hex : ∀ x ∈ S, ∃ px : ℕ,
      ((1 ≤ px ∧ px ≤ m - 1) ∨ px = m + 1 ∨ (m + 2 ≤ px ∧ px ≤ m + k)) ∧
      F a A u ((S.erase x) ∪ B) = (2 : ℤ) ^ px ∧
      G a A v ((S.erase x) ∪ B) = (2 : ℤ) ^ (m + k + 1 - px) := by
    intro x hx
    have hcard_e : (S.erase x).card = m + 1 := by rw [Finset.card_erase_of_mem hx, hScard]; omega
    obtain ⟨px, hpx, hFx, hGx, _⟩ :=
      subcube_exp_dichotomy hmk hm (by omega) (by omega) A u v hV hprev B (S.erase x) hBsub hBcard
        ((Finset.erase_subset x S).trans hSsub) hcard_e
    exact ⟨px, hpx, hFx, hGx⟩
  choose p hp_spec using hex
  refine ⟨fun x => if hx : x ∈ S then p x hx else 0, q, ?_, hq_valid, ?_, ?_, hq_zero⟩
  · intro x hx; simp only [dite_eq_left, hx]; exact (hp_spec x hx).1
  · have hF_S : (2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2) = ∑ T ∈ S.powersetCard m, u (T ∪ B) := by
      have hXA : (S ∪ B) ∩ A = S := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
          fun hzS => ⟨Or.inl hzS, hSsub hzS⟩⟩
      obtain ⟨hsu, _⟩ := sum_powerset_eq_sum_m hmk A u v hprev B S hBsub hBcard hSsub
      have : F a A u (S ∪ B) = (2 : ℤ) ^ (m + 2) + ∑ T ∈ S.powersetCard m, u (T ∪ B) := by
        unfold F; rw [hXA, hScard, hsu]
      linarith
    have hF_x : ∀ x ∈ S, (2 : ℤ) ^ (if hx : x ∈ S then p x hx else 0) - (2 : ℤ) ^ (m + 1) =
        ∑ T ∈ (S.erase x).powersetCard m, u (T ∪ B) := by
      intro x hx
      simp only [dite_eq_left, hx]
      have hS'sub : S.erase x ⊆ A := (Finset.erase_subset x S).trans hSsub
      have hXA : ((S.erase x) ∪ B) ∩ A = S.erase x := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
          fun hzS => ⟨Or.inl hzS, hS'sub hzS⟩⟩
      have hcard_e : (S.erase x).card = m + 1 := by rw [Finset.card_erase_of_mem hx, hScard]; omega
      obtain ⟨hsu, _⟩ := sum_powerset_eq_sum_m hmk A u v hprev B (S.erase x) hBsub hBcard hS'sub
      have : F a A u ((S.erase x) ∪ B) = (2 : ℤ) ^ (m + 1) + ∑ T ∈ (S.erase x).powersetCard m, u (T ∪ B) := by
        unfold F; rw [hXA, hcard_e, hsu]
      have hFx := (hp_spec x hx).2.1
      linarith
    rw [Finset.sum_congr rfl hF_x, hF_S]
    exact double_count_m_in_m1_of_m2 S hScard (fun T => u (T ∪ B))
  · have hG_S : (2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k = ∑ T ∈ S.powersetCard m, v (T ∪ B) := by
      have hXAc : (S ∪ B) ∩ Aᶜ = B := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hSsub hzS) (Finset.mem_compl.mp hzAc)) id,
          fun hzB => ⟨Or.inr hzB, hBsub hzB⟩⟩
      obtain ⟨_, hsv⟩ := sum_powerset_eq_sum_m hmk A u v hprev B S hBsub hBcard hSsub
      have : G a A v (S ∪ B) = (2 : ℤ) ^ k + ∑ T ∈ S.powersetCard m, v (T ∪ B) := by
        unfold G; rw [hXAc, hBcard, hsv]
      linarith
    have hG_x : ∀ x ∈ S, (2 : ℤ) ^ (m + k + 1 - (if hx : x ∈ S then p x hx else 0)) - (2 : ℤ) ^ k =
        ∑ T ∈ (S.erase x).powersetCard m, v (T ∪ B) := by
      intro x hx
      simp only [dite_eq_left, hx]
      have hS'sub : S.erase x ⊆ A := (Finset.erase_subset x S).trans hSsub
      have hXAc : ((S.erase x) ∪ B) ∩ Aᶜ = B := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hS'sub hzS) (Finset.mem_compl.mp hzAc)) id,
          fun hzB => ⟨Or.inr hzB, hBsub hzB⟩⟩
      obtain ⟨_, hsv⟩ := sum_powerset_eq_sum_m hmk A u v hprev B (S.erase x) hBsub hBcard hS'sub
      have : G a A v ((S.erase x) ∪ B) = (2 : ℤ) ^ k + ∑ T ∈ (S.erase x).powersetCard m, v (T ∪ B) := by
        unfold G; rw [hXAc, hBcard, hsv]
      have hGx := (hp_spec x hx).2.2
      linarith
    rw [Finset.sum_congr rfl hG_x, hG_S]
    exact double_count_m_in_m1_of_m2 S hScard (fun T => v (T ∪ B))

/-! ### Uniform layer-vanishing theorems -/

/-- Uniform vanishing for ALL 1 ≤ m ≤ 9 and ALL 2 ≤ k ≤ 4 (in particular uniform k = 3
    for all 4 ≤ a ≤ 12 and uniform k = 4 for all 5 ≤ a ≤ 13). -/
theorem uv_eq_zero_of_m_le_nine_k_le_four {a m k : ℕ} (hmk : m + k = a)
    (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hRk : (R ∩ Aᶜ).card = k) :
    u R = 0 ∧ v R = 0 := by
  let T := R ∩ A
  let B := R ∩ Aᶜ
  have hTcard : T.card = m := by have := card_inter_add_compl a A R; dsimp [T]; omega
  have hTsub : T ⊆ A := Finset.inter_subset_right
  have hBsub : B ⊆ Aᶜ := Finset.inter_subset_right
  have hBcard : B.card = k := hRk
  have hR_eq : T ∪ B = R := by
    ext z; simp only [T, B, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    exact ⟨fun h => h.elim And.left And.left, fun hz => by by_cases h : z ∈ A <;> simp [hz, h]⟩
  have hdiff_card : 2 ≤ (A \ T).card := by rw [Finset.card_sdiff_of_subset hTsub, hA, hTcard]; omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hdiff_card
  let S := T ∪ U
  have hdisjTU : Disjoint T U := Finset.disjoint_left.mpr fun z hzT hzU =>
    (Finset.mem_sdiff.mp (hUsub hzU)).2 hzT
  have hSsub : S ⊆ A := Finset.union_subset hTsub (hUsub.trans Finset.sdiff_subset)
  have hScard : S.card = m + 2 := by rw [Finset.card_union_of_disjoint hdisjTU, hTcard, hUcard]
  obtain ⟨p, q, hp_valid, hq_valid, hF, hG, hq_zero⟩ :=
    r2_setup hmk hm1 hk2 A u v hV hprev B S hBsub hBcard hSsub hScard
  rcases hq_valid with ⟨hq1, hqm⟩ | rfl | ⟨hqge, hqle⟩
  · exact absurd (r2_arith_no_neg hm1 hm9 hk2 hScard hp_valid hq1 hqm hF hG) False.elim
  · rw [← hR_eq]
    exact hq_zero rfl T (Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hTcard⟩)
  · let d := q - (m + 2)
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by dsimp [d]; omega
    have hdk : d ≤ k - 1 := by dsimp [d]; omega
    have hq_eq : q = m + 2 + d := by dsimp [d]; omega
    have hkd : m + k + 2 - q = k - d := by dsimp [d]; omega
    rw [hq_eq] at hF
    rw [hkd] at hG
    exact absurd (r2_arith_no_pos_le_three hm1 hk2 hp_valid hd_cases hdk hF hG) False.elim

/-- Uniform vanishing for ALL 1 ≤ m ≤ 6 and k = 5 (covers a = 6..11 at k = 5). -/
theorem uv_eq_zero_of_m_le_six_k_eq_five {a m : ℕ} (hmk : m + 5 = a)
    (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < 5 → u R = 0 ∧ v R = 0)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hRk : (R ∩ Aᶜ).card = 5) :
    u R = 0 ∧ v R = 0 := by
  let T := R ∩ A
  let B := R ∩ Aᶜ
  have hTcard : T.card = m := by have := card_inter_add_compl a A R; dsimp [T]; omega
  have hTsub : T ⊆ A := Finset.inter_subset_right
  have hBsub : B ⊆ Aᶜ := Finset.inter_subset_right
  have hBcard : B.card = 5 := hRk
  have hR_eq : T ∪ B = R := by
    ext z; simp only [T, B, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    exact ⟨fun h => h.elim And.left And.left, fun hz => by by_cases h : z ∈ A <;> simp [hz, h]⟩
  have hdiff_card : 2 ≤ (A \ T).card := by rw [Finset.card_sdiff_of_subset hTsub, hA, hTcard]; omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hdiff_card
  let S := T ∪ U
  have hdisjTU : Disjoint T U := Finset.disjoint_left.mpr fun z hzT hzU =>
    (Finset.mem_sdiff.mp (hUsub hzU)).2 hzT
  have hSsub : S ⊆ A := Finset.union_subset hTsub (hUsub.trans Finset.sdiff_subset)
  have hScard : S.card = m + 2 := by rw [Finset.card_union_of_disjoint hdisjTU, hTcard, hUcard]
  obtain ⟨p, q, hp_valid, hq_valid, hF, hG, hq_zero⟩ :=
    r2_setup hmk hm1 (by omega) A u v hV hprev B S hBsub hBcard hSsub hScard
  rcases hq_valid with ⟨hq1, hqm⟩ | rfl | ⟨hqge, hqle⟩
  · exact absurd (r2_arith_no_neg hm1 (by omega) (by omega) hScard hp_valid hq1 hqm hF hG) False.elim
  · rw [← hR_eq]
    exact hq_zero rfl T (Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hTcard⟩)
  · by_cases hq6 : q = m + 6
    · rw [hq6] at hF hG
      have hG' : ∑ x ∈ S, ((2 : ℤ) ^ (m + 6 - p x) - 32) = 2 * (2 - 32) := by
        simpa [show m + 5 + 2 - (m + 6) = 1 by omega] using hG
      exact absurd (r2_arith_no_d4_k5 hm1 hm6 hScard hp_valid hF hG') False.elim
    · let d := q - (m + 2)
      have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by dsimp [d]; omega
      have hdk : d ≤ 5 - 1 := by dsimp [d]; omega
      have hq_eq : q = m + 2 + d := by dsimp [d]; omega
      have hkd : m + 5 + 2 - q = 5 - d := by dsimp [d]; omega
      rw [hq_eq] at hF
      rw [hkd] at hG
      exact absurd (r2_arith_no_pos_le_three hm1 (by omega) hp_valid hd_cases hdk hF hG) False.elim

/-! ### Complete rigidity proofs for a = 10 and a = 11 -/

lemma uv_eq_zero_of_k_le_five_a10_a11 {a : ℕ} (ha : a = 10 ∨ a = 11)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v)
    (hk1 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card ≤ 5 → u R = 0 ∧ v R = 0 := by
  have hk0 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = 0 → u R = 0 ∧ v R = 0 := by
    intro R hR h0
    have hsubA : R ⊆ A := by
      intro z hz; by_contra hzA
      have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
      have := Finset.card_pos.mpr ⟨z, this⟩; omega
    have hReq : R = A := Finset.eq_of_subset_of_card_le hsubA (by omega)
    rw [hReq]; exact u_v_A_eq_zero a A u v hA hV
  have hk2 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0 := by
    intro R hR h2
    refine uv_eq_zero_of_m_le_nine_k_le_four (m := a - 2) (k := 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) A u v hA hV ?_ R hR h2
    intro S hS hlt
    have : (S ∩ Aᶜ).card = 0 ∨ (S ∩ Aᶜ).card = 1 := by omega
    rcases this with h | h
    · exact hk0 S hS h
    · exact hk1 S hS h
  have hk3 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = 3 → u R = 0 ∧ v R = 0 := by
    intro R hR h3
    refine uv_eq_zero_of_m_le_nine_k_le_four (m := a - 3) (k := 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) A u v hA hV ?_ R hR h3
    intro S hS hlt
    have : (S ∩ Aᶜ).card = 0 ∨ (S ∩ Aᶜ).card = 1 ∨ (S ∩ Aᶜ).card = 2 := by omega
    rcases this with h | h | h
    · exact hk0 S hS h
    · exact hk1 S hS h
    · exact hk2 S hS h
  have hk4 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = 4 → u R = 0 ∧ v R = 0 := by
    intro R hR h4
    refine uv_eq_zero_of_m_le_nine_k_le_four (m := a - 4) (k := 4) (by omega) (by omega) (by omega)
      (by omega) (by omega) A u v hA hV ?_ R hR h4
    intro S hS hlt
    have : (S ∩ Aᶜ).card = 0 ∨ (S ∩ Aᶜ).card = 1 ∨ (S ∩ Aᶜ).card = 2 ∨ (S ∩ Aᶜ).card = 3 := by omega
    rcases this with h | h | h | h
    · exact hk0 S hS h
    · exact hk1 S hS h
    · exact hk2 S hS h
    · exact hk3 S hS h
  have hk5 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = 5 → u R = 0 ∧ v R = 0 := by
    intro R hR h5
    refine uv_eq_zero_of_m_le_six_k_eq_five (m := a - 5) (by omega) (by omega) (by omega)
      A u v hA hV ?_ R hR h5
    intro S hS hlt
    have : (S ∩ Aᶜ).card = 0 ∨ (S ∩ Aᶜ).card = 1 ∨ (S ∩ Aᶜ).card = 2 ∨
        (S ∩ Aᶜ).card = 3 ∨ (S ∩ Aᶜ).card = 4 := by omega
    rcases this with h | h | h | h | h
    · exact hk0 S hS h
    · exact hk1 S hS h
    · exact hk2 S hS h
    · exact hk3 S hS h
    · exact hk4 S hS h
  intro R hR hle
  have : (R ∩ Aᶜ).card = 0 ∨ (R ∩ Aᶜ).card = 1 ∨ (R ∩ Aᶜ).card = 2 ∨
      (R ∩ Aᶜ).card = 3 ∨ (R ∩ Aᶜ).card = 4 ∨ (R ∩ Aᶜ).card = 5 := by omega
  rcases this with h | h | h | h | h | h
  · exact hk0 R hR h
  · exact hk1 R hR h
  · exact hk2 R hR h
  · exact hk3 R hR h
  · exact hk4 R hR h
  · exact hk5 R hR h

/-- Complete rigidity at a = 10 (taking only uniform k = 1 vanishing from brick 2ji). -/
theorem all_zero_of_a_eq_ten (A : Finset (Fin (2 * 10))) (u v : Finset (Fin (2 * 10)) → ℤ)
    (hA : A.card = 10) (hV : Valid 10 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 10)), R.card = 10 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 10)), R.card = 10 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 10))) (hT : T.card = 10) :
    u T = 0 ∧ v T = 0 := by
  have hsum := card_inter_add_compl 10 A T
  rw [hT] at hsum
  by_cases hle : (T ∩ Aᶜ).card ≤ 5
  · exact uv_eq_zero_of_k_le_five_a10_a11 (Or.inl rfl) A u v hA hV hk1 T hT hle
  · have hAc : Aᶜ.card = 10 := card_Ac 10 A hA
    have hV' : Valid 10 Aᶜ v u := valid_symm 10 A u v hV
    have hk1_s : ∀ R : Finset (Fin (2 * 10)), R.card = 10 → (R ∩ Aᶜᶜ).card = 1 → v R = 0 ∧ u R = 0 := by
      intro R hR h1'; rw [compl_compl] at h1'; exact (hk1' R hR h1').symm
    exact (uv_eq_zero_of_k_le_five_a10_a11 (Or.inl rfl) Aᶜ v u hAc hV' hk1_s T hT
      (by rw [compl_compl]; omega)).symm

theorem no_neg_u_of_a_eq_ten (A : Finset (Fin (2 * 10))) (u v : Finset (Fin (2 * 10)) → ℤ)
    (hA : A.card = 10) (hV : Valid 10 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 10)), R.card = 10 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 10)), R.card = 10 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 10))) (hT : T.card = 10) (_hTnA : ¬ T ⊆ A) (hu : u T < 0) : False := by
  linarith [(all_zero_of_a_eq_ten A u v hA hV hk1 hk1' T hT).1]

/-- Complete rigidity at a = 11 (taking only uniform k = 1 vanishing from brick 2ji). -/
theorem all_zero_of_a_eq_eleven (A : Finset (Fin (2 * 11))) (u v : Finset (Fin (2 * 11)) → ℤ)
    (hA : A.card = 11) (hV : Valid 11 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 11)), R.card = 11 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 11)), R.card = 11 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 11))) (hT : T.card = 11) :
    u T = 0 ∧ v T = 0 := by
  have hsum := card_inter_add_compl 11 A T
  rw [hT] at hsum
  by_cases hle : (T ∩ Aᶜ).card ≤ 5
  · exact uv_eq_zero_of_k_le_five_a10_a11 (Or.inr rfl) A u v hA hV hk1 T hT hle
  · have hAc : Aᶜ.card = 11 := card_Ac 11 A hA
    have hV' : Valid 11 Aᶜ v u := valid_symm 11 A u v hV
    have hk1_s : ∀ R : Finset (Fin (2 * 11)), R.card = 11 → (R ∩ Aᶜᶜ).card = 1 → v R = 0 ∧ u R = 0 := by
      intro R hR h1'; rw [compl_compl] at h1'; exact (hk1' R hR h1').symm
    exact (uv_eq_zero_of_k_le_five_a10_a11 (Or.inr rfl) Aᶜ v u hAc hV' hk1_s T hT
      (by rw [compl_compl]; omega)).symm

theorem no_neg_u_of_a_eq_eleven (A : Finset (Fin (2 * 11))) (u v : Finset (Fin (2 * 11)) → ℤ)
    (hA : A.card = 11) (hV : Valid 11 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 11)), R.card = 11 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 11)), R.card = 11 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 11))) (hT : T.card = 11) (_hTnA : ¬ T ⊆ A) (hu : u T < 0) : False := by
  linarith [(all_zero_of_a_eq_eleven A u v hA hV hk1 hk1' T hT).1]

end BalancedPolyTwoStep

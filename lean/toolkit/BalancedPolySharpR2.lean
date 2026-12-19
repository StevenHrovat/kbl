import Mathlib

/-!
# Sharp uniform two-step (r = 2) subcube averaging rigidity for balanced multilinear factors

Toolkit brick 2jn extending brick 2jl (BalancedPolyTwoStep.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

## Overview

Fix a ≥ 3, m + k = a with 1 ≤ m and 2 ≤ k, B ⊆ Aᶜ with |B| = k, and suppose every a-subset R
with |R ∩ Aᶜ| < k satisfies u R = 0 ∧ v R = 0. For any (m + 2)-subset S ⊆ A, the r = 2 subcube
averaging equations between S ∪ B and {(S.erase x) ∪ B : x ∈ S} are:
  ∑ x ∈ S, (2^(p x) - 2^(m + 1)) = 2 * (2^q - 2^(m + 2))
  ∑ x ∈ S, (2^(m + k + 1 - p x) - 2^k) = 2 * (2^(m + k + 2 - q) - 2^k)

This brick removes the k ≤ 4 / d ≤ 3 ceiling of brick 2jl completely and reaches the exact
sharp arithmetic boundary of r = 2 averaging:
1. `r2_arith_no_pos_of_no_neg` (uniform for ALL m ≥ 1, ALL k ≥ 2, ALL q ≥ m + 3):
   when no (m + 1)-subset has p x ≤ m - 1, the positive branch q ≥ m + 3 is impossible
   (the G-sum forces |S_pos| ≤ 3, and the F-sum fails mod 4 / mod 8 / mod 16).
2. `r2_arith_no_pos_all_k` (uniform for ALL 1 ≤ m ≤ 15, ALL k ≥ 2, ALL q ≥ m + 3):
   when S_neg is nonempty, 2^(m + 1) ∣ ∑_{S_neg} 2^(p x) forces |S_neg| ≥ 4, and the G-sum
   then forces |S_pos| ≥ 14, contradicting |S_neg| + |S_pos| ≤ m + 2 ≤ 17.
3. `r2_arith_no_neg_le_twelve` (uniform for ALL 1 ≤ m ≤ 12, ALL k ≥ 2, ALL 1 ≤ q ≤ m - 1):
   sharp exclusion of the negative branch q ≤ m - 1 up to the exact r = 2 boundary m = 12
   (via mod-4 congruence, integer divisibility 2^k ∣ ∑_{S_pos} 2^(m+k+1-p x), and discrete
   Cauchy-Schwarz on the unique surviving tuple (|S_neg|=8, |S_pos|=4, M=2, P=8, K=0)).
   Break-test witness at m = 13 (t = 6, |S_neg| = 12, |S_pos| = 3, |S| = 15):
   negative exponents m - [1,1,1,3,3,4,4,4,5,5,6,6] and positive exponents m + [2,3,3] solve
   both r = 2 integer equations identically.

Geometric corollaries:
- `uv_eq_zero_of_m_le_twelve`: uniform layer vanishing for ALL 1 ≤ m ≤ 12 and ALL k ≥ 2
  (all a = m + k, with no upper bound on k).
- `all_zero_of_a_le_fifteen` / `no_neg_u_of_a_le_fifteen`: uniform complete rigidity proof of
  row d3cc2a9dd8f7 for ALL 3 ≤ a ≤ 15 (extending a ≤ 11 to a = 12, 13, 14, 15 in one uniform
  proof, taking only the uniform k = 1 and k = 2 vanishing theorems of brick 2ji as hypotheses).

Created with AI assistance.
-/

namespace BalancedPolySharpR2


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


/-! ### Discrete Cauchy-Schwarz helper over ℤ -/

lemma pair_prod_sum_ge {a1 b1 a2 b2 C : ℤ}
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2)
    (h1 : a1 * b1 = C) (h2 : a2 * b2 = C) :
    2 * C ≤ a1 * b2 + a2 * b1 := by
  have hsq : 0 ≤ (a1 * b2 - a2 * b1) ^ 2 := sq_nonneg _
  have hprod : (a1 * b2) * (a2 * b1) = C ^ 2 := by
    calc (a1 * b2) * (a2 * b1) = (a1 * b1) * (a2 * b2) := by ring
      _ = C * C := by rw [h1, h2]
      _ = C ^ 2 := by ring
  have hsum_sq : (2 * C) ^ 2 ≤ (a1 * b2 + a2 * b1) ^ 2 := by
    nlinarith [hsq, hprod]
  have hnn : 0 ≤ a1 * b2 + a2 * b1 := by positivity
  nlinarith

lemma finset_prod_sum_ge_sq_mul {α : Type*} [DecidableEq α] (s : Finset α)
    (a b : α → ℤ) (C : ℤ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x)
    (hab : ∀ x ∈ s, a x * b x = C) :
    (s.card : ℤ) ^ 2 * C ≤ (∑ x ∈ s, a x) * (∑ x ∈ s, b x) := by
  have h2 : 2 * ((∑ x ∈ s, a x) * (∑ x ∈ s, b x)) =
      ∑ x ∈ s, ∑ y ∈ s, (a x * b y + a y * b x) := by
    have h1 : (∑ x ∈ s, a x) * (∑ y ∈ s, b y) = ∑ x ∈ s, ∑ y ∈ s, a x * b y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    have h1' : (∑ x ∈ s, a x) * (∑ y ∈ s, b y) = ∑ x ∈ s, ∑ y ∈ s, a y * b x := by
      rw [h1, Finset.sum_comm]
    calc 2 * ((∑ x ∈ s, a x) * (∑ x ∈ s, b x))
        = (∑ x ∈ s, ∑ y ∈ s, a x * b y) + (∑ x ∈ s, ∑ y ∈ s, a y * b x) := by
            linarith [h1, h1']
      _ = ∑ x ∈ s, ∑ y ∈ s, (a x * b y + a y * b x) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_add_distrib]
  have hge : ∑ x ∈ s, ∑ y ∈ s, (2 * C) ≤ ∑ x ∈ s, ∑ y ∈ s, (a x * b y + a y * b x) := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    exact pair_prod_sum_ge (ha x hx) (hb x hx) (ha y hy) (hb y hy) (hab x hx) (hab y hy)
  have hconst : ∑ x ∈ s, ∑ y ∈ s, (2 * C) = 2 * ((s.card : ℤ) ^ 2 * C) := by
    simp only [Finset.sum_const]
    ring
  linarith

/-! ### Pure integer arithmetic exclusion 1: q ≥ m + 3 for ALL k ≥ 2 and ALL 1 ≤ m ≤ 15 -/

/-- When no (m + 1)-subset has p x ≤ m - 1, the positive branch q ≥ m + 3 is impossible
    for ALL m ≥ 1 and ALL k ≥ 2 (no upper bound on m or k). -/
theorem r2_arith_no_pos_of_no_neg {α : Type*} [DecidableEq α] {m k : ℕ}
    (_hm1 : 1 ≤ m) (hk2 : 2 ≤ k)
    (S : Finset α) (p : α → ℕ) (q : ℕ)
    (hp : ∀ x ∈ S, p x = m + 1 ∨ (m + 2 ≤ p x ∧ p x ≤ m + k))
    (hq1 : m + 3 ≤ q) (hq2 : q ≤ m + k + 1)
    (hsumF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
      2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)))
    (hsumG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
      2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k)) :
    False := by
  let S_pos := S.filter (fun x => m + 2 ≤ p x)
  have hF_pos : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
      2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := by
    rw [← hsumF]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    rcases hp x hx with h1 | h2
    · rw [h1]; ring
    · exact absurd (Finset.mem_filter.mpr ⟨hx, h2.1⟩) hnot
  have hG_pos : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - p x)) =
      2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 2 - q)) := by
    have hG_sub : ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
        2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k) := by
      rw [← hsumG]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      rcases hp x hx with h1 | h2
      · have heq : m + k + 1 - p x = k := by omega
        rw [heq]; ring
      · exact absurd (Finset.mem_filter.mpr ⟨hx, h2.1⟩) hnot
    have hneg : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - p x)) =
        -(∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  -- Step 1: G-sum forces S_pos.card ≤ 3
  have hcard_le3 : S_pos.card ≤ 3 := by
    have hterm : ∀ x ∈ S_pos, (2 : ℤ) ^ (k - 1) ≤ (2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - p x) := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hle : m + k + 1 - p x ≤ k - 1 := by omega
      have hpow : (2 : ℤ) ^ (m + k + 1 - p x) ≤ (2 : ℤ) ^ (k - 1) :=
        pow_le_pow_right₀ (by norm_num) hle
      have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_two_eq_two_mul_pred (by omega)
      linarith
    have hsum_lb : (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) ≤
        ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - p x)) := by
      calc (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) = ∑ _x ∈ S_pos, (2 : ℤ) ^ (k - 1) := by
            simp [Finset.sum_const]
        _ ≤ ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - p x)) := Finset.sum_le_sum hterm
    have hpos_q : (0 : ℤ) < (2 : ℤ) ^ (m + k + 2 - q) := by positivity
    have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_two_eq_two_mul_pred (by omega)
    have hlt : (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) < 4 * (2 : ℤ) ^ (k - 1) := by linarith
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
    have hcard_lt : (S_pos.card : ℤ) < 4 := by nlinarith
    omega
  -- Step 2: Divide F-sum by 2^m: ∑ x ∈ S_pos, (2^(p x - m) - 2) = 2^(Q + 1) - 8
  set Q := q - m with hQ_def
  have hQ3 : 3 ≤ Q := by omega
  have hF_div : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x - m) - 2) = (2 : ℤ) ^ (Q + 1) - 8 := by
    have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
    have hmul : (2 : ℤ) ^ m * (∑ x ∈ S_pos, ((2 : ℤ) ^ (p x - m) - 2)) =
        (2 : ℤ) ^ m * ((2 : ℤ) ^ (Q + 1) - 8) := by
      rw [Finset.mul_sum]
      have hlhs : ∑ x ∈ S_pos, (2 : ℤ) ^ m * ((2 : ℤ) ^ (p x - m) - 2) =
          ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hpx : m + 2 ≤ p x := (Finset.mem_filter.mp hx).2
        have hadd : m + (p x - m) = p x := by omega
        calc (2 : ℤ) ^ m * ((2 : ℤ) ^ (p x - m) - 2)
            = (2 : ℤ) ^ m * (2 : ℤ) ^ (p x - m) - (2 : ℤ) ^ m * 2 := by ring
          _ = (2 : ℤ) ^ (m + (p x - m)) - (2 : ℤ) ^ (m + 1) := by rw [← pow_add, pow_succ]
          _ = (2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1) := by rw [hadd]
      have hrhs : (2 : ℤ) ^ m * ((2 : ℤ) ^ (Q + 1) - 8) =
          2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := by
        have hadd : m + (Q + 1) = q + 1 := by omega
        calc (2 : ℤ) ^ m * ((2 : ℤ) ^ (Q + 1) - 8)
            = (2 : ℤ) ^ m * (2 : ℤ) ^ (Q + 1) - 8 * (2 : ℤ) ^ m := by ring
          _ = (2 : ℤ) ^ (m + (Q + 1)) - 8 * (2 : ℤ) ^ m := by rw [← pow_add]
          _ = (2 : ℤ) ^ (q + 1) - 8 * (2 : ℤ) ^ m := by rw [hadd]
          _ = 2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := by
              rw [pow_succ, pow_add]; ring
      rw [hlhs, hrhs, hF_pos]
    exact mul_left_cancel₀ (ne_of_gt h2m_pos) hmul
  have h8_dvd_Q : (8 : ℤ) ∣ (2 : ℤ) ^ (Q + 1) := by
    have : (2 : ℤ) ^ (Q + 1) = 8 * (2 : ℤ) ^ (Q - 2) := by
      have h : Q + 1 = 3 + (Q - 2) := by omega
      rw [h, pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (Q - 2), this⟩
  -- Case split on S_pos.card ∈ {0, 1, 2, 3}
  have hcases : S_pos.card = 0 ∨ S_pos.card = 1 ∨ S_pos.card = 2 ∨ S_pos.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- card = 0: 0 = 2^(Q+1) - 8 ≥ 8
    rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.sum_empty] at hF_div
    have h16 : (16 : ℤ) ≤ (2 : ℤ) ^ (Q + 1) := by
      have : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ (Q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    linarith
  · -- card = 1: 2^j + 6 = 2^(Q+1)
    obtain ⟨x1, hx1⟩ := Finset.card_eq_one.mp h1
    rw [hx1, Finset.sum_singleton] at hF_div
    have hx1_mem : x1 ∈ S_pos := by rw [hx1]; exact Finset.mem_singleton_self x1
    have hj1 : 2 ≤ p x1 - m := by
      have := (Finset.mem_filter.mp hx1_mem).2; omega
    by_cases hj1_eq : p x1 - m = 2
    · rw [hj1_eq] at hF_div
      have h10 : (2 : ℤ) ^ (Q + 1) = 10 := by norm_num at hF_div; linarith
      obtain ⟨r, hr⟩ := h8_dvd_Q
      omega
    · have hj1_ge3 : 3 ≤ p x1 - m := by omega
      have h8_j1 : (8 : ℤ) ∣ (2 : ℤ) ^ (p x1 - m) := by
        have h : p x1 - m = 3 + (p x1 - m - 3) := by omega
        exact ⟨(2 : ℤ) ^ (p x1 - m - 3), by rw [h, pow_add]; norm_num⟩
      obtain ⟨r1, hr1⟩ := h8_j1
      obtain ⟨r2, hr2⟩ := h8_dvd_Q
      omega
  · -- card = 2: 2^j1 + 2^j2 + 4 = 2^(Q+1)
    obtain ⟨x1, x2, hne, hpair⟩ := Finset.card_eq_two.mp h2
    rw [hpair, Finset.sum_pair hne] at hF_div
    have hx1_mem : x1 ∈ S_pos := by rw [hpair]; simp
    have hx2_mem : x2 ∈ S_pos := by rw [hpair]; simp
    have hj1 : 2 ≤ p x1 - m := by have := (Finset.mem_filter.mp hx1_mem).2; omega
    have hj2 : 2 ≤ p x2 - m := by have := (Finset.mem_filter.mp hx2_mem).2; omega
    by_cases hboth : 3 ≤ p x1 - m ∧ 3 ≤ p x2 - m
    · have h8_1 : (8 : ℤ) ∣ (2 : ℤ) ^ (p x1 - m) :=
        ⟨(2 : ℤ) ^ (p x1 - m - 3), by
          have h : p x1 - m = 3 + (p x1 - m - 3) := by omega
          rw [h, pow_add]; norm_num⟩
      have h8_2 : (8 : ℤ) ∣ (2 : ℤ) ^ (p x2 - m) :=
        ⟨(2 : ℤ) ^ (p x2 - m - 3), by
          have h : p x2 - m = 3 + (p x2 - m - 3) := by omega
          rw [h, pow_add]; norm_num⟩
      obtain ⟨r1, hr1⟩ := h8_1
      obtain ⟨r2, hr2⟩ := h8_2
      obtain ⟨r3, hr3⟩ := h8_dvd_Q
      omega
    · -- At least one of j1, j2 is 2; WLOG examine both symmetrically
      have hone2 : p x1 - m = 2 ∨ p x2 - m = 2 := by omega
      have hcheck : ∀ (y1 y2 : α), y1 ∈ S_pos → y2 ∈ S_pos → y1 ≠ y2 → S_pos = {y1, y2} →
          p y1 - m = 2 → False := by
        intro y1 y2 hy1 hy2 hney hpy hjy1
        have hF2 : (2 : ℤ) ^ (p y2 - m) + 8 = (2 : ℤ) ^ (Q + 1) := by
          rw [hpy, Finset.sum_pair hney] at hF_pos
          have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
          have : (2 : ℤ) ^ (p y1 - m) - 2 + ((2 : ℤ) ^ (p y2 - m) - 2) = (2 : ℤ) ^ (Q + 1) - 8 := by
            have hmul : (2 : ℤ) ^ m * ((2 : ℤ) ^ (p y1 - m) - 2 + ((2 : ℤ) ^ (p y2 - m) - 2)) =
                (2 : ℤ) ^ m * ((2 : ℤ) ^ (Q + 1) - 8) := by
              have hpy1 : m + 2 ≤ p y1 := (Finset.mem_filter.mp hy1).2
              have hpy2 : m + 2 ≤ p y2 := (Finset.mem_filter.mp hy2).2
              have ha1 : m + (p y1 - m) = p y1 := by omega
              have ha2 : m + (p y2 - m) = p y2 := by omega
              have haQ : m + (Q + 1) = q + 1 := by omega
              calc (2 : ℤ) ^ m * ((2 : ℤ) ^ (p y1 - m) - 2 + ((2 : ℤ) ^ (p y2 - m) - 2))
                  = (2 : ℤ) ^ m * (2 : ℤ) ^ (p y1 - m) - (2 : ℤ) ^ m * 2 +
                    ((2 : ℤ) ^ m * (2 : ℤ) ^ (p y2 - m) - (2 : ℤ) ^ m * 2) := by ring
                _ = (2 : ℤ) ^ (p y1) - (2 : ℤ) ^ (m + 1) + ((2 : ℤ) ^ (p y2) - (2 : ℤ) ^ (m + 1)) := by
                    rw [← pow_add, ← pow_add, ha1, ha2, pow_succ]
                _ = 2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := hF_pos
                _ = (2 : ℤ) ^ (q + 1) - 8 * (2 : ℤ) ^ m := by rw [pow_succ, pow_add]; ring
                _ = (2 : ℤ) ^ m * (2 : ℤ) ^ (Q + 1) - 8 * (2 : ℤ) ^ m := by rw [← pow_add, haQ]
                _ = (2 : ℤ) ^ m * ((2 : ℤ) ^ (Q + 1) - 8) := by ring
            exact mul_left_cancel₀ (ne_of_gt h2m_pos) hmul
          rw [hjy1] at this; norm_num at this; linarith
        have hjy2 : 2 ≤ p y2 - m := by have := (Finset.mem_filter.mp hy2).2; omega
        by_cases hQ_eq3 : Q = 3
        · -- Q = 3 => 2^(p y2 - m) = 8 => p y2 - m = 3; contradicts G-sum!
          rw [hQ_eq3] at hF2
          have hjy2_eq3 : p y2 - m = 3 := by
            have h8 : (2 : ℤ) ^ (p y2 - m) = (2 : ℤ) ^ 3 := by norm_num at hF2 ⊢; linarith
            exact (pow_right_injective₀ (by norm_num) (by norm_num)) h8
          have hq_eq : q = m + 3 := by omega
          have hpy1_eq : p y1 = m + 2 := by have := (Finset.mem_filter.mp hy1).2; omega
          have hpy2_eq : p y2 = m + 3 := by have := (Finset.mem_filter.mp hy2).2; omega
          have hk3 : 3 ≤ k := by
            have := hp y2 (Finset.mem_filter.mp hy2).1
            rcases this with h | h <;> omega
          rw [hpy, Finset.sum_pair hney, hpy1_eq, hpy2_eq, hq_eq] at hG_pos
          have he1 : m + k + 1 - (m + 2) = k - 1 := by omega
          have he2 : m + k + 1 - (m + 3) = k - 2 := by omega
          have he3 : m + k + 2 - (m + 3) = k - 1 := by omega
          rw [he1, he2, he3] at hG_pos
          have hk_e1 : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) :=
            pow_two_eq_two_mul_pred (by omega)
          have hk_e2 : (2 : ℤ) ^ k = 4 * (2 : ℤ) ^ (k - 2) := by
            have := pow_two_eq_two_mul_pred (n := k) (by omega)
            linarith
          have h2pos : (0 : ℤ) < (2 : ℤ) ^ (k - 2) := by positivity
          linarith
        · -- Q ≥ 4 => 16 ∣ 2^(Q+1), so 2^(p y2 - m) + 8 ≡ 0 (mod 16) => p y2 - m = 3 => 16 = 2^(Q+1) => Q = 3
          have hQ4 : 4 ≤ Q := by omega
          have h16_Q : (16 : ℤ) ∣ (2 : ℤ) ^ (Q + 1) :=
            ⟨(2 : ℤ) ^ (Q - 3), by
              have h : Q + 1 = 4 + (Q - 3) := by omega
              rw [h, pow_add]; norm_num⟩
          have h32_Q : (32 : ℤ) ≤ (2 : ℤ) ^ (Q + 1) := by
            have : (2 : ℤ) ^ 5 ≤ (2 : ℤ) ^ (Q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at this; exact this
          by_cases hj4 : 4 ≤ p y2 - m
          · have h16_y2 : (16 : ℤ) ∣ (2 : ℤ) ^ (p y2 - m) :=
              ⟨(2 : ℤ) ^ (p y2 - m - 4), by
                have h : p y2 - m = 4 + (p y2 - m - 4) := by omega
                rw [h, pow_add]; norm_num⟩
            obtain ⟨r1, hr1⟩ := h16_y2
            obtain ⟨r2, hr2⟩ := h16_Q
            omega
          · have hj_le3 : p y2 - m = 2 ∨ p y2 - m = 3 := by omega
            rcases hj_le3 with heq | heq <;> (rw [heq] at hF2; norm_num at hF2; linarith)
      rcases hone2 with h | h
      · exact hcheck x1 x2 hx1_mem hx2_mem hne hpair h
      · exact hcheck x2 x1 hx2_mem hx1_mem hne.symm (by rw [hpair, Finset.pair_comm]) h
  · -- card = 3: 2^j1 + 2^j2 + 2^j3 + 2 = 2^(Q+1), fails mod 4!
    obtain ⟨x1, x2, x3, h12, h13, h23, htri⟩ := Finset.card_eq_three.mp h3
    have hsum3 : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x - m) - 2) =
        ((2 : ℤ) ^ (p x1 - m) - 2) + ((2 : ℤ) ^ (p x2 - m) - 2) + ((2 : ℤ) ^ (p x3 - m) - 2) := by
      rw [htri, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
    rw [hsum3] at hF_div
    have h4_dvd : ∀ x ∈ S_pos, (4 : ℤ) ∣ (2 : ℤ) ^ (p x - m) := by
      intro x hx
      have hpx : 2 ≤ p x - m := by have := (Finset.mem_filter.mp hx).2; omega
      exact ⟨(2 : ℤ) ^ (p x - m - 2), by
        have h : p x - m = 2 + (p x - m - 2) := by omega
        rw [h, pow_add]; norm_num⟩
    have hx1_m : x1 ∈ S_pos := by rw [htri]; simp
    have hx2_m : x2 ∈ S_pos := by rw [htri]; simp
    have hx3_m : x3 ∈ S_pos := by rw [htri]; simp
    obtain ⟨r1, hr1⟩ := h4_dvd x1 hx1_m
    obtain ⟨r2, hr2⟩ := h4_dvd x2 hx2_m
    obtain ⟨r3, hr3⟩ := h4_dvd x3 hx3_m
    obtain ⟨r4, hr4⟩ := h8_dvd_Q
    omega

/-- Uniform exclusion of the positive branch q ≥ m + 3 for ALL 1 ≤ m ≤ 15 and ALL k ≥ 2. -/
theorem r2_arith_no_pos_all_k {α : Type*} [DecidableEq α] {m k : ℕ}
    (hm1 : 1 ≤ m) (hm15 : m ≤ 15) (hk2 : 2 ≤ k)
    (S : Finset α) (hScard : S.card = m + 2)
    (p : α → ℕ) (q : ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 1 ∨ (m + 2 ≤ p x ∧ p x ≤ m + k))
    (hq1 : m + 3 ≤ q) (hq2 : q ≤ m + k + 1)
    (hsumF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
      2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)))
    (hsumG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
      2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k)) :
    False := by
  let S_neg := S.filter (fun x => p x ≤ m - 1)
  let S_pos := S.filter (fun x => m + 2 ≤ p x)
  by_cases hneg_empty : S_neg = ∅
  · refine r2_arith_no_pos_of_no_neg hm1 hk2 S p q ?_ hq1 hq2 hsumF hsumG
    intro x hx
    rcases hp x hx with hneg | hmid | hpos
    · have : x ∈ S_neg := Finset.mem_filter.mpr ⟨hx, hneg.2⟩
      rw [hneg_empty] at this
      exact absurd this (Finset.notMem_empty x)
    · exact Or.inl hmid
    · exact Or.inr hpos
  · have hneg_ne : S_neg.Nonempty := Finset.nonempty_iff_ne_empty.mpr hneg_empty
    have hdisj : Disjoint S_neg S_pos := Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hsub_union : S_neg ∪ S_pos ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hF_split : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) +
        ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
        2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := by
      rw [← Finset.sum_union hdisj, ← hsumF]
      apply Finset.sum_subset hsub_union
      intro x hx hnot
      rcases hp x hx with h1 | h2 | h3
      · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1.2⟩)) hnot
      · rw [h2]; ring
      · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h3.1⟩)) hnot
    have hG_split : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) +
        ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
        2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k) := by
      rw [← Finset.sum_union hdisj, ← hsumG]
      apply Finset.sum_subset hsub_union
      intro x hx hnot
      rcases hp x hx with h1 | h2 | h3
      · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1.2⟩)) hnot
      · have heq : m + k + 1 - p x = k := by omega
        rw [heq]; ring
      · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h3.1⟩)) hnot
    -- Step 1: 2^(m+1) divides ∑_{S_neg} 2^(p x) > 0, forcing S_neg.card ≥ 4
    have hdvd_Sneg : (2 : ℤ) ^ (m + 1) ∣ ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) := by
      have hpos_dvd : (2 : ℤ) ^ (m + 1) ∣ ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) := by
        refine Finset.dvd_sum fun x hx => ?_
        have hpx : m + 2 ≤ p x := (Finset.mem_filter.mp hx).2
        refine dvd_sub ?_ (dvd_refl _)
        exact ⟨(2 : ℤ) ^ (p x - (m + 1)), by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
      have hrhs_dvd : (2 : ℤ) ^ (m + 1) ∣ 2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := by
        refine dvd_mul_of_dvd_right (dvd_sub ?_ ?_) 2
        · exact ⟨(2 : ℤ) ^ (q - (m + 1)), by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
        · exact ⟨2, by rw [pow_succ]⟩
      have hneg_rew : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
          (∑ x ∈ S_neg, (2 : ℤ) ^ (p x)) - (S_neg.card : ℤ) * (2 : ℤ) ^ (m + 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have heq : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) =
          2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) -
          ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) +
          (S_neg.card : ℤ) * (2 : ℤ) ^ (m + 1) := by linarith
      rw [heq]
      exact dvd_add (dvd_sub hrhs_dvd hpos_dvd) (dvd_mul_left _ _)
    have hSneg_sum_pos : 0 < ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) :=
      Finset.sum_pos (fun x _ => by positivity) hneg_ne
    have hSneg_lb : (2 : ℤ) ^ (m + 1) ≤ ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) :=
      Int.le_of_dvd hSneg_sum_pos hdvd_Sneg
    have hSneg_ub : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) ≤ (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
      calc ∑ x ∈ S_neg, (2 : ℤ) ^ (p x)
          ≤ ∑ _x ∈ S_neg, (2 : ℤ) ^ (m - 1) := Finset.sum_le_sum fun x hx =>
            pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hx).2
        _ = (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by simp [Finset.sum_const]
    have h2m1_eq : (2 : ℤ) ^ (m + 1) = 4 * (2 : ℤ) ^ (m - 1) := by
      have h : m + 1 = (m - 1) + 2 := by omega
      rw [h, pow_add]; ring
    have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
    have hSneg_ge4 : 4 ≤ S_neg.card := by
      have : (4 : ℤ) * (2 : ℤ) ^ (m - 1) ≤ (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by linarith
      have : (4 : ℤ) ≤ S_neg.card := by nlinarith
      omega
    -- Step 2: G-sum forces S_pos.card ≥ 14
    have hG_pos_eq : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - p x)) =
        2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 2 - q)) +
        ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) := by
      have hneg_p : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - p x)) =
          -(∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hq_lb : (2 : ℤ) ^ k ≤ 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 2 - q)) := by
      have hle : m + k + 2 - q ≤ k - 1 := by omega
      have hpow : (2 : ℤ) ^ (m + k + 2 - q) ≤ (2 : ℤ) ^ (k - 1) :=
        pow_le_pow_right₀ (by norm_num) hle
      have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_two_eq_two_mul_pred (by omega)
      linarith
    have hneg_G_lb : 3 * (S_neg.card : ℤ) * (2 : ℤ) ^ k ≤
        ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) := by
      calc 3 * (S_neg.card : ℤ) * (2 : ℤ) ^ k
          = ∑ _x ∈ S_neg, (3 * (2 : ℤ) ^ k) := by simp [Finset.sum_const]; ring
        _ ≤ ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
            have hge : k + 2 ≤ m + k + 1 - p x := by omega
            have hpow : (2 : ℤ) ^ (k + 2) ≤ (2 : ℤ) ^ (m + k + 1 - p x) :=
              pow_le_pow_right₀ (by norm_num) hge
            have h4 : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by rw [pow_add]; ring
            linarith
    have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    have hG_lb : 13 * (2 : ℤ) ^ k ≤ ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - p x)) := by
      have h4z : (4 : ℤ) ≤ S_neg.card := by exact_mod_cast hSneg_ge4
      nlinarith
    have hSpos_ge14 : 14 ≤ S_pos.card := by
      by_contra hlt
      push Not at hlt
      by_cases hpe : S_pos = ∅
      · rw [hpe, Finset.sum_empty] at hG_lb; linarith
      · have hpne : S_pos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hpe
        have hstrict : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - p x)) <
            ∑ _x ∈ S_pos, (2 : ℤ) ^ k := by
          refine Finset.sum_lt_sum_of_nonempty hpne fun x _ => ?_
          have : (0 : ℤ) < (2 : ℤ) ^ (m + k + 1 - p x) := by positivity
          linarith
        have hsum_c : ∑ _x ∈ S_pos, (2 : ℤ) ^ k = (S_pos.card : ℤ) * (2 : ℤ) ^ k := by
          simp [Finset.sum_const]
        have hle13 : (S_pos.card : ℤ) ≤ 13 := by omega
        nlinarith
    have hcard_sum : S_neg.card + S_pos.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub_union
    omega

/-! ### Pure integer arithmetic exclusion 2: sharp q ≤ m - 1 for ALL 1 ≤ m ≤ 12, ALL k ≥ 2 -/

/-- Sharp uniform exclusion of the negative branch q ≤ m - 1 for ALL 1 ≤ m ≤ 12 and ALL k ≥ 2.
    Sharp at m = 12: at m = 13 (t = 6), |S_neg| = 12, |S_pos| = 3 solves both equations. -/
theorem r2_arith_no_neg_le_twelve {α : Type*} [DecidableEq α] {m k : ℕ}
    (hm1 : 1 ≤ m) (hm12 : m ≤ 12) (hk2 : 2 ≤ k)
    (S : Finset α) (hScard : S.card = m + 2)
    (p : α → ℕ) (q : ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 1 ∨ (m + 2 ≤ p x ∧ p x ≤ m + k))
    (hq1 : 1 ≤ q) (hq2 : q ≤ m - 1)
    (hsumF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
      2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)))
    (hsumG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
      2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k)) :
    False := by
  let S_neg := S.filter (fun x => p x ≤ m - 1)
  let S_pos := S.filter (fun x => m + 2 ≤ p x)
  have hdisj : Disjoint S_neg S_pos := Finset.disjoint_left.mpr fun x h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hsub_union : S_neg ∪ S_pos ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_tot : S_neg.card + S_pos.card ≤ 14 := by
    have : S_neg.card + S_pos.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub_union
    omega
  have hF_split : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) +
      ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
      2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := by
    rw [← Finset.sum_union hdisj, ← hsumF]
    apply Finset.sum_subset hsub_union
    intro x hx hnot
    rcases hp x hx with h1 | h2 | h3
    · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1.2⟩)) hnot
    · rw [h2]; ring
    · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h3.1⟩)) hnot
  have hG_split : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) +
      ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
      2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k) := by
    rw [← Finset.sum_union hdisj, ← hsumG]
    apply Finset.sum_subset hsub_union
    intro x hx hnot
    rcases hp x hx with h1 | h2 | h3
    · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1.2⟩)) hnot
    · have heq : m + k + 1 - p x = k := by omega
      rw [heq]; ring
    · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h3.1⟩)) hnot
  -- Define P = ∑ x ∈ S_pos, (2^(p x - m) - 2)
  let P : ℤ := ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x - m) - 2)
  have hP_mul : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) = P * (2 : ℤ) ^ m := by
    simp only [P, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hpx : m + 2 ≤ p x := (Finset.mem_filter.mp hx).2
    have hadd : (p x - m) + m = p x := by omega
    calc (2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)
        = (2 : ℤ) ^ ((p x - m) + m) - 2 * (2 : ℤ) ^ m := by rw [hadd, pow_succ]; ring
      _ = ((2 : ℤ) ^ (p x - m) - 2) * (2 : ℤ) ^ m := by rw [pow_add]; ring
  have hP_lb : 2 * (S_pos.card : ℤ) ≤ P := by
    calc 2 * (S_pos.card : ℤ) = ∑ _x ∈ S_pos, (2 : ℤ) := by simp [Finset.sum_const]; ring
      _ ≤ ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x - m) - 2) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hpx : 2 ≤ p x - m := by have := (Finset.mem_filter.mp hx).2; omega
          have : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ (p x - m) := pow_le_pow_right₀ (by norm_num) hpx
          norm_num at this; linarith
  have hP_even : (2 : ℤ) ∣ P := by
    refine Finset.dvd_sum fun x hx => ?_
    have hpx : 2 ≤ p x - m := by have := (Finset.mem_filter.mp hx).2; omega
    refine dvd_sub ?_ (dvd_refl 2)
    exact ⟨(2 : ℤ) ^ (p x - m - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩
  -- Rewrite F-sum: ∑_{S_neg} 2^(p x) - 2^(q+1) = (2 * S_neg.card - 8 - P) * 2^m
  have hF_neg : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) =
      (2 : ℤ) ^ (q + 1) + (2 * (S_neg.card : ℤ) - 8 - P) * (2 : ℤ) ^ m := by
    have h1 : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
        (∑ x ∈ S_neg, (2 : ℤ) ^ (p x)) - (S_neg.card : ℤ) * (2 : ℤ) ^ (m + 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
    have h3 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
    have h4 : 2 * (2 : ℤ) ^ q = (2 : ℤ) ^ (q + 1) := by rw [pow_succ]; ring
    rw [h1, hP_mul, h2, h3] at hF_split
    linarith
  have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
  have h2q1_le : (2 : ℤ) ^ (q + 1) ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2q1_pos : (0 : ℤ) < (2 : ℤ) ^ (q + 1) := by positivity
  have hSneg_sum_nn : 0 ≤ ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hdiff_nn : 0 ≤ 2 * (S_neg.card : ℤ) - 8 - P := by
    by_contra hlt
    push Not at hlt
    have hle : 2 * (S_neg.card : ℤ) - 8 - P ≤ -1 := by omega
    have : (2 * (S_neg.card : ℤ) - 8 - P) * (2 : ℤ) ^ m ≤ -(2 : ℤ) ^ m := by nlinarith only [h2m_pos, hle]
    have hzero : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) ≤ 0 := by linarith
    have hsum0 : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) = 0 := le_antisymm hzero hSneg_sum_nn
    -- Forces S_neg = ∅, so 0 = 2^(q+1) + (-8 - P) * 2^m ≤ 2^m - 8 * 2^m < 0
    have hP_nn : 0 ≤ P := by linarith
    have hSneg0 : S_neg = ∅ := by
      by_contra hne
      have : 0 < ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) :=
        Finset.sum_pos (fun _ _ => by positivity) (Finset.nonempty_iff_ne_empty.mpr hne)
      linarith
    rw [hSneg0, Finset.card_empty] at hF_neg
    simp only [Finset.sum_empty, Nat.cast_zero] at hF_neg
    nlinarith only [hF_neg, h2m_pos, h2q1_le, hP_nn]
  -- Extract K : ℕ with 2 * K = 2 * S_neg.card - 8 - P
  obtain ⟨K_int, hK_eq⟩ : (2 : ℤ) ∣ (2 * (S_neg.card : ℤ) - 8 - P) := by
    obtain ⟨p2, hp2⟩ := hP_even
    exact ⟨(S_neg.card : ℤ) - 4 - p2, by linarith⟩
  have hK_nn : 0 ≤ K_int := by omega
  lift K_int to ℕ using hK_nn with K
  have hPK : P + 2 * (K : ℤ) + 8 = 2 * (S_neg.card : ℤ) := by linarith
  -- Upper bound ∑_{S_neg} 2^(p x) ≤ S_neg.card * 2^(m-1) gives 4 * K < S_neg.card
  have h4K_lt : 4 * K < S_neg.card := by
    have hub : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) ≤ (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
      calc ∑ x ∈ S_neg, (2 : ℤ) ^ (p x)
          ≤ ∑ _x ∈ S_neg, (2 : ℤ) ^ (m - 1) := Finset.sum_le_sum fun x hx =>
            pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hx).2
        _ = (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by simp [Finset.sum_const]
    have h2m_eq : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := pow_two_eq_two_mul_pred hm1
    have h2m1_pos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
    have hlt : 4 * (K : ℤ) * (2 : ℤ) ^ (m - 1) < (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
      rw [hK_eq, h2m_eq] at hF_neg
      linarith
    have : 4 * (K : ℤ) < S_neg.card := by nlinarith only [hlt, h2m1_pos]
    omega
  -- Now extract M : ℕ from G-sum: ∑_{S_pos} 2^(m+k+1-p x) = M * 2^k
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hdvd_M : (2 : ℤ) ^ k ∣ ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) := by
    have hneg_dvd : (2 : ℤ) ^ k ∣ ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) := by
      refine Finset.dvd_sum fun x hx => dvd_sub ?_ (dvd_refl _)
      have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
      exact ⟨(2 : ℤ) ^ (m + 1 - p x), by
        have h : m + k + 1 - p x = k + (m + 1 - p x) := by omega
        rw [h, pow_add]⟩
    have hrhs_dvd : (2 : ℤ) ^ k ∣ 2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k) := by
      refine dvd_mul_of_dvd_right (dvd_sub ?_ (dvd_refl _)) 2
      exact ⟨(2 : ℤ) ^ (m + 2 - q), by
        have h : m + k + 2 - q = k + (m + 2 - q) := by omega
        rw [h, pow_add]⟩
    have hpos_rew : ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
        (∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x)) - (S_pos.card : ℤ) * (2 : ℤ) ^ k := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have heq : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) =
        2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k) -
        ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) +
        (S_pos.card : ℤ) * (2 : ℤ) ^ k := by linarith
    rw [heq]
    exact dvd_add (dvd_sub hrhs_dvd hneg_dvd) (dvd_mul_left _ _)
  obtain ⟨M_int, hM_eq⟩ := hdvd_M
  have hM_nn : 0 ≤ M_int := by
    have hsum_nn : 0 ≤ ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [hM_eq] at hsum_nn
    exact nonneg_of_mul_nonneg_right hsum_nn h2k_pos
  lift M_int to ℕ using hM_nn with M
  -- Bounds on M: 2 * M ≤ S_pos.card, and S_pos.card > 0 → 1 ≤ M
  have h2M_le : 2 * M ≤ S_pos.card := by
    have hub : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) ≤ (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) := by
      calc ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x)
          ≤ ∑ _x ∈ S_pos, (2 : ℤ) ^ (k - 1) := Finset.sum_le_sum fun x hx => by
            have hpx : m + 2 ≤ p x := (Finset.mem_filter.mp hx).2
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) := by simp [Finset.sum_const]
    have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_two_eq_two_mul_pred (by omega)
    have h2k1_pos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
    have hle_mul : 2 * (M : ℤ) * (2 : ℤ) ^ (k - 1) ≤ (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) := by
      rw [hM_eq, hk_eq] at hub; linarith only [hub]
    have : 2 * (M : ℤ) ≤ S_pos.card := le_of_mul_le_mul_right hle_mul h2k1_pos
    omega
  have hM_pos_of_ne : 0 < S_pos.card → 1 ≤ M := by
    intro hne
    have hsum_pos : 0 < ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) :=
      Finset.sum_pos (fun _ _ => by positivity) (Finset.card_pos.mp hne)
    rw [hM_eq] at hsum_pos
    have : (0 : ℤ) < M := (mul_pos_iff_of_pos_left h2k_pos).mp hsum_pos
    omega
  -- Divided G-sum: ∑_{S_neg} 2^(m + 1 - p x) + M - (S_neg.card + S_pos.card) = 2^(m + 3 - q) - 2
  have hG_div : ∑ x ∈ S_neg, (2 : ℤ) ^ (m + 1 - p x) + (M : ℤ) -
      ((S_neg.card : ℤ) + (S_pos.card : ℤ)) = (2 : ℤ) ^ (m + 3 - q) - 2 := by
    have hmul : (2 : ℤ) ^ k * (∑ x ∈ S_neg, (2 : ℤ) ^ (m + 1 - p x) + (M : ℤ) -
        ((S_neg.card : ℤ) + (S_pos.card : ℤ))) =
        (2 : ℤ) ^ k * ((2 : ℤ) ^ (m + 3 - q) - 2) := by
      have hl1 : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
          (2 : ℤ) ^ k * (∑ x ∈ S_neg, (2 : ℤ) ^ (m + 1 - p x)) - (S_neg.card : ℤ) * (2 : ℤ) ^ k := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
        have h : m + k + 1 - p x = k + (m + 1 - p x) := by omega
        rw [h, pow_add]
      have hl2 : ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
          (2 : ℤ) ^ k * (M : ℤ) - (S_pos.card : ℤ) * (2 : ℤ) ^ k := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hM_eq]
      have hr : 2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k) =
          (2 : ℤ) ^ k * ((2 : ℤ) ^ (m + 3 - q) - 2) := by
        have h : m + k + 3 - q = k + (m + 3 - q) := by omega
        have h2 : 2 * (2 : ℤ) ^ (m + k + 2 - q) = (2 : ℤ) ^ (m + k + 3 - q) := by
          have : m + k + 3 - q = (m + k + 2 - q) + 1 := by omega
          rw [this, pow_succ]; ring
        calc 2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k)
            = (2 : ℤ) ^ (m + k + 3 - q) - 2 * (2 : ℤ) ^ k := by linarith
          _ = (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 3 - q) - 2 * (2 : ℤ) ^ k := by rw [h, pow_add]
          _ = (2 : ℤ) ^ k * ((2 : ℤ) ^ (m + 3 - q) - 2) := by ring
      rw [hl1, hl2, hr] at hG_split
      linarith
    exact mul_left_cancel₀ (ne_of_gt h2k_pos) hmul
  -- Mod 4 congruence: 4 ∣ (S_neg.card + S_pos.card - M - 2)
  have hmod4 : (4 : ℤ) ∣ ((S_neg.card : ℤ) + (S_pos.card : ℤ) - (M : ℤ) - 2) := by
    have h4_neg : (4 : ℤ) ∣ ∑ x ∈ S_neg, (2 : ℤ) ^ (m + 1 - p x) := by
      refine Finset.dvd_sum fun x hx => ?_
      have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
      exact ⟨(2 : ℤ) ^ (m + 1 - p x - 2), by
        have h : m + 1 - p x = 2 + (m + 1 - p x - 2) := by omega
        rw [h, pow_add]; norm_num⟩
    have h4_q : (4 : ℤ) ∣ (2 : ℤ) ^ (m + 3 - q) :=
      ⟨(2 : ℤ) ^ (m + 3 - q - 2), by
        have h : m + 3 - q = 2 + (m + 3 - q - 2) := by omega
        rw [h, pow_add]; norm_num⟩
    obtain ⟨r1, hr1⟩ := h4_neg
    obtain ⟨r2, hr2⟩ := h4_q
    exact ⟨r1 - r2, by linarith⟩
  -- Bound S_pos.card ≤ 5
  have hSpos_le5 : S_pos.card ≤ 5 := by omega
  -- Helper: when 2 * M = S_pos.card, every x ∈ S_pos has p x = m + 2, so P = 2 * S_pos.card
  have hP_of_tight_M : 2 * M = S_pos.card → P = 2 * (S_pos.card : ℤ) := by
    intro htight
    have hall : ∀ x ∈ S_pos, p x = m + 2 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨x0, hx0, hne0⟩ := hnot
      have hpx0 : m + 3 ≤ p x0 := by have := (Finset.mem_filter.mp hx0).2; omega
      have hlt0 : (2 : ℤ) ^ (m + k + 1 - p x0) < (2 : ℤ) ^ (k - 1) := by
        have : m + k + 1 - p x0 ≤ k - 2 := by omega
        have h1 : (2 : ℤ) ^ (m + k + 1 - p x0) ≤ (2 : ℤ) ^ (k - 2) :=
          pow_le_pow_right₀ (by norm_num) this
        have h2 : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) :=
          pow_two_eq_two_mul_pred (by omega)
        have h3 : (0 : ℤ) < (2 : ℤ) ^ (k - 2) := by positivity
        linarith
      have hsum_lt : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) <
          ∑ _x ∈ S_pos, (2 : ℤ) ^ (k - 1) := by
        refine Finset.sum_lt_sum (fun x hx => ?_) ⟨x0, hx0, hlt0⟩
        have hpx : m + 2 ≤ p x := (Finset.mem_filter.mp hx).2
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hsum_c : ∑ _x ∈ S_pos, (2 : ℤ) ^ (k - 1) = (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) := by
        simp [Finset.sum_const]
      have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_two_eq_two_mul_pred (by omega)
      have : (2 : ℤ) ^ k * (M : ℤ) = (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) := by
        rw [hk_eq]; have hEq : (2 * M : ℤ) = S_pos.card := by exact_mod_cast htight
        rw [← hEq]; ring
      linarith
    simp only [P]
    calc ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x - m) - 2)
        = ∑ _x ∈ S_pos, (2 : ℤ) := Finset.sum_congr rfl fun x hx => by
            rw [hall x hx]; have : m + 2 - m = 2 := by omega
            rw [this]; norm_num
      _ = 2 * (S_pos.card : ℤ) := by simp [Finset.sum_const]; ring
  -- Case split on S_pos.card ∈ {0, 1, 2, 3, 4, 5}
  have hcases : S_pos.card = 0 ∨ S_pos.card = 1 ∨ S_pos.card = 2 ∨
      S_pos.card = 3 ∨ S_pos.card = 4 ∨ S_pos.card = 5 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · -- S_pos.card = 0: M = 0, P = 0, K = S_neg.card - 4, 4*K < S_neg.card => S_neg.card ≤ 5, fails mod 4
    have hM0 : M = 0 := by omega
    have hP0 : P = 0 := by have := hP_of_tight_M (by omega); omega
    obtain ⟨r, hr⟩ := hmod4
    omega
  · -- S_pos.card = 1: 1 ≤ M and 2*M ≤ 1
    have := hM_pos_of_ne (by omega); omega
  · -- S_pos.card = 2: M = 1, tight => P = 4, K = S_neg.card - 6 => S_neg.card ≤ 7, mod 4 => S_neg.card = 5, contradicts P ≤ 2*S_neg.card - 8
    have hM1 : M = 1 := by have := hM_pos_of_ne (by omega); omega
    have hP4 : P = 4 := by have := hP_of_tight_M (by omega); omega
    obtain ⟨r, hr⟩ := hmod4
    omega
  · -- S_pos.card = 3: M = 1, discrete Cauchy-Schwarz on S_pos gives (P + 6) * 2^k ≥ 18 * 2^k => P ≥ 12,
    -- AND 4 ∣ (S_neg.card + 3 - 1 - 2) => 4 ∣ S_neg.card; with S_neg.card ≤ 11 and P ≤ 2*S_neg.card - 8:
    -- if S_neg.card ≤ 8 then P ≤ 8 < 12! Impossible!
    have hM1 : M = 1 := by have := hM_pos_of_ne (by omega); omega
    have hCS_pos : (3 : ℤ) ^ 2 * (2 : ℤ) ^ (k + 1) ≤
        (∑ x ∈ S_pos, (2 : ℤ) ^ (p x - m)) * (∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x)) := by
      have hcard3 : (S_pos.card : ℤ) = 3 := by exact_mod_cast h3
      rw [← hcard3]
      refine finset_prod_sum_ge_sq_mul S_pos _ _ ((2 : ℤ) ^ (k + 1))
        (fun _ _ => by positivity) (fun _ _ => by positivity) (fun x hx => ?_)
      have hpx : m + 2 ≤ p x := (Finset.mem_filter.mp hx).2
      have hpx2 : p x ≤ m + k := by
        rcases hp x (Finset.mem_filter.mp hx).1 with h | h | h <;> omega
      rw [← pow_add]
      congr 1; omega
    have hsum_P : ∑ x ∈ S_pos, (2 : ℤ) ^ (p x - m) = P + 6 := by
      simp only [P, Finset.sum_sub_distrib, Finset.sum_const, h3]
      norm_num
    have h2k1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
    rw [hsum_P, hM_eq, hM1, Nat.cast_one, mul_one, h2k1] at hCS_pos
    have hP_ge12 : 12 ≤ P := by nlinarith only [hCS_pos, h2k_pos]
    obtain ⟨r, hr⟩ := hmod4
    omega
  · -- S_pos.card = 4: M ∈ {1, 2}
    have hM12 : M = 1 ∨ M = 2 := by have := hM_pos_of_ne (by omega); omega
    rcases hM12 with hM1 | hM2
    · -- M = 1: discrete Cauchy-Schwarz gives (P + 8) * 2^k ≥ 32 * 2^k => P ≥ 24, contradicts P ≤ 2*10 - 8 = 12
      have hCS_pos : (4 : ℤ) ^ 2 * (2 : ℤ) ^ (k + 1) ≤
          (∑ x ∈ S_pos, (2 : ℤ) ^ (p x - m)) * (∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x)) := by
        have hcard4 : (S_pos.card : ℤ) = 4 := by exact_mod_cast h4
        rw [← hcard4]
        refine finset_prod_sum_ge_sq_mul S_pos _ _ ((2 : ℤ) ^ (k + 1))
          (fun _ _ => by positivity) (fun _ _ => by positivity) (fun x hx => ?_)
        have hpx : m + 2 ≤ p x := (Finset.mem_filter.mp hx).2
        have hpx2 : p x ≤ m + k := by
          rcases hp x (Finset.mem_filter.mp hx).1 with h | h | h <;> omega
        rw [← pow_add]
        congr 1; omega
      have hsum_P : ∑ x ∈ S_pos, (2 : ℤ) ^ (p x - m) = P + 8 := by
        simp only [P, Finset.sum_sub_distrib, Finset.sum_const, h4]
        norm_num
      have h2k1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
      rw [hsum_P, hM_eq, hM1, Nat.cast_one, mul_one, h2k1] at hCS_pos
      have hP_ge24 : 24 ≤ P := by nlinarith only [hCS_pos, h2k_pos]
      omega
    · -- M = 2: tight => P = 8, K = S_neg.card - 8 => S_neg.card ≤ 10, mod 4 => S_neg.card = 8, K = 0!
      have hP8 : P = 8 := by have := hP_of_tight_M (by omega); omega
      obtain ⟨r, hr⟩ := hmod4
      have hSneg8 : S_neg.card = 8 := by omega
      have hK0 : K = 0 := by omega
      -- Now discrete Cauchy-Schwarz on S_neg:
      -- ∑_{S_neg} 2^(p x) = 2^(q+1) and ∑_{S_neg} 2^(m + 1 - p x) = 2^(m + 3 - q) + 8
      have hsum_a : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) = (2 : ℤ) ^ (q + 1) := by
        rw [hK_eq, hK0] at hF_neg; simp at hF_neg; exact hF_neg
      have hsum_b : ∑ x ∈ S_neg, (2 : ℤ) ^ (m + 1 - p x) = (2 : ℤ) ^ (m + 3 - q) + 8 := by
        rw [hSneg8, h4, hM2] at hG_div; norm_num at hG_div; linarith
      have hCS_neg : (8 : ℤ) ^ 2 * (2 : ℤ) ^ (m + 1) ≤
          (∑ x ∈ S_neg, (2 : ℤ) ^ (p x)) * (∑ x ∈ S_neg, (2 : ℤ) ^ (m + 1 - p x)) := by
        have hcard8 : (S_neg.card : ℤ) = 8 := by exact_mod_cast hSneg8
        rw [← hcard8]
        refine finset_prod_sum_ge_sq_mul S_neg _ _ ((2 : ℤ) ^ (m + 1))
          (fun _ _ => by positivity) (fun _ _ => by positivity) (fun x hx => ?_)
        have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
        rw [← pow_add]
        congr 1; omega
      rw [hsum_a, hsum_b] at hCS_neg
      have hprod_eq : (2 : ℤ) ^ (q + 1) * ((2 : ℤ) ^ (m + 3 - q) + 8) =
          8 * (2 : ℤ) ^ (m + 1) + 8 * (2 : ℤ) ^ (q + 1) := by
        have h1 : (2 : ℤ) ^ (q + 1) * (2 : ℤ) ^ (m + 3 - q) = (2 : ℤ) ^ (m + 4) := by
          rw [← pow_add]; congr 1; omega
        have h2 : (2 : ℤ) ^ (m + 4) = 8 * (2 : ℤ) ^ (m + 1) := by
          have : m + 4 = (m + 1) + 3 := by omega
          rw [this, pow_add]; ring
        linarith [mul_add ((2 : ℤ) ^ (q + 1)) ((2 : ℤ) ^ (m + 3 - q)) 8]
      have h2q1_ub : (2 : ℤ) ^ (q + 1) ≤ (2 : ℤ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2m1_pos : (0 : ℤ) < (2 : ℤ) ^ (m + 1) := by positivity
      linarith
  · -- S_pos.card = 5: P ≤ 10 and P ≥ 10 => P = 10 => all p x = m + 2 => 5 * 2^(k-1) = M * 2^k, impossible!
    have hP10 : P = 10 := by omega
    have hall : ∀ x ∈ S_pos, p x = m + 2 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨x0, hx0, hne0⟩ := hnot
      have hpx0 : 3 ≤ p x0 - m := by have := (Finset.mem_filter.mp hx0).2; omega
      have hgt0 : (2 : ℤ) < (2 : ℤ) ^ (p x0 - m) - 2 := by
        have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ (p x0 - m) := pow_le_pow_right₀ (by norm_num) hpx0
        norm_num at this; linarith
      have hsum_gt : ∑ _x ∈ S_pos, (2 : ℤ) < P := by
        refine Finset.sum_lt_sum (fun x hx => ?_) ⟨x0, hx0, hgt0⟩
        have hpx : 2 ≤ p x - m := by have := (Finset.mem_filter.mp hx).2; omega
        have : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ (p x - m) := pow_le_pow_right₀ (by norm_num) hpx
        norm_num at this; linarith
      have hsum_c : ∑ _x ∈ S_pos, (2 : ℤ) = 10 := by
        simp [Finset.sum_const, h5]
      linarith
    have hsum_G5 : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) = 5 * (2 : ℤ) ^ (k - 1) := by
      calc ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x)
          = ∑ _x ∈ S_pos, (2 : ℤ) ^ (k - 1) := Finset.sum_congr rfl fun x hx => by
              rw [hall x hx]; congr 1; omega
        _ = 5 * (2 : ℤ) ^ (k - 1) := by simp [Finset.sum_const, h5]
    rw [hsum_G5] at hM_eq
    have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_two_eq_two_mul_pred (by omega)
    have h2k1_pos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
    rw [hk_eq] at hM_eq
    have : (5 : ℤ) = 2 * (M : ℤ) := by nlinarith only [hM_eq, h2k1_pos]
    omega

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


/-! ### Uniform layer-vanishing and complete rigidity for ALL 3 ≤ a ≤ 15 -/

/-- Uniform vanishing for ALL 1 ≤ m ≤ 12 and ALL k ≥ 2 (no upper bound on k). -/
theorem uv_eq_zero_of_m_le_twelve {a m k : ℕ} (hmk : m + k = a)
    (hm1 : 1 ≤ m) (hm12 : m ≤ 12) (hk2 : 2 ≤ k)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = k → u R = 0 ∧ v R = 0 := by
  intro R hRcard hRAc
  have hR_sum := card_inter_add_compl a A R
  have hRA_card : (R ∩ A).card = m := by omega
  have hAc_sub : R ∩ Aᶜ ⊆ Aᶜ := Finset.inter_subset_right
  have hA_sub : R ∩ A ⊆ A := Finset.inter_subset_right
  have hdiff_card : (A \ (R ∩ A)).card = k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub, hA, hRA_card]; omega
  obtain ⟨S0, hS0_sub, hS0_card⟩ := Finset.exists_subset_card_eq (s := A \ (R ∩ A)) (n := 2) (by omega)
  let S := (R ∩ A) ∪ S0
  have hdisj : Disjoint (R ∩ A) S0 :=
    Finset.disjoint_of_subset_right hS0_sub Finset.disjoint_sdiff
  have hSsub : S ⊆ A := Finset.union_subset hA_sub (hS0_sub.trans Finset.sdiff_subset)
  have hScard : S.card = m + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hRA_card, hS0_card]
  obtain ⟨p, q, hp, hq_dich, hsumF, hsumG, hall⟩ :=
    r2_setup hmk hm1 hk2 A u v hV hprev (R ∩ Aᶜ) S hAc_sub hRAc hSsub hScard
  rcases hq_dich with hq_neg | hq_eq | hq_pos
  · exact absurd (r2_arith_no_neg_le_twelve hm1 hm12 hk2 S hScard p q hp hq_neg.1 hq_neg.2 hsumF hsumG) id
  · have hmem : R ∩ A ∈ S.powersetCard m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hRA_card⟩
    have hR_eq : (R ∩ A) ∪ (R ∩ Aᶜ) = R := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      exact ⟨fun h => h.elim And.left And.left, fun hz => by by_cases hA : z ∈ A <;> simp [hz, hA]⟩
    have := hall hq_eq (R ∩ A) hmem
    rwa [hR_eq] at this
  · exact absurd (r2_arith_no_pos_all_k hm1 (by omega) hk2 S hScard p q hp hq_pos.1 hq_pos.2 hsumF hsumG) id

/-- Uniform strong induction settling ALL layers 0 ≤ k ≤ a for ALL 3 ≤ a ≤ 15,
    given only the uniform k = 1 and k = 2 vanishing theorems (brick 2ji, BalancedPolyZeroEdge). -/
theorem all_zero_of_a_le_fifteen {a : ℕ} (ha3 : 3 ≤ a) (ha15 : a ≤ 15)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v)
    (hk1 : ∀ (A' : Finset (Fin (2 * a))) (u' v' : Finset (Fin (2 * a)) → ℤ),
      A'.card = a → Valid a A' u' v' →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ A'ᶜ).card = 1 → u' R = 0 ∧ v' R = 0)
    (hk2 : 4 ≤ a → ∀ (A' : Finset (Fin (2 * a))) (u' v' : Finset (Fin (2 * a)) → ℤ),
      A'.card = a → Valid a A' u' v' →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ A'ᶜ).card = 2 → u' R = 0 ∧ v' R = 0) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → u R = 0 ∧ v R = 0 := by
  -- Strong induction on k = (R ∩ Aᶜ).card for 0 ≤ k ≤ a - 1 (for any valid (A', u', v'))
  have hind : ∀ (n : ℕ), n < a →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card ≤ n → u R = 0 ∧ v R = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ R hRcard hle
      have h0 : (R ∩ Aᶜ).card = 0 := Nat.eq_zero_of_le_zero hle
      have hsum := card_inter_add_compl a A R
      have hRA : (R ∩ A).card = a := by omega
      have hRA_eq : R ∩ A = A :=
        Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := R) (s₂ := A)) (by omega)
      have hRA_eq2 : R ∩ A = R :=
        Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := R) (s₂ := A)) (by omega)
      have hR_eq_A : R = A := hRA_eq2.symm.trans hRA_eq
      rw [hR_eq_A]
      exact u_v_A_eq_zero a A u v hA hV
    | succ d ih =>
      intro hdlt R hRcard hle
      by_cases hlt : (R ∩ Aᶜ).card ≤ d
      · exact ih (by omega) R hRcard hlt
      · have heq : (R ∩ Aᶜ).card = d + 1 := by omega
        by_cases hd0 : d = 0
        · rw [hd0] at heq
          exact hk1 A u v hA hV R hRcard heq
        · by_cases hd1 : d = 1 ∧ 4 ≤ a
          · rw [hd1.1] at heq
            exact hk2 hd1.2 A u v hA hV R hRcard heq
          · -- Either d + 1 ≥ 3 (so m = a - (d + 1) ≤ 12), or d = 1 and a = 3 (so m = 1 ≤ 12)!
            have hprev : ∀ R' : Finset (Fin (2 * a)), R'.card = a →
                (R' ∩ Aᶜ).card < d + 1 → u R' = 0 ∧ v R' = 0 :=
              fun R' hR' hlt' => ih (by omega) R' hR' (by omega)
            exact uv_eq_zero_of_m_le_twelve (m := a - (d + 1)) (k := d + 1)
              (by omega) (by omega) (by omega) (by omega) A u v hA hV hprev R hRcard heq
  intro R hRcard
  by_cases hlt : (R ∩ Aᶜ).card < a
  · exact hind (a - 1) (by omega) R hRcard (by omega)
  · -- (R ∩ Aᶜ).card = a => R = Aᶜ, use valid_symm + u_v_A_eq_zero
    have hAc_card : Aᶜ.card = a := card_Ac a A hA
    have hR_le : (R ∩ Aᶜ).card ≤ a := by
      calc (R ∩ Aᶜ).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
        _ = a := hRcard
    have hRAc_eq : (R ∩ Aᶜ).card = a := by omega
    have hR_eq_Ac : R = Aᶜ := by
      have h1 : R ∩ Aᶜ = Aᶜ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have h2 : R ∩ Aᶜ = R := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact h2.symm.trans h1
    rw [hR_eq_Ac]
    have hsym := u_v_A_eq_zero a Aᶜ v u hAc_card (valid_symm a A u v hV)
    exact ⟨hsym.2, hsym.1⟩

/-- Direct d3cc2a9dd8f7 theorem statement for ALL 3 ≤ a ≤ 15. -/
theorem no_neg_u_of_a_le_fifteen {a : ℕ} (ha3 : 3 ≤ a) (ha15 : a ≤ 15)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v)
    (hk1 : ∀ (A' : Finset (Fin (2 * a))) (u' v' : Finset (Fin (2 * a)) → ℤ),
      A'.card = a → Valid a A' u' v' →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ A'ᶜ).card = 1 → u' R = 0 ∧ v' R = 0)
    (hk2 : 4 ≤ a → ∀ (A' : Finset (Fin (2 * a))) (u' v' : Finset (Fin (2 * a)) → ℤ),
      A'.card = a → Valid a A' u' v' →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ A'ᶜ).card = 2 → u' R = 0 ∧ v' R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (_hTnot : ¬ T ⊆ A) (huT : u T < 0) :
    False := by
  have h0 := (all_zero_of_a_le_fifteen ha3 ha15 A u v hA hV hk1 hk2 T hT).1
  omega

#print axioms r2_arith_no_pos_of_no_neg
#print axioms r2_arith_no_pos_all_k
#print axioms r2_arith_no_neg_le_twelve
#print axioms uv_eq_zero_of_m_le_twelve
#print axioms all_zero_of_a_le_fifteen
#print axioms no_neg_u_of_a_le_fifteen

end BalancedPolySharpR2

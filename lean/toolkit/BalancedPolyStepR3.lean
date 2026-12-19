import Mathlib

/-!
# Uniform three-step (r = 3) subcube averaging rigidity for balanced multilinear factors

Toolkit brick 2jo extending brick 2jn (BalancedPolySharpR2.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

## Overview

Brick 2jn reached the exact sharp arithmetic boundary of r = 2 subcube averaging:
uniform layer vanishing for all 1 ≤ m ≤ 12, all k ≥ 2, and complete rigidity for all 3 ≤ a ≤ 15,
with a verified break-test witness at m = 13 solving both r = 2 equations identically.

This brick shatters the m = 12 r = 2 barrier by combining two uniform mechanisms:
1. `r2_arith_no_pos_le_sixteen` (uniform for ALL 1 ≤ m ≤ 16, ALL k ≥ 2, ALL q ≥ m + 3):
   sharpens brick 2jn's `r2_arith_no_pos_all_k` from m ≤ 15 to m ≤ 16 by applying discrete
   Cauchy-Schwarz (`finset_prod_sum_ge_sq_mul`) on S_pos to eliminate the boundary integer
   K = |S_pos| - W + |S_neg| - 2 = 0 (forcing |S_pos|² ≤ |S_pos| + |S_neg| + 3, impossible
   for |S_pos| ≥ 14 and 3|S_neg| + 2 ≤ |S_pos|), leaving K ≥ 1 hence |S_neg| + |S_pos| ≥ 19.
2. `r3_arith_no_pos_of_no_pos_sub` and `r3_arith_no_neg_of_no_pos_sub` (uniform for ALL m ≥ 1,
   ALL k ≥ 3, no upper bound on m or k): on any (m + 3)-subset S ⊆ A whose (m + 2)-subsets
   S.erase x have no positive branch (p x ≤ m + 2, i.e., S_pos = ∅):
   - q ≥ m + 4 is immediately impossible (G-sum LHS ≥ 0 > RHS), and
   - 1 ≤ q ≤ m - 1 is impossible via F-sum bounds forcing |S_neg| = 6 followed by G-sum parity
     (2 * 2^k ∣ 3 * 2^k, i.e., 2 ∣ 3).
3. `uv_eq_zero_of_m_le_sixteen` (uniform for ALL 1 ≤ m ≤ 16, ALL k ≥ 3):
   every (m + 2)-subset has no positive branch by (1), so r = 3 averaging (2) forces q = m + 3
   and complete layer vanishing across ALL 1 ≤ m ≤ 16 and ALL k ≥ 3 (no upper bound on k).
4. `all_zero_of_a_le_nineteen` and `no_neg_u_of_a_le_nineteen`:
   complete rigidity of row d3cc2a9dd8f7 for ALL 3 ≤ a ≤ 19 (settling a = 16, 17, 18, 19 in
   one uniform proof, taking only the uniform k = 1 and k = 2 vanishing theorems of brick 2ji
   as hypotheses).

## Break-test witness for r = 2 positive branch

At m = 19 (|S| = 21, d = 6), |S_neg| = 4 (all a_x = 1) and |S_pos| = 17 with positive offsets
b_x = [1, 1, 1, 1, 2, 2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5] (∑ 2^b_x = 272, ∑ 2^(-b_x) = 97/32)
solve both r = 2 positive equations identically. Thus extending beyond m = 18 requires either
r ≥ 3 with S_pos ≠ ∅ or a global argument.

Created with AI assistance.
-/

namespace BalancedPolyStepR3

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



/-! ### Pure integer arithmetic exclusion 1: r = 2 positive branch for ALL 1 ≤ m ≤ 16, ALL k ≥ 2 -/

/-- Sharpens `r2_arith_no_pos_all_k` from m ≤ 15 to m ≤ 16 (ALL k ≥ 2, ALL q ≥ m + 3) via
    discrete Cauchy-Schwarz on S_pos eliminating K = 0. -/
theorem r2_arith_no_pos_le_sixteen {α : Type*} [DecidableEq α] {m k : ℕ}
    (hm1 : 1 ≤ m) (hm16 : m ≤ 16) (hk2 : 2 ≤ k)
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
    rcases hp x hx with h1 | h2 | h3
    · exfalso
      have : x ∈ S_neg := Finset.mem_filter.mpr ⟨hx, h1.2⟩
      rw [hneg_empty] at this
      exact Finset.notMem_empty x this
    · exact Or.inl h2
    · exact Or.inr h3
  · have hneg_ne : S_neg.Nonempty := Finset.nonempty_iff_ne_empty.mpr hneg_empty
    have hdisj : Disjoint S_neg S_pos := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hsub_union : S_neg ∪ S_pos ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_le : S_neg.card + S_pos.card ≤ m + 2 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (S_neg ∪ S_pos).card ≤ S.card := Finset.card_le_card hsub_union
        _ = m + 2 := hScard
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
    -- Step 1: 2^(m+1) divides ∑_{S_neg} 2^(p x) > 0, giving M ≥ 1 and 4*M ≤ |S_neg|
    have hdvd_Sneg : (2 : ℤ) ^ (m + 1) ∣ ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) := by
      have hpos_dvd : (2 : ℤ) ^ (m + 1) ∣ ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) := by
        refine Finset.dvd_sum fun x hx => ?_
        have hpx : m + 2 ≤ p x := (Finset.mem_filter.mp hx).2
        refine dvd_sub ?_ (dvd_refl _)
        exact ⟨(2 : ℤ) ^ (p x - (m + 1)), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
      have hrhs_dvd : (2 : ℤ) ^ (m + 1) ∣ 2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := by
        refine dvd_mul_of_dvd_right (dvd_sub ?_ ?_) 2
        · exact ⟨(2 : ℤ) ^ (q - (m + 1)), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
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
    obtain ⟨M, hM_eq⟩ := hdvd_Sneg
    have h2m1_pos : (0 : ℤ) < (2 : ℤ) ^ (m + 1) := by positivity
    have hSneg_sum_pos : 0 < ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) :=
      Finset.sum_pos (fun x _ => by positivity) hneg_ne
    have hM_ge1 : 1 ≤ M := by nlinarith
    have hSneg_ub : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) ≤ (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
      calc ∑ x ∈ S_neg, (2 : ℤ) ^ (p x)
          ≤ ∑ _x ∈ S_neg, (2 : ℤ) ^ (m - 1) := Finset.sum_le_sum fun x hx =>
            pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hx).2
        _ = (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by simp [Finset.sum_const]
    have h2m1_eq : (2 : ℤ) ^ (m + 1) = 4 * (2 : ℤ) ^ (m - 1) := by
      have h : m + 1 = (m - 1) + 2 := by omega
      rw [h, pow_add]; ring
    have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
    have h4M_le : 4 * M ≤ (S_neg.card : ℤ) := by nlinarith
    have hSneg_ge4 : 4 ≤ S_neg.card := by omega
    -- Step 2: Factor 2^k out of ∑_{S_neg} 2^(m + k + 1 - p x) = W * 2^k with W ≥ 4 * |S_neg|
    let W : ℤ := ∑ x ∈ S_neg, (2 : ℤ) ^ (m + 1 - p x)
    have hW_mul : ∑ x ∈ S_neg, (2 : ℤ) ^ (m + k + 1 - p x) = W * (2 : ℤ) ^ k := by
      simp only [W, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
      rw [← pow_add]
      congr 1; omega
    have hW_ge : 4 * (S_neg.card : ℤ) ≤ W := by
      calc 4 * (S_neg.card : ℤ)
          = ∑ _x ∈ S_neg, (4 : ℤ) := by simp [Finset.sum_const]; ring
        _ ≤ ∑ x ∈ S_neg, (2 : ℤ) ^ (m + 1 - p x) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
            have hge : 2 ≤ m + 1 - p x := by omega
            have hpow : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ (m + 1 - p x) :=
              pow_le_pow_right₀ (by norm_num) hge
            norm_num at hpow; exact hpow
    -- Rewrite G-sum for ∑_{S_pos} 2^(m + k + 1 - p x)
    have hG_neg_rew : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
        (W - (S_neg.card : ℤ)) * (2 : ℤ) ^ k := by
      rw [Finset.sum_sub_distrib, hW_mul, Finset.sum_const, nsmul_eq_mul]; ring
    have hG_pos_rew : ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 1 - p x) - (2 : ℤ) ^ k) =
        (∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x)) - (S_pos.card : ℤ) * (2 : ℤ) ^ k := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    let K : ℤ := (S_pos.card : ℤ) - W + (S_neg.card : ℤ) - 2
    have hSpos_G_eq : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) =
        K * (2 : ℤ) ^ k + 2 * (2 : ℤ) ^ (m + k + 2 - q) := by
      have : K * (2 : ℤ) ^ k = ((S_pos.card : ℤ) - W + (S_neg.card : ℤ) - 2) * (2 : ℤ) ^ k := rfl
      linarith
    have hq_ub : 2 * (2 : ℤ) ^ (m + k + 2 - q) ≤ (2 : ℤ) ^ k := by
      have hle : m + k + 2 - q ≤ k - 1 := by omega
      have hpow : (2 : ℤ) ^ (m + k + 2 - q) ≤ (2 : ℤ) ^ (k - 1) :=
        pow_le_pow_right₀ (by norm_num) hle
      have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_two_eq_two_mul_pred (by omega)
      linarith
    have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    have hSpos_G_nn : 0 ≤ ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hK_nn : 0 ≤ K := by
      by_contra hlt
      have hKle : K ≤ -1 := by omega
      have h1 : K * (2 : ℤ) ^ k ≤ -(2 : ℤ) ^ k := by
        have := mul_le_mul_of_nonneg_right hKle (le_of_lt h2k_pos)
        linarith
      have hSpos_eq0 : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) = 0 := by
        linarith [hSpos_G_eq, h1, hq_ub, hSpos_G_nn]
      have hSpos_empty : S_pos = ∅ := by
        by_contra hne
        have hgt : 0 < ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) :=
          Finset.sum_pos (fun _ _ => by positivity) (Finset.nonempty_iff_ne_empty.mpr hne)
        linarith
      have hc0 : S_pos.card = 0 := by rw [hSpos_empty]; simp
      have hK_neg : K ≤ -14 := by simp only [K, hc0]; omega
      have hK2 : K * (2 : ℤ) ^ k ≤ -14 * (2 : ℤ) ^ k := by
        have := mul_le_mul_of_nonneg_right hK_neg (le_of_lt h2k_pos)
        linarith
      linarith [hSpos_G_eq, hK2, hq_ub, hSpos_eq0, h2k_pos]
    -- Case split on K ≥ 1 vs K = 0
    by_cases hK1 : 1 ≤ K
    · -- K ≥ 1 forces |S_pos| = W - |S_neg| + 2 + K ≥ 3 * |S_neg| + 3, so |S_neg| + |S_pos| ≥ 19 > m + 2
      have hSpos_lb : 3 * (S_neg.card : ℤ) + 3 ≤ (S_pos.card : ℤ) := by
        simp only [K] at hK1; omega
      omega
    · -- K = 0: Cauchy-Schwarz on S_pos kills this for ALL m ≥ 1, ALL k ≥ 2!
      have hK0 : K = 0 := by omega
      have hSpos_card_ge : 3 * (S_neg.card : ℤ) + 2 ≤ (S_pos.card : ℤ) := by
        simp only [K] at hK0; omega
      have hSpos_ge14 : 14 ≤ S_pos.card := by omega
      have hSpos_G_exact : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 1 - p x) =
          2 * (2 : ℤ) ^ (m + k + 2 - q) := by rw [hSpos_G_eq, hK0]; ring
      -- Express ∑_{S_pos} 2^(p x) from F-sum
      have hF_neg_rew : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
          (M - (S_neg.card : ℤ)) * (2 : ℤ) ^ (m + 1) := by
        rw [Finset.sum_sub_distrib, hM_eq, Finset.sum_const, nsmul_eq_mul]; ring
      have hF_pos_rew : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 1)) =
          (∑ x ∈ S_pos, (2 : ℤ) ^ (p x)) - (S_pos.card : ℤ) * (2 : ℤ) ^ (m + 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h2m2 : (2 : ℤ) ^ (m + 2) = 2 * (2 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring
      have hSpos_F_exact : ∑ x ∈ S_pos, (2 : ℤ) ^ (p x) =
          ((S_pos.card : ℤ) + (S_neg.card : ℤ) - M - 4) * (2 : ℤ) ^ (m + 1) + 2 * (2 : ℤ) ^ q := by
        linarith
      -- Apply discrete Cauchy-Schwarz on S_pos
      have hcs := finset_prod_sum_ge_sq_mul S_pos
        (fun x => (2 : ℤ) ^ (p x))
        (fun x => (2 : ℤ) ^ (m + k + 1 - p x))
        ((2 : ℤ) ^ (m + k + 1))
        (fun _ _ => by positivity)
        (fun _ _ => by positivity)
        (fun x hx => by
          have hpx := (Finset.mem_filter.mp hx).2
          have hpx_le : p x ≤ m + k := by
            rcases hp x (Finset.mem_filter.mp hx).1 with h1 | h2 | h3 <;> omega
          rw [← pow_add]; congr 1; omega)
      rw [hSpos_F_exact, hSpos_G_exact] at hcs
      have hcoeff_nn : 0 ≤ (S_pos.card : ℤ) + (S_neg.card : ℤ) - M - 4 := by omega
      have hterm1 : ((S_pos.card : ℤ) + (S_neg.card : ℤ) - M - 4) * (2 : ℤ) ^ (m + 1) *
          (2 * (2 : ℤ) ^ (m + k + 2 - q)) ≤
          ((S_pos.card : ℤ) + (S_neg.card : ℤ) - M - 4) * (2 : ℤ) ^ (m + k + 1) := by
        have h1 : (2 : ℤ) ^ (m + 1) * (2 * (2 : ℤ) ^ (m + k + 2 - q)) ≤
            (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ k :=
          mul_le_mul_of_nonneg_left hq_ub (le_of_lt h2m1_pos)
        have h2 : (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ k = (2 : ℤ) ^ (m + k + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h2] at h1
        calc ((S_pos.card : ℤ) + (S_neg.card : ℤ) - M - 4) * (2 : ℤ) ^ (m + 1) *
              (2 * (2 : ℤ) ^ (m + k + 2 - q))
            = ((S_pos.card : ℤ) + (S_neg.card : ℤ) - M - 4) *
              ((2 : ℤ) ^ (m + 1) * (2 * (2 : ℤ) ^ (m + k + 2 - q))) := by ring
          _ ≤ ((S_pos.card : ℤ) + (S_neg.card : ℤ) - M - 4) * (2 : ℤ) ^ (m + k + 1) :=
              mul_le_mul_of_nonneg_left h1 hcoeff_nn
      have hterm2 : (2 * (2 : ℤ) ^ q) * (2 * (2 : ℤ) ^ (m + k + 2 - q)) =
          8 * (2 : ℤ) ^ (m + k + 1) := by
        have hpow : (2 : ℤ) ^ q * (2 : ℤ) ^ (m + k + 2 - q) = (2 : ℤ) ^ (m + k + 2) := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : (2 : ℤ) ^ (m + k + 2) = 2 * (2 : ℤ) ^ (m + k + 1) := by
          rw [pow_succ]; ring
        calc (2 * (2 : ℤ) ^ q) * (2 * (2 : ℤ) ^ (m + k + 2 - q))
            = 4 * ((2 : ℤ) ^ q * (2 : ℤ) ^ (m + k + 2 - q)) := by ring
          _ = 4 * (2 : ℤ) ^ (m + k + 2) := by rw [hpow]
          _ = 8 * (2 : ℤ) ^ (m + k + 1) := by rw [hpow2]; ring
      have h2mk1_pos : (0 : ℤ) < (2 : ℤ) ^ (m + k + 1) := by positivity
      have hcs_bound : (S_pos.card : ℤ) ^ 2 * (2 : ℤ) ^ (m + k + 1) ≤
          ((S_pos.card : ℤ) + (S_neg.card : ℤ) - M + 4) * (2 : ℤ) ^ (m + k + 1) := by
        have hexp : (((S_pos.card : ℤ) + (S_neg.card : ℤ) - M - 4) * (2 : ℤ) ^ (m + 1) +
            2 * (2 : ℤ) ^ q) * (2 * (2 : ℤ) ^ (m + k + 2 - q)) =
            ((S_pos.card : ℤ) + (S_neg.card : ℤ) - M - 4) * (2 : ℤ) ^ (m + 1) *
              (2 * (2 : ℤ) ^ (m + k + 2 - q)) +
            (2 * (2 : ℤ) ^ q) * (2 * (2 : ℤ) ^ (m + k + 2 - q)) := by ring
        linarith
      have hsq_le : (S_pos.card : ℤ) ^ 2 ≤ (S_pos.card : ℤ) + (S_neg.card : ℤ) - M + 4 :=
        le_of_mul_le_mul_right hcs_bound h2mk1_pos
      have hge14 : (14 : ℤ) ≤ (S_pos.card : ℤ) := by exact_mod_cast hSpos_ge14
      have hsq_ge : 14 * (S_pos.card : ℤ) ≤ (S_pos.card : ℤ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hge14 (by omega : (0 : ℤ) ≤ (S_pos.card : ℤ))
        linarith
      omega

/-! ### Pure integer arithmetic exclusions 2 & 3: r = 3 with no positive (m + 2)-subsets -/

/-- Uniform r = 3 positive exclusion for ALL m ≥ 1, ALL k ≥ 3, ALL q ≥ m + 4 when every
    (m + 2)-subset S.erase x has p x ≤ m + 2 (S_pos = ∅). -/
theorem r3_arith_no_pos_of_no_pos_sub {α : Type*} [DecidableEq α] {m k : ℕ}
    (_hm1 : 1 ≤ m) (_hk3 : 3 ≤ k)
    (S : Finset α) (p : α → ℕ) (q : ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 2)
    (hq1 : m + 4 ≤ q) (hq2 : q ≤ m + k + 2)
    (hsumG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 2 - p x) - (2 : ℤ) ^ k) =
      3 * ((2 : ℤ) ^ (m + k + 3 - q) - (2 : ℤ) ^ k)) :
    False := by
  have hlhs_nn : 0 ≤ ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 2 - p x) - (2 : ℤ) ^ k) := by
    refine Finset.sum_nonneg fun x hx => ?_
    rcases hp x hx with h1 | h2
    · have hge : k ≤ m + k + 2 - p x := by omega
      have hpow : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (m + k + 2 - p x) := pow_le_pow_right₀ (by norm_num) hge
      linarith
    · have heq : m + k + 2 - p x = k := by omega
      rw [heq]; linarith
  have hlt : m + k + 3 - q < k := by omega
  have hpow_lt : (2 : ℤ) ^ (m + k + 3 - q) < (2 : ℤ) ^ k :=
    pow_lt_pow_right₀ (by norm_num) hlt
  linarith

/-- Uniform r = 3 negative exclusion for ALL m ≥ 1, ALL k ≥ 3, ALL 1 ≤ q ≤ m - 1 when every
    (m + 2)-subset S.erase x has p x ≤ m + 2 (S_pos = ∅).
    F-sum bounds force |S_neg| = 6; G-sum then gives 2 * 2^k ∣ 3 * 2^k (contradiction). -/
theorem r3_arith_no_neg_of_no_pos_sub {α : Type*} [DecidableEq α] {m k : ℕ}
    (hm1 : 1 ≤ m) (_hk3 : 3 ≤ k)
    (S : Finset α) (p : α → ℕ) (q : ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 2)
    (_hq1 : 1 ≤ q) (hq2 : q ≤ m - 1)
    (hsumF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 2)) =
      3 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 3)))
    (hsumG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 2 - p x) - (2 : ℤ) ^ k) =
      3 * ((2 : ℤ) ^ (m + k + 3 - q) - (2 : ℤ) ^ k)) :
    False := by
  let S_neg := S.filter (fun x => p x ≤ m - 1)
  have hF_neg : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 2)) =
      3 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 3)) := by
    rw [← hsumF]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    rcases hp x hx with h1 | h2
    · exact absurd (Finset.mem_filter.mpr ⟨hx, h1.2⟩) hnot
    · rw [h2]; ring
  have hG_neg : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + 2 - p x) - (2 : ℤ) ^ k) =
      3 * ((2 : ℤ) ^ (m + k + 3 - q) - (2 : ℤ) ^ k) := by
    rw [← hsumG]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    rcases hp x hx with h1 | h2
    · exact absurd (Finset.mem_filter.mpr ⟨hx, h1.2⟩) hnot
    · have heq : m + k + 2 - p x = k := by omega
      rw [heq]; ring
  have h2m3 : (2 : ℤ) ^ (m + 3) = 2 * (2 : ℤ) ^ (m + 2) := by rw [pow_succ]; ring
  have h2m2 : (2 : ℤ) ^ (m + 2) = 8 * (2 : ℤ) ^ (m - 1) := by
    have h : m + 2 = (m - 1) + 3 := by omega
    rw [h, pow_add]; ring
  have hF_rew : (∑ x ∈ S_neg, (2 : ℤ) ^ (p x)) + 6 * (2 : ℤ) ^ (m + 2) =
      (S_neg.card : ℤ) * (2 : ℤ) ^ (m + 2) + 3 * (2 : ℤ) ^ q := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hF_neg
    linarith
  have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
  have hSneg_ub : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) ≤ (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
    calc ∑ x ∈ S_neg, (2 : ℤ) ^ (p x)
        ≤ ∑ _x ∈ S_neg, (2 : ℤ) ^ (m - 1) := Finset.sum_le_sum fun x hx =>
          pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hx).2
      _ = (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by simp [Finset.sum_const]
  have hSneg_nn : 0 ≤ ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) := Finset.sum_nonneg fun _ _ => by positivity
  have h3q_pos : (0 : ℤ) < 3 * (2 : ℤ) ^ q := by positivity
  have h3q_ub : 3 * (2 : ℤ) ^ q ≤ 3 * (2 : ℤ) ^ (m - 1) := by
    have hpow : (2 : ℤ) ^ q ≤ (2 : ℤ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) hq2
    linarith
  rw [h2m2] at hF_rew
  -- Upper bound: 7 * |S_neg| < 48 => |S_neg| ≤ 6
  have hcard_le6 : S_neg.card ≤ 6 := by
    have : ((S_neg.card : ℤ) - 6) * (8 * (2 : ℤ) ^ (m - 1)) < (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
      linarith [hF_rew, hSneg_ub, h3q_pos]
    have : 7 * (S_neg.card : ℤ) < 48 := by nlinarith [this, h2m_pos]
    omega
  -- Lower bound: 6 * 8 * 2^(m-1) ≤ |S_neg| * 8 * 2^(m-1) + 3 * 2^(m-1) => 6 ≤ |S_neg|
  have hcard_ge6 : 6 ≤ S_neg.card := by
    have : 6 * (8 * (2 : ℤ) ^ (m - 1)) ≤ (S_neg.card : ℤ) * (8 * (2 : ℤ) ^ (m - 1)) + 3 * (2 : ℤ) ^ (m - 1) := by
      linarith [hF_rew, hSneg_nn, h3q_ub]
    have : 45 ≤ 8 * (S_neg.card : ℤ) := by nlinarith [this, h2m_pos]
    omega
  have hcard6 : S_neg.card = 6 := by omega
  -- G-sum with |S_neg| = 6 gives ∑_{S_neg} 2^(m+k+2-px) - 3*2^(m+k+3-q) = 3 * 2^k, contradicting 2*2^k ∣ LHS
  have hG_rew : ∑ x ∈ S_neg, (2 : ℤ) ^ (m + k + 2 - p x) - 3 * (2 : ℤ) ^ (m + k + 3 - q) =
      3 * (2 : ℤ) ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard6] at hG_neg
    push_cast at hG_neg
    linarith
  have hdvd_lhs : (2 : ℤ) ^ (k + 1) ∣
      ∑ x ∈ S_neg, (2 : ℤ) ^ (m + k + 2 - p x) - 3 * (2 : ℤ) ^ (m + k + 3 - q) := by
    refine dvd_sub ?_ ?_
    · refine Finset.dvd_sum fun x hx => ?_
      have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
      exact ⟨(2 : ℤ) ^ (m + k + 2 - p x - (k + 1)), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
    · refine dvd_mul_of_dvd_right ?_ 3
      exact ⟨(2 : ℤ) ^ (m + k + 3 - q - (k + 1)), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
  rw [hG_rew] at hdvd_lhs
  obtain ⟨c, hc⟩ := hdvd_lhs
  have hpowk : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
  rw [hpowk] at hc
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have h3_eq : (3 : ℤ) = 2 * c := by nlinarith
  omega

/-! ### Geometric wrapper: r = 3 subcube averaging with r = 2 positive exclusion -/

lemma double_count_m_in_m2_of_m3 {α : Type*} [DecidableEq α] {m : ℕ}
    (S : Finset α) (hScard : S.card = m + 3) (f : Finset α → ℤ) :
    ∑ x ∈ S, ∑ T ∈ (S.erase x).powersetCard m, f T = 3 * ∑ T ∈ S.powersetCard m, f T := by
  have h1 : ∀ x ∈ S, ∑ T ∈ (S.erase x).powersetCard m, f T =
      ∑ T ∈ S.powersetCard m, if x ∉ T then f T else 0 := by
    intro x _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨hTsub, hTcard⟩
      refine ⟨⟨hTsub.trans (Finset.erase_subset x S), hTcard⟩, fun hxT => ?_⟩
      exact (Finset.mem_erase.mp (hTsub hxT)).1 rfl
    · rintro ⟨⟨hTsub, hTcard⟩, hxnotT⟩
      refine ⟨fun z hz => Finset.mem_erase.mpr ⟨fun hzx => hxnotT (hzx ▸ hz), hTsub hz⟩, hTcard⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powersetCard] at hT
  have hfilt : S.filter (fun x => x ∉ T) = S \ T := by ext x; simp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hT.1, hScard, hT.2]
  norm_num

/-- On any (m + 2)-subset S' ⊆ A with 1 ≤ m ≤ 16 and k ≥ 2, the positive branch q ≥ m + 3
    is excluded by `r2_arith_no_pos_le_sixteen`. -/
lemma r2_no_pos_subcube {a m k : ℕ} (hmk : m + k = a) (hm1 : 1 ≤ m) (hm16 : m ≤ 16) (hk2 : 2 ≤ k)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S' : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hS'sub : S' ⊆ A) (hS'card : S'.card = m + 2) :
    ∃ q : ℕ,
      ((1 ≤ q ∧ q ≤ m - 1) ∨ q = m + 2) ∧
      F a A u (S' ∪ B) = (2 : ℤ) ^ q ∧
      G a A v (S' ∪ B) = (2 : ℤ) ^ (m + k + 2 - q) := by
  obtain ⟨q, hq_dich, hFq, hGq, _⟩ :=
    subcube_exp_dichotomy hmk hm1 (by omega) (by omega) A u v hV hprev B S' hBsub hBcard hS'sub hS'card
  rcases hq_dich with hneg | heq | hpos
  · exact ⟨q, Or.inl hneg, hFq, hGq⟩
  · exact ⟨q, Or.inr heq, hFq, hGq⟩
  · exfalso
    -- Build p directly on S' and apply r2_arith_no_pos_le_sixteen to q
    have hex' : ∀ x ∈ S', ∃ px : ℕ,
        ((1 ≤ px ∧ px ≤ m - 1) ∨ px = m + 1 ∨ (m + 2 ≤ px ∧ px ≤ m + k)) ∧
        F a A u ((S'.erase x) ∪ B) = (2 : ℤ) ^ px ∧
        G a A v ((S'.erase x) ∪ B) = (2 : ℤ) ^ (m + k + 1 - px) := by
      intro x hx
      have hcard_e : (S'.erase x).card = m + 1 := by rw [Finset.card_erase_of_mem hx, hS'card]; omega
      obtain ⟨px, hpx, hFx, hGx, _⟩ :=
        subcube_exp_dichotomy hmk hm1 (by omega) (by omega) A u v hV hprev B (S'.erase x) hBsub hBcard
          ((Finset.erase_subset x S').trans hS'sub) hcard_e
      exact ⟨px, hpx, hFx, hGx⟩
    choose p hp_spec using hex'
    let p' : Fin (2 * a) → ℕ := fun x => if hx : x ∈ S' then p x hx else 0
    have hp' : ∀ x ∈ S', (1 ≤ p' x ∧ p' x ≤ m - 1) ∨ p' x = m + 1 ∨ (m + 2 ≤ p' x ∧ p' x ≤ m + k) := by
      intro x hx; simp only [p', dite_eq_left, hx]; exact (hp_spec x hx).1
    have hsumF : ∑ x ∈ S', ((2 : ℤ) ^ (p' x) - (2 : ℤ) ^ (m + 1)) =
        2 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2)) := by
      have hXA : (S' ∪ B) ∩ A = S' := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
          fun hzS => ⟨Or.inl hzS, hS'sub hzS⟩⟩
      obtain ⟨hsu, _⟩ := sum_powerset_eq_sum_m hmk A u v hprev B S' hBsub hBcard hS'sub
      have hF_S' : (2 : ℤ) ^ q - (2 : ℤ) ^ (m + 2) = ∑ T ∈ S'.powersetCard m, u (T ∪ B) := by
        have : F a A u (S' ∪ B) = (2 : ℤ) ^ (m + 2) + ∑ T ∈ S'.powersetCard m, u (T ∪ B) := by
          unfold F; rw [hXA, hS'card, hsu]
        linarith
      have hF_x : ∀ x ∈ S', (2 : ℤ) ^ (p' x) - (2 : ℤ) ^ (m + 1) =
          ∑ T ∈ (S'.erase x).powersetCard m, u (T ∪ B) := by
        intro x hx
        simp only [p', dite_eq_left, hx]
        have hS''sub : S'.erase x ⊆ A := (Finset.erase_subset x S').trans hS'sub
        have hXA' : ((S'.erase x) ∪ B) ∩ A = S'.erase x := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
            fun hzS => ⟨Or.inl hzS, hS''sub hzS⟩⟩
        have hcard_e : (S'.erase x).card = m + 1 := by rw [Finset.card_erase_of_mem hx, hS'card]; omega
        obtain ⟨hsu', _⟩ := sum_powerset_eq_sum_m hmk A u v hprev B (S'.erase x) hBsub hBcard hS''sub
        have : F a A u ((S'.erase x) ∪ B) = (2 : ℤ) ^ (m + 1) + ∑ T ∈ (S'.erase x).powersetCard m, u (T ∪ B) := by
          unfold F; rw [hXA', hcard_e, hsu']
        have hFx := (hp_spec x hx).2.1
        linarith
      rw [Finset.sum_congr rfl hF_x, hF_S']
      exact double_count_m_in_m1_of_m2 S' hS'card (fun T => u (T ∪ B))
    have hsumG : ∑ x ∈ S', ((2 : ℤ) ^ (m + k + 1 - p' x) - (2 : ℤ) ^ k) =
        2 * ((2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k) := by
      have hXAc : (S' ∪ B) ∩ Aᶜ = B := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hS'sub hzS) (Finset.mem_compl.mp hzAc)) id,
          fun hzB => ⟨Or.inr hzB, hBsub hzB⟩⟩
      obtain ⟨_, hsv⟩ := sum_powerset_eq_sum_m hmk A u v hprev B S' hBsub hBcard hS'sub
      have hG_S' : (2 : ℤ) ^ (m + k + 2 - q) - (2 : ℤ) ^ k = ∑ T ∈ S'.powersetCard m, v (T ∪ B) := by
        have : G a A v (S' ∪ B) = (2 : ℤ) ^ k + ∑ T ∈ S'.powersetCard m, v (T ∪ B) := by
          unfold G; rw [hXAc, hBcard, hsv]
        linarith
      have hG_x : ∀ x ∈ S', (2 : ℤ) ^ (m + k + 1 - p' x) - (2 : ℤ) ^ k =
          ∑ T ∈ (S'.erase x).powersetCard m, v (T ∪ B) := by
        intro x hx
        simp only [p', dite_eq_left, hx]
        have hS''sub : S'.erase x ⊆ A := (Finset.erase_subset x S').trans hS'sub
        have hXAc' : ((S'.erase x) ∪ B) ∩ Aᶜ = B := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hS''sub hzS) (Finset.mem_compl.mp hzAc)) id,
            fun hzB => ⟨Or.inr hzB, hBsub hzB⟩⟩
        obtain ⟨_, hsv'⟩ := sum_powerset_eq_sum_m hmk A u v hprev B (S'.erase x) hBsub hBcard hS''sub
        have : G a A v ((S'.erase x) ∪ B) = (2 : ℤ) ^ k + ∑ T ∈ (S'.erase x).powersetCard m, v (T ∪ B) := by
          unfold G; rw [hXAc', hBcard, hsv']
        have hGx := (hp_spec x hx).2.2
        linarith
      rw [Finset.sum_congr rfl hG_x, hG_S']
      exact double_count_m_in_m1_of_m2 S' hS'card (fun T => v (T ∪ B))
    exact r2_arith_no_pos_le_sixteen hm1 hm16 hk2 S' hS'card p' q hp' hpos.1 hpos.2 hsumF hsumG

/-! ### Uniform layer-vanishing (1 ≤ m ≤ 16, ALL k ≥ 3) and complete rigidity (3 ≤ a ≤ 19) -/

/-- Uniform layer vanishing for ALL 1 ≤ m ≤ 16 and ALL k ≥ 3 (no upper bound on k),
    shattering the sharp r = 2 obstruction at m = 13. -/
theorem uv_eq_zero_of_m_le_sixteen {a m k : ℕ} (hmk : m + k = a)
    (hm1 : 1 ≤ m) (hm16 : m ≤ 16) (hk3 : 3 ≤ k)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (R : Finset (Fin (2 * a))) (hRcard : R.card = a) (hRAc : (R ∩ Aᶜ).card = k) :
    u R = 0 ∧ v R = 0 := by
  have hRA_card : (R ∩ A).card = m := by
    have := card_inter_add_compl a A R; omega
  have hAc_sub : R ∩ Aᶜ ⊆ Aᶜ := Finset.inter_subset_right
  have hRA_sub : R ∩ A ⊆ A := Finset.inter_subset_right
  have hdiff_card : (A \ (R ∩ A)).card = k := by
    rw [Finset.card_sdiff_of_subset hRA_sub, hA, hRA_card]; omega
  obtain ⟨S0, hS0_sub, hS0_card⟩ := Finset.exists_subset_card_eq (s := A \ (R ∩ A)) (n := 3) (by omega)
  let S := (R ∩ A) ∪ S0
  have hSsub : S ⊆ A := Finset.union_subset hRA_sub (hS0_sub.trans Finset.sdiff_subset)
  have hdisj : Disjoint (R ∩ A) S0 :=
    Finset.disjoint_left.mpr fun z hz1 hz2 => (Finset.mem_sdiff.mp (hS0_sub hz2)).2 hz1
  have hScard : S.card = m + 3 := by
    rw [Finset.card_union_of_disjoint hdisj, hRA_card, hS0_card]
  let B := R ∩ Aᶜ
  obtain ⟨q, hq_dich, hFq, hGq, hq_zero⟩ :=
    subcube_exp_dichotomy hmk hm1 (by omega) (by omega) A u v hV hprev B S hAc_sub hRAc hSsub hScard
  -- Every (m + 2)-subset S.erase x has no positive branch by r2_arith_no_pos_le_sixteen
  have hex : ∀ x ∈ S, ∃ px : ℕ,
      ((1 ≤ px ∧ px ≤ m - 1) ∨ px = m + 2) ∧
      F a A u ((S.erase x) ∪ B) = (2 : ℤ) ^ px ∧
      G a A v ((S.erase x) ∪ B) = (2 : ℤ) ^ (m + k + 2 - px) := by
    intro x hx
    have hcard_e : (S.erase x).card = m + 2 := by rw [Finset.card_erase_of_mem hx, hScard]; omega
    exact r2_no_pos_subcube hmk hm1 hm16 (by omega) A u v hV hprev B (S.erase x) hAc_sub hRAc
      ((Finset.erase_subset x S).trans hSsub) hcard_e
  choose p hp_spec using hex
  let p' : Fin (2 * a) → ℕ := fun x => if hx : x ∈ S then p x hx else 0
  have hp' : ∀ x ∈ S, (1 ≤ p' x ∧ p' x ≤ m - 1) ∨ p' x = m + 2 := by
    intro x hx; simp only [p', dite_eq_left, hx]; exact (hp_spec x hx).1
  have hsumF : ∑ x ∈ S, ((2 : ℤ) ^ (p' x) - (2 : ℤ) ^ (m + 2)) =
      3 * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 3)) := by
    have hF_S : (2 : ℤ) ^ q - (2 : ℤ) ^ (m + 3) = ∑ T ∈ S.powersetCard m, u (T ∪ B) := by
      have hXA : (S ∪ B) ∩ A = S := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hAc_sub hzB))),
          fun hzS => ⟨Or.inl hzS, hSsub hzS⟩⟩
      obtain ⟨hsu, _⟩ := sum_powerset_eq_sum_m hmk A u v hprev B S hAc_sub hRAc hSsub
      have : F a A u (S ∪ B) = (2 : ℤ) ^ (m + 3) + ∑ T ∈ S.powersetCard m, u (T ∪ B) := by
        unfold F; rw [hXA, hScard, hsu]
      linarith
    have hF_x : ∀ x ∈ S, (2 : ℤ) ^ (p' x) - (2 : ℤ) ^ (m + 2) =
        ∑ T ∈ (S.erase x).powersetCard m, u (T ∪ B) := by
      intro x hx
      simp only [p', dite_eq_left, hx]
      have hS'sub : S.erase x ⊆ A := (Finset.erase_subset x S).trans hSsub
      have hXA : ((S.erase x) ∪ B) ∩ A = S.erase x := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hAc_sub hzB))),
          fun hzS => ⟨Or.inl hzS, hS'sub hzS⟩⟩
      have hcard_e : (S.erase x).card = m + 2 := by rw [Finset.card_erase_of_mem hx, hScard]; omega
      obtain ⟨hsu, _⟩ := sum_powerset_eq_sum_m hmk A u v hprev B (S.erase x) hAc_sub hRAc hS'sub
      have : F a A u ((S.erase x) ∪ B) = (2 : ℤ) ^ (m + 2) + ∑ T ∈ (S.erase x).powersetCard m, u (T ∪ B) := by
        unfold F; rw [hXA, hcard_e, hsu]
      have hFx := (hp_spec x hx).2.1
      linarith
    rw [Finset.sum_congr rfl hF_x, hF_S]
    exact double_count_m_in_m2_of_m3 S hScard (fun T => u (T ∪ B))
  have hsumG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 2 - p' x) - (2 : ℤ) ^ k) =
      3 * ((2 : ℤ) ^ (m + k + 3 - q) - (2 : ℤ) ^ k) := by
    have hG_S : (2 : ℤ) ^ (m + k + 3 - q) - (2 : ℤ) ^ k = ∑ T ∈ S.powersetCard m, v (T ∪ B) := by
      have hXAc : (S ∪ B) ∩ Aᶜ = B := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hSsub hzS) (Finset.mem_compl.mp hzAc)) id,
          fun hzB => ⟨Or.inr hzB, hAc_sub hzB⟩⟩
      obtain ⟨_, hsv⟩ := sum_powerset_eq_sum_m hmk A u v hprev B S hAc_sub hRAc hSsub
      have : G a A v (S ∪ B) = (2 : ℤ) ^ k + ∑ T ∈ S.powersetCard m, v (T ∪ B) := by
        unfold G; rw [hXAc, hRAc, hsv]
      linarith
    have hG_x : ∀ x ∈ S, (2 : ℤ) ^ (m + k + 2 - p' x) - (2 : ℤ) ^ k =
        ∑ T ∈ (S.erase x).powersetCard m, v (T ∪ B) := by
      intro x hx
      simp only [p', dite_eq_left, hx]
      have hS'sub : S.erase x ⊆ A := (Finset.erase_subset x S).trans hSsub
      have hXAc : ((S.erase x) ∪ B) ∩ Aᶜ = B := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hS'sub hzS) (Finset.mem_compl.mp hzAc)) id,
          fun hzB => ⟨Or.inr hzB, hAc_sub hzB⟩⟩
      obtain ⟨_, hsv⟩ := sum_powerset_eq_sum_m hmk A u v hprev B (S.erase x) hAc_sub hRAc hS'sub
      have : G a A v ((S.erase x) ∪ B) = (2 : ℤ) ^ k + ∑ T ∈ (S.erase x).powersetCard m, v (T ∪ B) := by
        unfold G; rw [hXAc, hRAc, hsv]
      have hGx := (hp_spec x hx).2.2
      linarith
    rw [Finset.sum_congr rfl hG_x, hG_S]
    exact double_count_m_in_m2_of_m3 S hScard (fun T => v (T ∪ B))
  rcases hq_dich with hq_neg | hq_eq | hq_pos
  · exact absurd (r3_arith_no_neg_of_no_pos_sub hm1 hk3 S p' q hp' hq_neg.1 hq_neg.2 hsumF hsumG) id
  · have hmem : R ∩ A ∈ S.powersetCard m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hRA_card⟩
    have hR_eq : (R ∩ A) ∪ B = R := by
      ext z; simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      exact ⟨fun h => h.elim And.left And.left, fun hz => by by_cases hA : z ∈ A <;> simp [hz, hA]⟩
    have := hq_zero hq_eq (R ∩ A) hmem
    rwa [hR_eq] at this
  · exact absurd (r3_arith_no_pos_of_no_pos_sub hm1 hk3 S p' q hp' hq_pos.1 hq_pos.2 hsumG) id

/-- Uniform strong induction settling ALL layers 0 ≤ k ≤ a for ALL 3 ≤ a ≤ 19,
    given only the uniform k = 1 and k = 2 vanishing theorems (brick 2ji, BalancedPolyZeroEdge). -/
theorem all_zero_of_a_le_nineteen {a : ℕ} (ha3 : 3 ≤ a) (ha19 : a ≤ 19)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v)
    (hk1 : ∀ (A' : Finset (Fin (2 * a))) (u' v' : Finset (Fin (2 * a)) → ℤ),
      A'.card = a → Valid a A' u' v' →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ A'ᶜ).card = 1 → u' R = 0 ∧ v' R = 0)
    (hk2 : 4 ≤ a → ∀ (A' : Finset (Fin (2 * a))) (u' v' : Finset (Fin (2 * a)) → ℤ),
      A'.card = a → Valid a A' u' v' →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ A'ᶜ).card = 2 → u' R = 0 ∧ v' R = 0) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → u R = 0 ∧ v R = 0 := by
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
        · by_cases hd1 : d = 1
          · by_cases ha4 : 4 ≤ a
            · rw [hd1] at heq
              exact hk2 ha4 A u v hA hV R hRcard heq
            · -- a = 3, (R ∩ Aᶜ).card = 2 => (R ∩ A).card = 1, apply hk1 to Aᶜ via valid_symm!
              have hAc_card : Aᶜ.card = a := card_Ac a A hA
              have hRA : (R ∩ A).card = 1 := by have := card_inter_add_compl a A R; omega
              have hRA' : (R ∩ Aᶜᶜ).card = 1 := by rwa [compl_compl]
              have hsym := hk1 Aᶜ v u hAc_card (valid_symm a A u v hV) R hRcard hRA'
              exact ⟨hsym.2, hsym.1⟩
          · -- d + 1 ≥ 3 and a ≤ 19 => m = a - (d + 1) ≤ 16!
            have hprev : ∀ R' : Finset (Fin (2 * a)), R'.card = a →
                (R' ∩ Aᶜ).card < d + 1 → u R' = 0 ∧ v R' = 0 :=
              fun R' hR' hlt' => ih (by omega) R' hR' (by omega)
            exact uv_eq_zero_of_m_le_sixteen (m := a - (d + 1)) (k := d + 1)
              (by omega) (by omega) (by omega) (by omega) A u v hA hV hprev R hRcard heq
  intro R hRcard
  by_cases hlt : (R ∩ Aᶜ).card < a
  · exact hind (a - 1) (by omega) R hRcard (by omega)
  · have hAc_card : Aᶜ.card = a := card_Ac a A hA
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

/-- Direct d3cc2a9dd8f7 theorem statement for ALL 3 ≤ a ≤ 19. -/
theorem no_neg_u_of_a_le_nineteen {a : ℕ} (ha3 : 3 ≤ a) (ha19 : a ≤ 19)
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
  have h0 := (all_zero_of_a_le_nineteen ha3 ha19 A u v hA hV hk1 hk2 T hT).1
  omega

#print axioms r2_arith_no_pos_le_sixteen
#print axioms r3_arith_no_pos_of_no_pos_sub
#print axioms r3_arith_no_neg_of_no_pos_sub
#print axioms uv_eq_zero_of_m_le_sixteen
#print axioms all_zero_of_a_le_nineteen
#print axioms no_neg_u_of_a_le_nineteen

end BalancedPolyStepR3

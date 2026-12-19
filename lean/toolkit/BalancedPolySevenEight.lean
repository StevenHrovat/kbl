import Mathlib

/-!
# Balanced multilinear factor rigidity for m ≤ 5, and complete a = 7 and a = 8 proofs

Toolkit brick 2jj extending bricks 2ja (BalancedPolyFactor.lean), 2jh (BalancedPolySix.lean),
and 2ji (BalancedPolyZeroEdge.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

Given 3 ≤ a, A : Finset (Fin (2 * a)) with A.card = a, and u v : Finset (Fin (2 * a)) → ℤ
satisfying Valid a A u v:
- local_rigidity_m_le_five_arith (uniform for all 1 ≤ m ≤ 5, 1 ≤ k):
  pure integer arithmetic rigidity on any (m + 1)-element family of (m, k)-sets when all
  (m + 1, k - 1)-sets vanish: the only solutions are all-zero or exactly three (-2^(m-1), 2^k).
- uv_dichotomy_of_prev_zero (uniform for all 1 ≤ m ≤ 5, 1 ≤ k):
  if every a-set R with (R ∩ Aᶜ).card = k - 1 has u R = 0 ∧ v R = 0, then every a-set T
  with (T ∩ A).card = m and (T ∩ Aᶜ).card = k satisfies (u T = 0 ∧ v T = 0) ∨
  (u T = -2^(m - 1) ∧ v T = 2^k).
- uv_eq_zero_of_k_eq_three_a7_a8 (a = 7 and a = 8):
  combining uv_dichotomy_of_prev_zero with global counting on A ∪ B (M ∈ {0, 15}) and
  double-counting on (A.erase x) ∪ B (m_x ∈ {0, 7}, forcing 7 ∣ 3 * M) proves M = 0, so
  every (a - 3, 3)-set has u T = 0 ∧ v T = 0.
- all_zero_of_a_eq_seven / no_neg_u_of_a_eq_seven (a = 7) and
  all_zero_of_a_eq_eight / no_neg_u_of_a_eq_eight (a = 8):
  complete proofs of row d3cc2a9dd8f7 at a = 7 and a = 8 (taking the uniform k = 1, 2
  vanishing theorems from brick 2ji BalancedPolyZeroEdge as hypotheses).

Break attempt: at m = 6 (so m + 1 = 7), the local arithmetic equation admits the genuine
solution r = 3 with d = [-1, -1, 1, 1, 1, 1, 2] (7 nonzero terms), so m ≤ 5 is sharp for
the single-step local rigidity lemma.
Created with AI assistance.
-/

namespace BalancedPolySevenEight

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

lemma valid_symm (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hV : Valid a A u v) : Valid a Aᶜ v u := by
  intro X
  obtain ⟨hF, hG, hmul, hF1, hG1⟩ := hV X
  have hF' : F a Aᶜ v X = G a A v X := rfl
  have hG' : G a Aᶜ u X = F a A u X := by simp [G, F, compl_compl]
  rw [hF', hG', mul_comm, compl_compl]
  exact ⟨hG, hF, hmul, hG1, hF1⟩

lemma card_inter_add_compl (a : ℕ) (A X : Finset (Fin (2 * a))) :
    (X ∩ A).card + (X ∩ Aᶜ).card = X.card := by
  have hd : Disjoint (X ∩ A) (X ∩ Aᶜ) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext z
  simp

lemma card_Ac (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a) : Aᶜ.card = a := by
  have h := Finset.card_compl A
  simp only [Fintype.card_fin] at h
  omega

lemma nat_pow_two_of_mul_eq_pow_two {x y n : ℕ} (h : x * y = 2 ^ n) :
    ∃ p ≤ n, x = 2 ^ p ∧ y = 2 ^ (n - p) := by
  have hx_dvd : x ∣ 2 ^ n := ⟨y, h.symm⟩
  rw [Nat.dvd_prime_pow Nat.prime_two] at hx_dvd
  obtain ⟨p, hp, rfl⟩ := hx_dvd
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

lemma pow_two_add_const (n c : ℕ) : (2 : ℤ) ^ (n + c) = (2 : ℤ) ^ c * (2 : ℤ) ^ n := by
  rw [pow_add, mul_comm]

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

lemma weight_nonneg {m k p : ℕ} (hm : 1 ≤ m) (hp : p ≤ m + k) :
    3 * (2 : ℤ) ^ (m + k) ≤ (2 : ℤ) ^ (k + 1 + p) + (2 : ℤ) ^ (2 * m + k - p) := by
  by_cases h1 : p = m
  · rw [h1]
    have e1 : k + 1 + m = m + k + 1 := by omega
    have e2 : 2 * m + k - m = m + k := by omega
    rw [e1, e2, pow_succ]
    linarith [pow_two_int_pos (m + k)]
  · by_cases h2 : p = m - 1
    · rw [h2]
      have e1 : k + 1 + (m - 1) = m + k := by omega
      have e2 : 2 * m + k - (m - 1) = m + k + 1 := by omega
      rw [e1, e2, pow_succ]
      linarith [pow_two_int_pos (m + k)]
    · by_cases h3 : m + 1 ≤ p
      · have hle : (2 : ℤ) ^ (m + k + 2) ≤ (2 : ℤ) ^ (k + 1 + p) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * m + k - p) := by positivity
        have h4 : (2 : ℤ) ^ (m + k + 2) = 4 * (2 : ℤ) ^ (m + k) := by rw [pow_two_add_const]; norm_num
        linarith [pow_two_int_pos (m + k)]
      · have hle : (2 : ℤ) ^ (m + k + 2) ≤ (2 : ℤ) ^ (2 * m + k - p) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (k + 1 + p) := by positivity
        have h4 : (2 : ℤ) ^ (m + k + 2) = 4 * (2 : ℤ) ^ (m + k) := by rw [pow_two_add_const]; norm_num
        linarith [pow_two_int_pos (m + k)]

lemma weight_eq_zero_iff {m k p : ℕ} (hm : 1 ≤ m) (hp : p ≤ m + k) :
    (2 : ℤ) ^ (k + 1 + p) + (2 : ℤ) ^ (2 * m + k - p) = 3 * (2 : ℤ) ^ (m + k) ↔
    p = m ∨ p = m - 1 := by
  constructor
  · intro heq
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2⟩ := hne
    by_cases h3 : m + 1 ≤ p
    · have hle : (2 : ℤ) ^ (m + k + 2) ≤ (2 : ℤ) ^ (k + 1 + p) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * m + k - p) := by positivity
      have h4 : (2 : ℤ) ^ (m + k + 2) = 4 * (2 : ℤ) ^ (m + k) := by rw [pow_two_add_const]; norm_num
      linarith [pow_two_int_pos (m + k)]
    · have hle : (2 : ℤ) ^ (m + k + 2) ≤ (2 : ℤ) ^ (2 * m + k - p) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (k + 1 + p) := by positivity
      have h4 : (2 : ℤ) ^ (m + k + 2) = 4 * (2 : ℤ) ^ (m + k) := by rw [pow_two_add_const]; norm_num
      linarith [pow_two_int_pos (m + k)]
  · rintro (h | h) <;> rw [h]
    · have e1 : k + 1 + m = m + k + 1 := by omega
      have e2 : 2 * m + k - m = m + k := by omega
      rw [e1, e2, pow_succ]; ring
    · have e1 : k + 1 + (m - 1) = m + k := by omega
      have e2 : 2 * m + k - (m - 1) = m + k + 1 := by omega
      rw [e1, e2, pow_succ]; ring

lemma two_mul_weight_cases {m k p : ℕ} (hm : 1 ≤ m) (hp : p ≤ m + k) :
    let w := (2 : ℤ) ^ (k + 1 + p) + (2 : ℤ) ^ (2 * m + k - p) - 3 * (2 : ℤ) ^ (m + k)
    (2 * w = 0) ∨ (2 * w = 3 * (2 : ℤ) ^ (m + k)) ∨ (8 * (2 : ℤ) ^ (m + k) ≤ 2 * w) := by
  intro w
  by_cases h0 : p = m ∨ p = m - 1
  · left
    have := (weight_eq_zero_iff hm hp).mpr h0
    linarith
  · push Not at h0
    by_cases h1 : p = m + 1
    · right; left
      dsimp only [w]
      rw [h1]
      have e1 : k + 1 + (m + 1) = m + k + 2 := by omega
      have e2 : 2 * m + k - (m + 1) + 1 = m + k := by omega
      have h2 : 2 * (2 : ℤ) ^ (2 * m + k - (m + 1)) = (2 : ℤ) ^ (m + k) := by
        rw [← pow_succ', e2]
      have h3 : (2 : ℤ) ^ (k + 1 + (m + 1)) = 4 * (2 : ℤ) ^ (m + k) := by
        rw [e1, pow_two_add_const]; norm_num
      linarith
    · by_cases h2 : 2 ≤ m ∧ p = m - 2
      · right; left
        obtain ⟨hm2, hp2⟩ := h2
        dsimp only [w]
        rw [hp2]
        have e1 : k + 1 + (m - 2) + 1 = m + k := by omega
        have e2 : 2 * m + k - (m - 2) = m + k + 2 := by omega
        have h3 : 2 * (2 : ℤ) ^ (k + 1 + (m - 2)) = (2 : ℤ) ^ (m + k) := by
          rw [← pow_succ', e1]
        have h4 : (2 : ℤ) ^ (2 * m + k - (m - 2)) = 4 * (2 : ℤ) ^ (m + k) := by
          rw [e2, pow_two_add_const]; norm_num
        linarith
      · right; right
        by_cases h3 : m + 2 ≤ p
        · have hle : (2 : ℤ) ^ (m + k + 3) ≤ (2 : ℤ) ^ (k + 1 + p) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * m + k - p) := by positivity
          have h8 : (2 : ℤ) ^ (m + k + 3) = 8 * (2 : ℤ) ^ (m + k) := by rw [pow_two_add_const]; norm_num
          dsimp only [w]; linarith [pow_two_int_pos (m + k)]
        · have hle : (2 : ℤ) ^ (m + k + 3) ≤ (2 : ℤ) ^ (2 * m + k - p) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hpos : (0 : ℤ) < (2 : ℤ) ^ (k + 1 + p) := by positivity
          have h8 : (2 : ℤ) ^ (m + k + 3) = 8 * (2 : ℤ) ^ (m + k) := by rw [pow_two_add_const]; norm_num
          dsimp only [w]; linarith [pow_two_int_pos (m + k)]

lemma split_sums_pos_neg {α : Type*} [DecidableEq α] {S : Finset α} {m k : ℕ} {p : α → ℕ} :
    let Spos := S.filter (fun i => m < p i)
    let Sneg := S.filter (fun i => p i < m)
    (∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) =
      (∑ i ∈ Spos, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m)) -
      (∑ i ∈ Sneg, ((2 : ℤ) ^ m - (2 : ℤ) ^ (p i)))) ∧
    (∑ i ∈ S, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) =
      (∑ i ∈ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k)) -
      (∑ i ∈ Spos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i)))) := by
  intro Spos Sneg
  have hdisj : Disjoint Spos Sneg := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  constructor
  · have hsub : ∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) =
        ∑ i ∈ Spos ∪ Sneg, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) := by
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro i hi hnot
      simp only [Finset.mem_union, Spos, Sneg, Finset.mem_filter, hi, true_and] at hnot
      have heq : p i = m := by omega
      rw [heq]; ring
    rw [hsub, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  · have hsub : ∑ i ∈ S, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) =
        ∑ i ∈ Spos ∪ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) := by
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro i hi hnot
      simp only [Finset.mem_union, Spos, Sneg, Finset.mem_filter, hi, true_and] at hnot
      have heq : p i = m := by omega
      rw [heq, Nat.add_sub_cancel_left]; ring
    rw [hsub, Finset.sum_union hdisj, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring

/-- Subcase A of local rigidity: q ≥ m + 3 is impossible for 1 ≤ m ≤ 5. -/
lemma local_rigidity_no_q_ge_m3 {α : Type*} [DecidableEq α]
    {S : Finset α} {m k q : ℕ} {p : α → ℕ}
    (hm1 : 1 ≤ m) (hm5 : m ≤ 5) (hk1 : 1 ≤ k) (hScard : S.card = m + 1)
    (hq : q ≤ m + k) (hq_hi : m + 3 ≤ q)
    (hE1 : (2 : ℤ) ^ (m + 1) + ∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) = (2 : ℤ) ^ q)
    (hE2 : (2 : ℤ) ^ k + ∑ i ∈ S, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) =
      (2 : ℤ) ^ (m + k + 1 - q)) : False := by
  let Spos := S.filter (fun i => m < p i)
  let Sneg := S.filter (fun i => p i < m)
  have hdisj : Disjoint Spos Sneg := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hcard_sum : Spos.card + Sneg.card ≤ m + 1 := by
    have hsub : Spos ∪ Sneg ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans hScard.le
  obtain ⟨hsplit1, hsplit2⟩ := split_sums_pos_neg (S := S) (m := m) (k := k) (p := p)
  have hE1s : (2 : ℤ) ^ (m + 1) + (∑ i ∈ Spos, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m)) -
      (∑ i ∈ Sneg, ((2 : ℤ) ^ m - (2 : ℤ) ^ (p i))) = (2 : ℤ) ^ q := by linarith
  have hE2s : (∑ i ∈ Spos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i))) =
      (∑ i ∈ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k)) +
      ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - q)) := by linarith
  have hpos_lt : ∀ i ∈ Spos, (2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i) < (2 : ℤ) ^ k :=
    fun i _ => by linarith [pow_two_int_pos (m + k - p i)]
  have hpos_ge : ∀ i ∈ Spos, (2 : ℤ) ^ (k - 1) ≤ (2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i) := by
    intro i hi
    have hmi : m < p i := (Finset.mem_filter.mp hi).2
    have hle : (2 : ℤ) ^ (m + k - p i) ≤ (2 : ℤ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    linarith
  have hneg_ge : ∀ i ∈ Sneg, (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k := by
    intro i hi
    have hmi : p i < m := (Finset.mem_filter.mp hi).2
    have hle : (2 : ℤ) ^ (k + 1) ≤ (2 : ℤ) ^ (m + k - p i) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
    linarith
  have hrem_pos : (0 : ℤ) < (2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - q) := by
    have hlt : (2 : ℤ) ^ (m + k + 1 - q) < (2 : ℤ) ^ k :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  by_cases hneg0 : Sneg.card = 0
  · have hSneg_e : Sneg = ∅ := Finset.card_eq_zero.mp hneg0
    rw [hSneg_e, Finset.sum_empty, zero_add] at hE2s
    have hcard_le1 : Spos.card ≤ 1 := by
      have hlb : (Spos.card : ℤ) * (2 : ℤ) ^ (k - 1) ≤
          ∑ i ∈ Spos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i)) := by
        calc (Spos.card : ℤ) * (2 : ℤ) ^ (k - 1)
            = ∑ _i ∈ Spos, (2 : ℤ) ^ (k - 1) := by simp
          _ ≤ ∑ i ∈ Spos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i)) := Finset.sum_le_sum hpos_ge
      have hub : (2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 1 - q) < 2 * (2 : ℤ) ^ (k - 1) := by
        have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        linarith [pow_two_int_pos (m + k + 1 - q)]
      have hpos_k : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
      have : (Spos.card : ℤ) < 2 := by nlinarith
      omega
    by_cases hpos0 : Spos.card = 0
    · have hSpos_e : Spos = ∅ := Finset.card_eq_zero.mp hpos0
      rw [hSpos_e, hSneg_e, Finset.sum_empty, add_zero, Finset.sum_empty, sub_zero] at hE1s
      have hlt : (2 : ℤ) ^ (m + 1) < (2 : ℤ) ^ q := pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    · have hpos1 : Spos.card = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hpos1
      rw [hi₀, hSneg_e, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hE1s
      have hi₀_mem : i₀ ∈ Spos := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hpi₀ : m < p i₀ := (Finset.mem_filter.mp hi₀_mem).2
      have hpow_eq : (2 : ℤ) ^ m * (1 + (2 : ℤ) ^ (p i₀ - m)) = (2 : ℤ) ^ m * (2 : ℤ) ^ (q - m) := by
        have e1 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
        have e2 : (2 : ℤ) ^ m * (2 : ℤ) ^ (p i₀ - m) = (2 : ℤ) ^ (p i₀) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hpi₀)]
        have e3 : (2 : ℤ) ^ m * (2 : ℤ) ^ (q - m) = (2 : ℤ) ^ q := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        linarith
      have hodd : 1 + (2 : ℤ) ^ (p i₀ - m) = (2 : ℤ) ^ (q - m) :=
        mul_left_cancel₀ (ne_of_gt (pow_two_int_pos m)) hpow_eq
      have heven1 : (2 : ℤ) ∣ (2 : ℤ) ^ (p i₀ - m) := dvd_pow_self 2 (by omega)
      have heven2 : (2 : ℤ) ∣ (2 : ℤ) ^ (q - m) := dvd_pow_self 2 (by omega)
      have h2dvd1 : (2 : ℤ) ∣ 1 := by
        have : (1 : ℤ) = (2 : ℤ) ^ (q - m) - (2 : ℤ) ^ (p i₀ - m) := by linarith
        rw [this]; exact dvd_sub heven2 heven1
      omega
  · by_cases hneg1 : Sneg.card = 1
    · obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hneg1
      have hi₁_mem : i₁ ∈ Sneg := by rw [hi₁]; exact Finset.mem_singleton_self i₁
      have hpi₁_lt : p i₁ < m := (Finset.mem_filter.mp hi₁_mem).2
      rw [hi₁, Finset.sum_singleton] at hE1s
      have hdvd_pos : (2 : ℤ) ^ m ∣ ∑ i ∈ Spos, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) := by
        refine Finset.dvd_sum fun i hi => ?_
        have hpi : m < p i := (Finset.mem_filter.mp hi).2
        exact dvd_sub (pow_dvd_pow 2 (le_of_lt hpi)) (dvd_refl _)
      have hdvd_q : (2 : ℤ) ^ m ∣ (2 : ℤ) ^ q := pow_dvd_pow 2 (by omega)
      have hdvd_m1 : (2 : ℤ) ^ m ∣ (2 : ℤ) ^ (m + 1) := pow_dvd_pow 2 (by omega)
      have hdvd_pi₁ : (2 : ℤ) ^ m ∣ (2 : ℤ) ^ (p i₁) := by
        have hrew : (2 : ℤ) ^ (p i₁) = (2 : ℤ) ^ q - (2 : ℤ) ^ (m + 1) -
            (∑ i ∈ Spos, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m)) + (2 : ℤ) ^ m := by linarith
        rw [hrew]
        exact dvd_add (dvd_sub (dvd_sub hdvd_q hdvd_m1) hdvd_pos) (dvd_refl _)
      have hle_pow : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ (p i₁) := Int.le_of_dvd (pow_two_int_pos (p i₁)) hdvd_pi₁
      have hlt_pow : (2 : ℤ) ^ (p i₁) < (2 : ℤ) ^ m := pow_lt_pow_right₀ (by norm_num) hpi₁_lt
      linarith
    · have hsum_neg_lb : (Sneg.card : ℤ) * (2 : ℤ) ^ k ≤
          ∑ i ∈ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) := by
        calc (Sneg.card : ℤ) * (2 : ℤ) ^ k
            = ∑ _i ∈ Sneg, (2 : ℤ) ^ k := by simp
          _ ≤ ∑ i ∈ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) := Finset.sum_le_sum hneg_ge
      have hsum_pos_ub : ∑ i ∈ Spos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i)) ≤
          (Spos.card : ℤ) * (2 : ℤ) ^ k := by
        calc ∑ i ∈ Spos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i))
            ≤ ∑ _i ∈ Spos, (2 : ℤ) ^ k := Finset.sum_le_sum fun i hi => le_of_lt (hpos_lt i hi)
          _ = (Spos.card : ℤ) * (2 : ℤ) ^ k := by simp
      have hpos_k : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      have hpos_gt_neg : Sneg.card < Spos.card := by
        have : (Sneg.card : ℤ) * (2 : ℤ) ^ k < (Spos.card : ℤ) * (2 : ℤ) ^ k := by linarith
        have : (Sneg.card : ℤ) < (Spos.card : ℤ) := by nlinarith
        omega
      have hneg_eq2 : Sneg.card = 2 := by omega
      have hall_m1 : ∀ i ∈ Sneg, p i = m - 1 := by
        intro i hi
        have hmi : p i < m := (Finset.mem_filter.mp hi).2
        by_contra hne
        have hbig : 3 * (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k := by
          have hle1 : (2 : ℤ) ^ (k + 2) ≤ (2 : ℤ) ^ (m + k - p i) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have heq1 : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by rw [pow_two_add_const]; norm_num
          linarith
        have hsum_big : 4 * (2 : ℤ) ^ k ≤ ∑ j ∈ Sneg, ((2 : ℤ) ^ (m + k - p j) - (2 : ℤ) ^ k) := by
          rw [← Finset.add_sum_erase _ _ hi]
          have herase_card : (Sneg.erase i).card = 1 := by
            rw [Finset.card_erase_of_mem hi, hneg_eq2]
          have herase_lb : (2 : ℤ) ^ k ≤ ∑ j ∈ Sneg.erase i, ((2 : ℤ) ^ (m + k - p j) - (2 : ℤ) ^ k) := by
            calc (2 : ℤ) ^ k
                = ((Sneg.erase i).card : ℤ) * (2 : ℤ) ^ k := by rw [herase_card]; ring
              _ = ∑ _j ∈ Sneg.erase i, (2 : ℤ) ^ k := by simp
              _ ≤ ∑ j ∈ Sneg.erase i, ((2 : ℤ) ^ (m + k - p j) - (2 : ℤ) ^ k) :=
                  Finset.sum_le_sum fun j hj => hneg_ge j (Finset.mem_of_mem_erase hj)
          linarith
        have : (4 : ℤ) * (2 : ℤ) ^ k < (Spos.card : ℤ) * (2 : ℤ) ^ k := by linarith
        have : (4 : ℤ) < (Spos.card : ℤ) := by nlinarith
        omega
      have hneg_sum1 : ∑ i ∈ Sneg, ((2 : ℤ) ^ m - (2 : ℤ) ^ (p i)) = (2 : ℤ) ^ m := by
        have hm_eq : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        calc ∑ i ∈ Sneg, ((2 : ℤ) ^ m - (2 : ℤ) ^ (p i))
            = ∑ _i ∈ Sneg, (2 : ℤ) ^ (m - 1) :=
              Finset.sum_congr rfl fun i hi => by rw [hall_m1 i hi]; linarith
          _ = (Sneg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by simp
          _ = (2 : ℤ) ^ m := by rw [hneg_eq2]; push_cast; linarith
      have hneg_sum2 : ∑ i ∈ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) = 2 * (2 : ℤ) ^ k := by
        calc ∑ i ∈ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k)
            = ∑ _i ∈ Sneg, (2 : ℤ) ^ k :=
              Finset.sum_congr rfl fun i hi => by
                rw [hall_m1 i hi]
                have : m + k - (m - 1) = k + 1 := by omega
                rw [this, pow_succ]; ring
          _ = (Sneg.card : ℤ) * (2 : ℤ) ^ k := by simp
          _ = 2 * (2 : ℤ) ^ k := by rw [hneg_eq2]; norm_num
      by_cases hpos3 : Spos.card = 3
      · have hsum_pos2 : ∑ i ∈ Spos, (2 : ℤ) ^ (m + k - p i) = (2 : ℤ) ^ (m + k + 1 - q) := by
          have hconst : ∑ i ∈ Spos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i)) =
              3 * (2 : ℤ) ^ k - ∑ i ∈ Spos, (2 : ℤ) ^ (m + k - p i) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, hpos3, nsmul_eq_mul]; norm_num
          linarith
        have hall_ge_q : ∀ i ∈ Spos, q ≤ p i := by
          intro i hi
          have hlt : (2 : ℤ) ^ (m + k - p i) < (2 : ℤ) ^ (m + k + 1 - q) := by
            have hne : (Spos.erase i).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hi, hpos3]; omega
            obtain ⟨j, hj⟩ := hne
            have hpos_j : (0 : ℤ) < (2 : ℤ) ^ (m + k - p j) := by positivity
            have hle_sum : (2 : ℤ) ^ (m + k - p i) + (2 : ℤ) ^ (m + k - p j) ≤
                ∑ l ∈ Spos, (2 : ℤ) ^ (m + k - p l) := by
              rw [← Finset.add_sum_erase _ _ hi]
              have hle_er : (2 : ℤ) ^ (m + k - p j) ≤ ∑ l ∈ Spos.erase i, (2 : ℤ) ^ (m + k - p l) :=
                Finset.single_le_sum (fun l _ => le_of_lt (pow_two_int_pos _)) hj
              linarith
            linarith
          by_contra hnot
          have : (2 : ℤ) ^ (m + k + 1 - q) ≤ (2 : ℤ) ^ (m + k - p i) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hsum_pos1_lb : 3 * (2 : ℤ) ^ q ≤ ∑ i ∈ Spos, (2 : ℤ) ^ (p i) := by
          calc 3 * (2 : ℤ) ^ q
              = (Spos.card : ℤ) * (2 : ℤ) ^ q := by rw [hpos3]; norm_num
            _ = ∑ _i ∈ Spos, (2 : ℤ) ^ q := by simp
            _ ≤ ∑ i ∈ Spos, (2 : ℤ) ^ (p i) := Finset.sum_le_sum fun i hi =>
                pow_le_pow_right₀ (by norm_num) (hall_ge_q i hi)
        have hE1_rew : ∑ i ∈ Spos, (2 : ℤ) ^ (p i) = (2 : ℤ) ^ q + 2 * (2 : ℤ) ^ m := by
          have hconst : ∑ i ∈ Spos, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) =
              (∑ i ∈ Spos, (2 : ℤ) ^ (p i)) - 3 * (2 : ℤ) ^ m := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, hpos3, nsmul_eq_mul]; norm_num
          have e1 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
          linarith
        have hlt : (2 : ℤ) ^ m < (2 : ℤ) ^ q := pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      · have hpos4 : Spos.card = 4 := by omega
        have hE1_rew : ∑ i ∈ Spos, (2 : ℤ) ^ (p i) = (2 : ℤ) ^ q + 3 * (2 : ℤ) ^ m := by
          have hconst : ∑ i ∈ Spos, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) =
              (∑ i ∈ Spos, (2 : ℤ) ^ (p i)) - 4 * (2 : ℤ) ^ m := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, hpos4, nsmul_eq_mul]; norm_num
          have e1 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
          linarith
        have hfac : (2 : ℤ) ^ m * (∑ i ∈ Spos, (2 : ℤ) ^ (p i - m)) =
            (2 : ℤ) ^ m * ((2 : ℤ) ^ (q - m) + 3) := by
          rw [Finset.mul_sum]
          have hlhs : ∑ i ∈ Spos, (2 : ℤ) ^ m * (2 : ℤ) ^ (p i - m) = ∑ i ∈ Spos, (2 : ℤ) ^ (p i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hpi : m < p i := (Finset.mem_filter.mp hi).2
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hpi)]
          have hrhs : (2 : ℤ) ^ m * ((2 : ℤ) ^ (q - m) + 3) = (2 : ℤ) ^ q + 3 * (2 : ℤ) ^ m := by
            rw [mul_add, ← pow_add, Nat.add_sub_of_le (by omega)]; ring
          rw [hlhs, hrhs]; exact hE1_rew
        have hpar : ∑ i ∈ Spos, (2 : ℤ) ^ (p i - m) = (2 : ℤ) ^ (q - m) + 3 :=
          mul_left_cancel₀ (ne_of_gt (pow_two_int_pos m)) hfac
        have heven_lhs : (2 : ℤ) ∣ ∑ i ∈ Spos, (2 : ℤ) ^ (p i - m) := by
          refine Finset.dvd_sum fun i hi => ?_
          have hpi : m < p i := (Finset.mem_filter.mp hi).2
          exact dvd_pow_self 2 (by omega)
        have heven_q : (2 : ℤ) ∣ (2 : ℤ) ^ (q - m) := dvd_pow_self 2 (by omega)
        have h2dvd3 : (2 : ℤ) ∣ 3 := by
          have : (3 : ℤ) = (∑ i ∈ Spos, (2 : ℤ) ^ (p i - m)) - (2 : ℤ) ^ (q - m) := by linarith
          rw [this]; exact dvd_sub heven_lhs heven_q
        omega

/-- Subcase B of local rigidity: q ≤ m - 3 is impossible for 1 ≤ m ≤ 5. -/
lemma local_rigidity_no_q_le_m3 {α : Type*} [DecidableEq α]
    {S : Finset α} {m k q : ℕ} {p : α → ℕ}
    (hm5 : m ≤ 5) (hk1 : 1 ≤ k) (hScard : S.card = m + 1)
    (hp : ∀ i ∈ S, 1 ≤ p i ∧ p i ≤ m + k - 1)
    (hq1 : 1 ≤ q) (hq_lo : q + 3 ≤ m)
    (hE1 : (2 : ℤ) ^ (m + 1) + ∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) = (2 : ℤ) ^ q)
    (hE2 : (2 : ℤ) ^ k + ∑ i ∈ S, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) =
      (2 : ℤ) ^ (m + k + 1 - q)) : False := by
  let Spos := S.filter (fun i => m < p i)
  let Sneg := S.filter (fun i => p i < m)
  have hdisj : Disjoint Spos Sneg := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hcard_sum : Spos.card + Sneg.card ≤ m + 1 := by
    have hsub : Spos ∪ Sneg ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans hScard.le
  obtain ⟨hsplit1, hsplit2⟩ := split_sums_pos_neg (S := S) (m := m) (k := k) (p := p)
  have hE1s : (2 : ℤ) ^ (m + 1) + (∑ i ∈ Spos, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m)) -
      (∑ i ∈ Sneg, ((2 : ℤ) ^ m - (2 : ℤ) ^ (p i))) = (2 : ℤ) ^ q := by linarith
  have hE2s : (2 : ℤ) ^ k + (∑ i ∈ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k)) -
      (∑ i ∈ Spos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k - p i))) = (2 : ℤ) ^ (m + k + 1 - q) := by
    linarith
  by_cases hpos1 : Spos.card = 1
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hpos1
    have hi₀_mem : i₀ ∈ Spos := by rw [hi₀]; exact Finset.mem_singleton_self i₀
    have hpi₀ : m < p i₀ := (Finset.mem_filter.mp hi₀_mem).2
    rw [hi₀, Finset.sum_singleton] at hE2s
    have hdvd_neg : (2 : ℤ) ^ k ∣ ∑ i ∈ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hpi : p i < m := (Finset.mem_filter.mp hi).2
      exact dvd_sub (pow_dvd_pow 2 (by omega)) (dvd_refl _)
    have hdvd_rhs : (2 : ℤ) ^ k ∣ (2 : ℤ) ^ (m + k + 1 - q) := pow_dvd_pow 2 (by omega)
    have hdvd_i₀ : (2 : ℤ) ^ k ∣ (2 : ℤ) ^ (m + k - p i₀) := by
      have hrew : (2 : ℤ) ^ (m + k - p i₀) =
          (2 : ℤ) ^ (m + k + 1 - q) - (∑ i ∈ Sneg, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k)) := by
        linarith
      rw [hrew]; exact dvd_sub hdvd_rhs hdvd_neg
    have hle_pow : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (m + k - p i₀) := Int.le_of_dvd (pow_two_int_pos _) hdvd_i₀
    have hlt_pow : (2 : ℤ) ^ (m + k - p i₀) < (2 : ℤ) ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  · by_cases hpos2 : 2 ≤ Spos.card
    · have hneg_ub : ∑ i ∈ Sneg, ((2 : ℤ) ^ m - (2 : ℤ) ^ (p i)) ≤
          (Sneg.card : ℤ) * ((2 : ℤ) ^ m - 2) := by
        calc ∑ i ∈ Sneg, ((2 : ℤ) ^ m - (2 : ℤ) ^ (p i))
            ≤ ∑ _i ∈ Sneg, ((2 : ℤ) ^ m - 2) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hpi := hp i (Finset.mem_of_mem_filter i hi)
              have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ (p i) := by
                have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (p i) := pow_le_pow_right₀ (by norm_num) hpi.1
                simpa using this
              linarith
          _ = (Sneg.card : ℤ) * ((2 : ℤ) ^ m - 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hpos_lb : (Spos.card : ℤ) * (2 : ℤ) ^ m ≤
          ∑ i ∈ Spos, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) := by
        calc (Spos.card : ℤ) * (2 : ℤ) ^ m
            = ∑ _i ∈ Spos, (2 : ℤ) ^ m := by simp
          _ ≤ ∑ i ∈ Spos, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hpi : m < p i := (Finset.mem_filter.mp hi).2
              have hle1 : (2 : ℤ) ^ (m + 1) ≤ (2 : ℤ) ^ (p i) := pow_le_pow_right₀ (by norm_num) hpi
              have heq1 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
              linarith
      have hneg_le4 : (Sneg.card : ℤ) ≤ 4 := by exact_mod_cast (show Sneg.card ≤ 4 by omega)
      have hpos_ge2 : (2 : ℤ) ≤ (Spos.card : ℤ) := by exact_mod_cast hpos2
      have hm_cases : m = 4 ∨ m = 5 := by omega
      rcases hm_cases with rfl | rfl
      · have hq1' : q = 1 := by omega
        subst hq1'
        norm_num at hE1s hneg_ub hpos_lb; linarith
      · have hq12 : q = 1 ∨ q = 2 := by omega
        rcases hq12 with rfl | rfl <;> (norm_num at hE1s hneg_ub hpos_lb; linarith)
    · have hpos0 : Spos.card = 0 := by omega
      have hSpos_e : Spos = ∅ := Finset.card_eq_zero.mp hpos0
      have hall_le : ∀ i ∈ S, 1 ≤ p i ∧ p i ≤ m := by
        intro i hi
        refine ⟨(hp i hi).1, ?_⟩
        by_contra hgt
        have : i ∈ Spos := Finset.mem_filter.mpr ⟨hi, by omega⟩
        rw [hSpos_e] at this; exact Finset.notMem_empty i this
      have hE2_div : 1 + ∑ i ∈ S, ((2 : ℤ) ^ (m - p i) - 1) = (2 : ℤ) ^ (m + 1 - q) := by
        have hfac : (2 : ℤ) ^ k * (1 + ∑ i ∈ S, ((2 : ℤ) ^ (m - p i) - 1)) =
            (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 1 - q) := by
          rw [mul_add, mul_one, Finset.mul_sum]
          have hlhs : ∑ i ∈ S, (2 : ℤ) ^ k * ((2 : ℤ) ^ (m - p i) - 1) =
              ∑ i ∈ S, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hpi := (hall_le i hi).2
            rw [mul_sub, mul_one, ← pow_add]; congr 1; congr 1; omega
          have hrhs : (2 : ℤ) ^ k * (2 : ℤ) ^ (m + 1 - q) = (2 : ℤ) ^ (m + k + 1 - q) := by
            rw [← pow_add]; congr 1; omega
          rw [hlhs, hrhs]; exact hE2
        exact mul_left_cancel₀ (ne_of_gt (pow_two_int_pos k)) hfac
      let c1 := (S.filter (fun i => p i = 1)).card
      let c2 := (S.filter (fun i => p i = 2)).card
      let c3 := (S.filter (fun i => p i = 3)).card
      let c4 := (S.filter (fun i => p i = 4)).card
      let c5 := (S.filter (fun i => p i = 5)).card
      have hm_cases : m = 4 ∨ m = 5 := by omega
      rcases hm_cases with rfl | rfl
      · have hq1' : q = 1 := by omega
        subst hq1'
        have heq : S = (S.filter (fun i => p i = 1)) ∪ (S.filter (fun i => p i = 2)) ∪
            (S.filter (fun i => p i = 3)) ∪ (S.filter (fun i => p i = 4)) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hi; have h := hall_le i hi
            rcases (show p i = 1 ∨ p i = 2 ∨ p i = 3 ∨ p i = 4 by omega) with hp | hp | hp | hp <;> simp [hi, hp]
          · rintro (((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
        have hd1 : Disjoint (S.filter (fun i => p i = 1)) (S.filter (fun i => p i = 2)) := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
        have hd2 : Disjoint ((S.filter (fun i => p i = 1)) ∪ (S.filter (fun i => p i = 2)))
            (S.filter (fun i => p i = 3)) := by
          simp only [Finset.disjoint_union_left, Finset.disjoint_filter]
          exact ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩
        have hd3 : Disjoint ((S.filter (fun i => p i = 1)) ∪ (S.filter (fun i => p i = 2)) ∪
            (S.filter (fun i => p i = 3))) (S.filter (fun i => p i = 4)) := by
          simp only [Finset.disjoint_union_left, Finset.disjoint_filter]
          exact ⟨⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩, fun _ _ h1 h2 => by omega⟩
        have hsum_c : c1 + c2 + c3 + c4 = 5 := by
          have hc := congr_arg Finset.card heq
          rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
              Finset.card_union_of_disjoint hd1] at hc
          omega
        have hsum1 : ∑ i ∈ S, ((2 : ℤ) ^ (p i) - 16) =
            -(14 * (c1 : ℤ) + 12 * (c2 : ℤ) + 8 * (c3 : ℤ)) := by
          conv_lhs => rw [heq]
          rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
          have s1 : ∑ i ∈ S.filter (fun i => p i = 1), ((2 : ℤ) ^ (p i) - 16) = -14 * (c1 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 1), (-14 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c1]; ring
          have s2 : ∑ i ∈ S.filter (fun i => p i = 2), ((2 : ℤ) ^ (p i) - 16) = -12 * (c2 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 2), (-12 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c2]; ring
          have s3 : ∑ i ∈ S.filter (fun i => p i = 3), ((2 : ℤ) ^ (p i) - 16) = -8 * (c3 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 3), (-8 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c3]; ring
          have s4 : ∑ i ∈ S.filter (fun i => p i = 4), ((2 : ℤ) ^ (p i) - 16) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
          rw [s1, s2, s3, s4]; ring
        have hsum2 : ∑ i ∈ S, ((2 : ℤ) ^ (4 - p i) - 1) =
            7 * (c1 : ℤ) + 3 * (c2 : ℤ) + (c3 : ℤ) := by
          conv_lhs => rw [heq]
          rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
          have s1 : ∑ i ∈ S.filter (fun i => p i = 1), ((2 : ℤ) ^ (4 - p i) - 1) = 7 * (c1 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 1), (7 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c1]; ring
          have s2 : ∑ i ∈ S.filter (fun i => p i = 2), ((2 : ℤ) ^ (4 - p i) - 1) = 3 * (c2 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 2), (3 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c2]; ring
          have s3 : ∑ i ∈ S.filter (fun i => p i = 3), ((2 : ℤ) ^ (4 - p i) - 1) = (c3 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 3), (1 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c3]
          have s4 : ∑ i ∈ S.filter (fun i => p i = 4), ((2 : ℤ) ^ (4 - p i) - 1) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
          rw [s1, s2, s3, s4]; ring
        have h16 : (2 : ℤ) ^ 4 = 16 := by norm_num
        rw [h16, hsum1] at hE1; rw [hsum2] at hE2_div; norm_num at hE1 hE2_div; omega
      · have heq : S = (S.filter (fun i => p i = 1)) ∪ (S.filter (fun i => p i = 2)) ∪
            (S.filter (fun i => p i = 3)) ∪ (S.filter (fun i => p i = 4)) ∪
            (S.filter (fun i => p i = 5)) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hi; have h := hall_le i hi
            rcases (show p i = 1 ∨ p i = 2 ∨ p i = 3 ∨ p i = 4 ∨ p i = 5 by omega) with hp | hp | hp | hp | hp <;> simp [hi, hp]
          · rintro ((((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
        have hd1 : Disjoint (S.filter (fun i => p i = 1)) (S.filter (fun i => p i = 2)) := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
        have hd2 : Disjoint ((S.filter (fun i => p i = 1)) ∪ (S.filter (fun i => p i = 2)))
            (S.filter (fun i => p i = 3)) := by
          simp only [Finset.disjoint_union_left, Finset.disjoint_filter]
          exact ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩
        have hd3 : Disjoint ((S.filter (fun i => p i = 1)) ∪ (S.filter (fun i => p i = 2)) ∪
            (S.filter (fun i => p i = 3))) (S.filter (fun i => p i = 4)) := by
          simp only [Finset.disjoint_union_left, Finset.disjoint_filter]
          exact ⟨⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩, fun _ _ h1 h2 => by omega⟩
        have hd4 : Disjoint ((S.filter (fun i => p i = 1)) ∪ (S.filter (fun i => p i = 2)) ∪
            (S.filter (fun i => p i = 3)) ∪ (S.filter (fun i => p i = 4)))
            (S.filter (fun i => p i = 5)) := by
          simp only [Finset.disjoint_union_left, Finset.disjoint_filter]
          exact ⟨⟨⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩, fun _ _ h1 h2 => by omega⟩,
                 fun _ _ h1 h2 => by omega⟩
        have hsum_c : c1 + c2 + c3 + c4 + c5 = 6 := by
          have hc := congr_arg Finset.card heq
          rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
              Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
          omega
        have hsum1 : ∑ i ∈ S, ((2 : ℤ) ^ (p i) - 32) =
            -(30 * (c1 : ℤ) + 28 * (c2 : ℤ) + 24 * (c3 : ℤ) + 16 * (c4 : ℤ)) := by
          conv_lhs => rw [heq]
          rw [Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
          have s1 : ∑ i ∈ S.filter (fun i => p i = 1), ((2 : ℤ) ^ (p i) - 32) = -30 * (c1 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 1), (-30 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c1]; ring
          have s2 : ∑ i ∈ S.filter (fun i => p i = 2), ((2 : ℤ) ^ (p i) - 32) = -28 * (c2 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 2), (-28 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c2]; ring
          have s3 : ∑ i ∈ S.filter (fun i => p i = 3), ((2 : ℤ) ^ (p i) - 32) = -24 * (c3 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 3), (-24 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c3]; ring
          have s4 : ∑ i ∈ S.filter (fun i => p i = 4), ((2 : ℤ) ^ (p i) - 32) = -16 * (c4 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 4), (-16 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c4]; ring
          have s5 : ∑ i ∈ S.filter (fun i => p i = 5), ((2 : ℤ) ^ (p i) - 32) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
          rw [s1, s2, s3, s4, s5]; ring
        have hsum2 : ∑ i ∈ S, ((2 : ℤ) ^ (5 - p i) - 1) =
            15 * (c1 : ℤ) + 7 * (c2 : ℤ) + 3 * (c3 : ℤ) + (c4 : ℤ) := by
          conv_lhs => rw [heq]
          rw [Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
          have s1 : ∑ i ∈ S.filter (fun i => p i = 1), ((2 : ℤ) ^ (5 - p i) - 1) = 15 * (c1 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 1), (15 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c1]; ring
          have s2 : ∑ i ∈ S.filter (fun i => p i = 2), ((2 : ℤ) ^ (5 - p i) - 1) = 7 * (c2 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 2), (7 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c2]; ring
          have s3 : ∑ i ∈ S.filter (fun i => p i = 3), ((2 : ℤ) ^ (5 - p i) - 1) = 3 * (c3 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 3), (3 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c3]; ring
          have s4 : ∑ i ∈ S.filter (fun i => p i = 4), ((2 : ℤ) ^ (5 - p i) - 1) = (c4 : ℤ) := by
            trans ∑ _i ∈ S.filter (fun i => p i = 4), (1 : ℤ)
            · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
            · simp [c4]
          have s5 : ∑ i ∈ S.filter (fun i => p i = 5), ((2 : ℤ) ^ (5 - p i) - 1) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
          rw [s1, s2, s3, s4, s5]; ring
        have hq12 : q = 1 ∨ q = 2 := by omega
        have h32 : (2 : ℤ) ^ 5 = 32 := by norm_num
        rw [h32, hsum1] at hE1; rw [hsum2] at hE2_div
        rcases hq12 with rfl | rfl <;> (norm_num at hE1 hE2_div; omega)

/-- Uniform pure-arithmetic local rigidity for all 1 ≤ m ≤ 5 and all 1 ≤ k. -/
theorem local_rigidity_m_le_five_arith {α : Type*} [DecidableEq α]
    {S : Finset α} {m k q : ℕ} {p : α → ℕ}
    (hm1 : 1 ≤ m) (hm5 : m ≤ 5) (hk1 : 1 ≤ k) (hScard : S.card = m + 1)
    (hp : ∀ i ∈ S, 1 ≤ p i ∧ p i ≤ m + k - 1)
    (hq : 1 ≤ q ∧ q ≤ m + k)
    (hE1 : (2 : ℤ) ^ (m + 1) + ∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) = (2 : ℤ) ^ q)
    (hE2 : (2 : ℤ) ^ k + ∑ i ∈ S, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) =
      (2 : ℤ) ^ (m + k + 1 - q)) :
    (q = m + 1 ∧ ∀ i ∈ S, p i = m) ∨
    (q = m - 1 ∧ (∀ i ∈ S, p i = m ∨ p i = m - 1) ∧
      (S.filter (fun i => p i = m - 1)).card = 3) := by
  let w : α → ℤ := fun i =>
    (2 : ℤ) ^ (k + 1 + p i) + (2 : ℤ) ^ (2 * m + k - p i) - 3 * (2 : ℤ) ^ (m + k)
  have hw_nonneg : ∀ i ∈ S, 0 ≤ w i := by
    intro i hi
    have hpi := hp i hi
    have := weight_nonneg (m := m) (k := k) (p := p i) hm1 (by omega)
    dsimp only [w]; linarith
  have hsum_w : ∑ i ∈ S, w i =
      (2 : ℤ) ^ (k + 1 + q) + (2 : ℤ) ^ (2 * m + k + 1 - q) - 5 * (2 : ℤ) ^ (m + k) := by
    have hcomb : (2 : ℤ) ^ (k + 1) * (∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m)) +
        (2 : ℤ) ^ m * (∑ i ∈ S, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k)) =
        ∑ i ∈ S, w i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpi := hp i hi
      dsimp only [w]
      have e1 : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (p i) = (2 : ℤ) ^ (k + 1 + p i) := by rw [← pow_add]
      have e2 : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m + k) := by
        rw [← pow_add]; have : k + 1 + m = m + k + 1 := by omega
        rw [this, pow_succ]; ring
      have e3 : (2 : ℤ) ^ m * (2 : ℤ) ^ (m + k - p i) = (2 : ℤ) ^ (2 * m + k - p i) := by
        rw [← pow_add]; congr 1; omega
      have e4 : (2 : ℤ) ^ m * (2 : ℤ) ^ k = (2 : ℤ) ^ (m + k) := by rw [← pow_add]
      linarith
    have h1 : ∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) = (2 : ℤ) ^ q - (2 : ℤ) ^ (m + 1) := by linarith
    have h2 : ∑ i ∈ S, ((2 : ℤ) ^ (m + k - p i) - (2 : ℤ) ^ k) =
        (2 : ℤ) ^ (m + k + 1 - q) - (2 : ℤ) ^ k := by linarith
    rw [← hcomb, h1, h2]
    have e1 : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ q = (2 : ℤ) ^ (k + 1 + q) := by rw [← pow_add]
    have e2 : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (m + 1) = 4 * (2 : ℤ) ^ (m + k) := by
      rw [← pow_add]; have : k + 1 + (m + 1) = m + k + 2 := by omega
      rw [this, pow_two_add_const]; norm_num
    have e3 : (2 : ℤ) ^ m * (2 : ℤ) ^ (m + k + 1 - q) = (2 : ℤ) ^ (2 * m + k + 1 - q) := by
      rw [← pow_add]; congr 1; omega
    have e4 : (2 : ℤ) ^ m * (2 : ℤ) ^ k = (2 : ℤ) ^ (m + k) := by rw [← pow_add]
    linarith
  by_cases hqm1 : q = m + 1
  · left
    refine ⟨hqm1, ?_⟩
    have hsum0 : ∑ i ∈ S, w i = 0 := by
      rw [hsum_w, hqm1]
      have e1 : k + 1 + (m + 1) = m + k + 2 := by omega
      have e2 : 2 * m + k + 1 - (m + 1) = m + k := by omega
      rw [e1, e2, pow_two_add_const]; ring
    have hall : ∀ i ∈ S, p i = m ∨ p i = m - 1 := by
      intro i hi
      have hwi : w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw_nonneg).mp hsum0 i hi
      have hpi := hp i hi
      exact (weight_eq_zero_iff (k := k) hm1 (by omega)).mp (by dsimp only [w] at hwi; linarith)
    have hsum_neg : ∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) = 0 := by rw [hqm1] at hE1; linarith
    have hle0 : ∀ i ∈ S, (2 : ℤ) ^ (p i) - (2 : ℤ) ^ m ≤ 0 := by
      intro i hi
      rcases hall i hi with h | h
      · rw [h]; norm_num
      · rw [h]; have : (2 : ℤ) ^ (m - 1) ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    intro i hi
    have h0 : (2 : ℤ) ^ (p i) - (2 : ℤ) ^ m = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (f := fun j => -((2 : ℤ) ^ (p j) - (2 : ℤ) ^ m))
        (fun j hj => by linarith [hle0 j hj])).mp (by rw [Finset.sum_neg_distrib, hsum_neg]; ring) i hi
      linarith
    rcases hall i hi with h | h
    · exact h
    · rw [h] at h0
      have hm_eq : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      linarith [pow_two_int_pos (m - 1)]
  by_cases hqm : q = m
  · exfalso
    have hnn : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw_nonneg
    rw [hsum_w, hqm] at hnn
    have e1 : k + 1 + m = m + k + 1 := by omega
    have e2 : 2 * m + k + 1 - m = m + k + 1 := by omega
    rw [e1, e2, pow_succ] at hnn
    linarith [pow_two_int_pos (m + k)]
  by_cases hqmm1 : q = m - 1
  · right
    have hsum0 : ∑ i ∈ S, w i = 0 := by
      rw [hsum_w, hqmm1]
      have e1 : k + 1 + (m - 1) = m + k := by omega
      have e2 : 2 * m + k + 1 - (m - 1) = m + k + 2 := by omega
      rw [e1, e2, pow_two_add_const]; ring
    have hall : ∀ i ∈ S, p i = m ∨ p i = m - 1 := by
      intro i hi
      have hwi : w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw_nonneg).mp hsum0 i hi
      have hpi := hp i hi
      exact (weight_eq_zero_iff (k := k) hm1 (by omega)).mp (by dsimp only [w] at hwi; linarith)
    refine ⟨hqmm1, hall, ?_⟩
    have hsum_val : ∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m) =
        -((S.filter (fun i => p i = m - 1)).card : ℤ) * (2 : ℤ) ^ (m - 1) := by
      have hm_eq : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      calc ∑ i ∈ S, ((2 : ℤ) ^ (p i) - (2 : ℤ) ^ m)
          = ∑ i ∈ S, if p i = m - 1 then -((2 : ℤ) ^ (m - 1)) else 0 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rcases hall i hi with h | h
            · simp [h]; omega
            · simp [h, hm_eq]; ring
        _ = ∑ _i ∈ S.filter (fun i => p i = m - 1), -((2 : ℤ) ^ (m - 1)) := by
            rw [← Finset.sum_filter]
        _ = -((S.filter (fun i => p i = m - 1)).card : ℤ) * (2 : ℤ) ^ (m - 1) := by
            simp
    rw [hqmm1, hsum_val] at hE1
    have hpow : (2 : ℤ) ^ (m + 1) = 4 * (2 : ℤ) ^ (m - 1) := by
      have : m + 1 = (m - 1) + 2 := by omega
      rw [this, pow_two_add_const]; norm_num
    rw [hpow] at hE1
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
    have hcard_int : ((S.filter (fun i => p i = m - 1)).card : ℤ) = 3 := by nlinarith
    exact_mod_cast hcard_int
  by_cases hq2 : q = m + 2 ∨ (2 ≤ m ∧ q = m - 2)
  · exfalso
    have h2sum : 2 * ∑ i ∈ S, w i = 7 * (2 : ℤ) ^ (m + k) := by
      rw [hsum_w]
      rcases hq2 with h | ⟨hm2, h⟩ <;> rw [h]
      · have e1 : k + 1 + (m + 2) = m + k + 3 := by omega
        have e2 : 2 * m + k + 1 - (m + 2) + 1 = m + k := by omega
        have h3 : 2 * (2 : ℤ) ^ (2 * m + k + 1 - (m + 2)) = (2 : ℤ) ^ (m + k) := by
          rw [← pow_succ', e2]
        have h4 : (2 : ℤ) ^ (k + 1 + (m + 2)) = 8 * (2 : ℤ) ^ (m + k) := by
          rw [e1, pow_two_add_const]; norm_num
        linarith
      · have e1 : k + 1 + (m - 2) + 1 = m + k := by omega
        have e2 : 2 * m + k + 1 - (m - 2) = m + k + 3 := by omega
        have h3 : 2 * (2 : ℤ) ^ (k + 1 + (m - 2)) = (2 : ℤ) ^ (m + k) := by
          rw [← pow_succ', e1]
        have h4 : (2 : ℤ) ^ (2 * m + k + 1 - (m - 2)) = 8 * (2 : ℤ) ^ (m + k) := by
          rw [e2, pow_two_add_const]; norm_num
        linarith
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (m + k) := by positivity
    have hno8 : ∀ i ∈ S, 2 * w i = 0 ∨ 2 * w i = 3 * (2 : ℤ) ^ (m + k) := by
      intro i hi
      have hpi := hp i hi
      rcases two_mul_weight_cases (m := m) (k := k) (p := p i) hm1 (by omega) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hle : w i ≤ ∑ j ∈ S, w j := Finset.single_le_sum hw_nonneg hi
        linarith
    have hdiv3 : ∑ i ∈ S, (2 * w i) =
        ((S.filter (fun i => 2 * w i = 3 * (2 : ℤ) ^ (m + k))).card : ℤ) *
        (3 * (2 : ℤ) ^ (m + k)) := by
      calc ∑ i ∈ S, (2 * w i)
          = ∑ i ∈ S, if 2 * w i = 3 * (2 : ℤ) ^ (m + k) then 3 * (2 : ℤ) ^ (m + k) else 0 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rcases hno8 i hi with h | h
            · simp [h]
            · simp [h]
        _ = ((S.filter (fun i => 2 * w i = 3 * (2 : ℤ) ^ (m + k))).card : ℤ) *
            (3 * (2 : ℤ) ^ (m + k)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum, h2sum] at hdiv3
    have h3c : 7 = ((S.filter (fun i => 2 * w i = 3 * (2 : ℤ) ^ (m + k))).card : ℤ) * 3 := by
      nlinarith
    omega
  · exfalso
    by_cases hq_hi : m + 3 ≤ q
    · exact local_rigidity_no_q_ge_m3 hm1 hm5 hk1 hScard hq.2 hq_hi hE1 hE2
    · exact local_rigidity_no_q_le_m3 hm5 hk1 hScard hp hq.1 (by omega) hE1 hE2

/-- Geometric wrapper: for any 1 ≤ m ≤ 5, 1 ≤ k with a = m + k, if every a-set R with
(R ∩ Aᶜ).card = k - 1 has u R = 0 ∧ v R = 0, then every a-set T with (T ∩ A).card = m
and (T ∩ Aᶜ).card = k satisfies (u T = 0 ∧ v T = 0) ∨ (u T = -2^(m - 1) ∧ v T = 2^k). -/
theorem uv_dichotomy_of_prev_zero (a m k : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ)
    (ha : a = m + k) (hm1 : 1 ≤ m) (hm5 : m ≤ 5) (hk1 : 1 ≤ k) (hA : A.card = a)
    (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = k - 1 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTm : (T ∩ A).card = m) (hTk : (T ∩ Aᶜ).card = k) :
    (u T = 0 ∧ v T = 0) ∨ (u T = -((2 : ℤ) ^ (m - 1)) ∧ v T = (2 : ℤ) ^ k) := by
  have hdiff_pos : 0 < (A \ T).card := by
    have hcard : (A \ (T ∩ A)).card + (T ∩ A).card = A.card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
    have heq : A \ T = A \ (T ∩ A) := by ext z; simp
    rw [heq]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
  have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
  have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
  let X := insert x T
  have hXcard : X.card = a + 1 := by rw [Finset.card_insert_of_notMem hxT, hT]
  have hXA : X ∩ A = insert x (T ∩ A) := by
    ext z; simp only [X, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hzT, hzA⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hzT, hzA⟩
    · rintro (rfl | ⟨hzT, hzA⟩)
      · exact ⟨Or.inl rfl, hxA⟩
      · exact ⟨Or.inr hzT, hzA⟩
  have hXAc : X ∩ Aᶜ = T ∩ Aᶜ := by
    ext z; simp only [X, Finset.mem_inter, Finset.mem_insert, Finset.mem_compl]
    constructor
    · rintro ⟨rfl | hzT, hzA⟩
      · exact absurd hxA hzA
      · exact ⟨hzT, hzA⟩
    · rintro ⟨hzT, hzA⟩
      exact ⟨Or.inr hzT, hzA⟩
  have hXAc_card : (X ∩ Aᶜ).card = k := by rw [hXAc, hTk]
  have hXA_card : (X ∩ A).card = m + 1 := by
    rw [hXA, Finset.card_insert_of_notMem (fun h => hxT (Finset.mem_inter.mp h).1), hTm]
  let S := (X.powersetCard a).filter (fun R => (R ∩ Aᶜ).card = k)
  have hT_mem_S : T ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_insert x T, hT⟩, hTk⟩
  have hS_sum_u : ∑ R ∈ X.powersetCard a, u R = ∑ R ∈ S, u R := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun R hR hnot => ?_
    simp only [S, Finset.mem_filter, hR, true_and] at hnot
    have ⟨hRX, hRcard⟩ := Finset.mem_powersetCard.mp hR
    have hRA_le : (R ∩ A).card ≤ m + 1 := by
      rw [← hXA_card]; exact Finset.card_le_card (Finset.inter_subset_inter_right hRX)
    have hRAc_le : (R ∩ Aᶜ).card ≤ k := by
      rw [← hXAc_card]; exact Finset.card_le_card (Finset.inter_subset_inter_right hRX)
    have hsum := card_inter_add_compl a A R
    have hRAc_eq : (R ∩ Aᶜ).card = k - 1 := by omega
    exact (hprev R hRcard hRAc_eq).1
  have hS_sum_v : ∑ R ∈ X.powersetCard a, v R = ∑ R ∈ S, v R := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun R hR hnot => ?_
    simp only [S, Finset.mem_filter, hR, true_and] at hnot
    have ⟨hRX, hRcard⟩ := Finset.mem_powersetCard.mp hR
    have hRA_le : (R ∩ A).card ≤ m + 1 := by
      rw [← hXA_card]; exact Finset.card_le_card (Finset.inter_subset_inter_right hRX)
    have hRAc_le : (R ∩ Aᶜ).card ≤ k := by
      rw [← hXAc_card]; exact Finset.card_le_card (Finset.inter_subset_inter_right hRX)
    have hsum := card_inter_add_compl a A R
    have hRAc_eq : (R ∩ Aᶜ).card = k - 1 := by omega
    exact (hprev R hRcard hRAc_eq).2
  have hS_eq_img : S = (X ∩ A).image (fun z => X.erase z) := by
    ext R
    simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hRX, hRcard⟩, hRAc⟩
      have hdiff : (X \ R).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hRX
        omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff
      have hzX : z ∈ X := (Finset.mem_sdiff.mp (by rw [hz]; exact Finset.mem_singleton_self z)).1
      have hzR : z ∉ R := (Finset.mem_sdiff.mp (by rw [hz]; exact Finset.mem_singleton_self z)).2
      have hReq : X.erase z = R := by
        ext w
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hwz, hwX⟩
          by_contra hwR
          have : w ∈ X \ R := Finset.mem_sdiff.mpr ⟨hwX, hwR⟩
          rw [hz, Finset.mem_singleton] at this
          exact hwz this
        · intro hwR
          exact ⟨fun h => hzR (h ▸ hwR), hRX hwR⟩
      have hzA : z ∈ A := by
        by_contra hzAc
        have hz_in : z ∈ X ∩ Aᶜ := Finset.mem_inter.mpr ⟨hzX, Finset.mem_compl.mpr hzAc⟩
        have hsub : R ∩ Aᶜ ⊆ (X ∩ Aᶜ).erase z := by
          intro w hw
          have ⟨hwR, hwAc⟩ := Finset.mem_inter.mp hw
          exact Finset.mem_erase.mpr ⟨fun h => hzR (h ▸ hwR), Finset.mem_inter.mpr ⟨hRX hwR, hwAc⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hz_in, hXAc_card, hRAc] at hle
        omega
      exact ⟨z, Finset.mem_inter.mpr ⟨hzX, hzA⟩, hReq⟩
    · rintro ⟨z, hz, rfl⟩
      have ⟨hzX, hzA⟩ := Finset.mem_inter.mp hz
      refine ⟨⟨Finset.erase_subset z X, ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hzX, hXcard]; omega
      · have heq : (X.erase z) ∩ Aᶜ = X ∩ Aᶜ := by
          ext w; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_compl]
          constructor
          · rintro ⟨⟨_, hwX⟩, hwA⟩; exact ⟨hwX, hwA⟩
          · rintro ⟨hwX, hwA⟩; exact ⟨⟨fun h => hwA (h ▸ hzA), hwX⟩, hwA⟩
        rw [heq, hXAc_card]
  have hS_card : S.card = m + 1 := by
    rw [hS_eq_img, Finset.card_image_of_injOn]
    · exact hXA_card
    · intro z₁ hz₁ z₂ hz₂ heq
      have hz₁X := (Finset.mem_inter.mp hz₁).1
      by_contra hne
      have : z₁ ∈ X.erase z₂ := Finset.mem_erase.mpr ⟨hne, hz₁X⟩
      dsimp only at heq; rw [← heq] at this
      exact (Finset.mem_erase.mp this).1 rfl
  have hR_pow : ∀ R ∈ S, ∃ pR : ℕ, 1 ≤ pR ∧ pR ≤ m + k - 1 ∧
      u R = (2 : ℤ) ^ pR - (2 : ℤ) ^ m ∧ v R = (2 : ℤ) ^ (m + k - pR) - (2 : ℤ) ^ k := by
    intro R hR
    have hRcard' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
    have hRAc := (Finset.mem_filter.mp hR).2
    have hsum := card_inter_add_compl a A R
    have hRA : (R ∩ A).card = m := by omega
    obtain ⟨hFR, hGR, hmulR, hF1R, hG1R⟩ := hV R
    have hpsR : R.powersetCard a = {R} := by convert Finset.powersetCard_self R; exact hRcard'.symm
    have hF_eq : F a A u R = (2 : ℤ) ^ m + u R := by simp [F, hRA, hpsR]
    have hG_eq : G a A v R = (2 : ℤ) ^ k + v R := by simp [G, hRAc, hpsR]
    rw [hRcard'] at hmulR
    obtain ⟨pR, hpR_le, hFp, hGp⟩ := int_pow_two_of_mul_eq_pow_two hFR hGR hmulR
    have hFne1 : F a A u R ≠ 1 := by
      intro h1
      have hsub := hF1R.mp h1
      have h0 : (R ∩ A).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact (Finset.mem_compl.mp (hsub (Finset.mem_inter.mp hz).1)) (Finset.mem_inter.mp hz).2
      omega
    have hGne1 : G a A v R ≠ 1 := by
      intro h1
      have hsub := hG1R.mp h1
      have h0 : (R ∩ Aᶜ).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp hz).2) (hsub (Finset.mem_inter.mp hz).1)
      omega
    have hpR_ge1 : 1 ≤ pR := by
      by_contra h0; have : pR = 0 := by omega
      rw [this, pow_zero] at hFp; exact hFne1 hFp
    have hpR_lt : pR ≤ m + k - 1 := by
      by_contra h0; have : a - pR = 0 := by omega
      rw [this, pow_zero] at hGp; exact hGne1 hGp
    exact ⟨pR, hpR_ge1, hpR_lt, by linarith, by rw [← ha]; linarith⟩
  choose p hp_spec using hR_pow
  obtain ⟨hFX, hGX, hmulX, hF1X, hG1X⟩ := hV X
  rw [hXcard] at hmulX
  obtain ⟨q, hq_le, hFq, hGq⟩ := int_pow_two_of_mul_eq_pow_two hFX hGX hmulX
  have hFXne1 : F a A u X ≠ 1 := by
    intro h1
    have hsub := hF1X.mp h1
    have h0 : (X ∩ A).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact (Finset.mem_compl.mp (hsub (Finset.mem_inter.mp hz).1)) (Finset.mem_inter.mp hz).2
    omega
  have hGXne1 : G a A v X ≠ 1 := by
    intro h1
    have hsub := hG1X.mp h1
    have h0 : (X ∩ Aᶜ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hz).2) (hsub (Finset.mem_inter.mp hz).1)
    omega
  have hq_ge1 : 1 ≤ q := by
    by_contra h0; have : q = 0 := by omega
    rw [this, pow_zero] at hFq; exact hFXne1 hFq
  have hq_lt : q ≤ m + k := by
    by_contra h0; have : a + 1 - q = 0 := by omega
    rw [this, pow_zero] at hGq; exact hGXne1 hGq
  let pFun : Finset (Fin (2 * a)) → ℕ := fun R => if h : R ∈ S then p R h else m
  have hpFun_spec : ∀ R ∈ S, 1 ≤ pFun R ∧ pFun R ≤ m + k - 1 := by
    intro R hR; simp [pFun, hR]; exact ⟨(hp_spec R hR).1, (hp_spec R hR).2.1⟩
  have hE1 : (2 : ℤ) ^ (m + 1) + ∑ R ∈ S, ((2 : ℤ) ^ (pFun R) - (2 : ℤ) ^ m) = (2 : ℤ) ^ q := by
    have hsum_eq : ∑ R ∈ S, ((2 : ℤ) ^ (pFun R) - (2 : ℤ) ^ m) = ∑ R ∈ S, u R := by
      refine Finset.sum_congr rfl fun R hR => ?_
      simp [pFun, hR]; exact (hp_spec R hR).2.2.1.symm
    rw [hsum_eq, ← hS_sum_u]
    simpa [F, hXA_card] using hFq
  have hE2 : (2 : ℤ) ^ k + ∑ R ∈ S, ((2 : ℤ) ^ (m + k - pFun R) - (2 : ℤ) ^ k) =
      (2 : ℤ) ^ (m + k + 1 - q) := by
    have hsum_eq : ∑ R ∈ S, ((2 : ℤ) ^ (m + k - pFun R) - (2 : ℤ) ^ k) = ∑ R ∈ S, v R := by
      refine Finset.sum_congr rfl fun R hR => ?_
      simp [pFun, hR]; exact (hp_spec R hR).2.2.2.symm
    rw [hsum_eq, ← hS_sum_v, ← ha]
    simpa [G, hXAc_card] using hGq
  have hrig := local_rigidity_m_le_five_arith hm1 hm5 hk1 hS_card hpFun_spec ⟨hq_ge1, hq_lt⟩ hE1 hE2
  have hT_uv := hp_spec T hT_mem_S
  have hT_p : pFun T = p T hT_mem_S := by simp [pFun, hT_mem_S]
  rcases hrig with ⟨_, hall⟩ | ⟨_, hall, _⟩
  · left
    have hpT : p T hT_mem_S = m := by rw [← hT_p]; exact hall T hT_mem_S
    rw [hT_uv.2.2.1, hT_uv.2.2.2, hpT, Nat.add_sub_cancel_left]
    exact ⟨by ring, by ring⟩
  · rcases hall T hT_mem_S with h | h
    · left
      have hpT : p T hT_mem_S = m := by rw [← hT_p]; exact h
      rw [hT_uv.2.2.1, hT_uv.2.2.2, hpT, Nat.add_sub_cancel_left]
      exact ⟨by ring, by ring⟩
    · right
      have hpT : p T hT_mem_S = m - 1 := by rw [← hT_p]; exact h
      rw [hT_uv.2.2.1, hT_uv.2.2.2, hpT]
      have hm_eq : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have hk_eq : m + k - (m - 1) = k + 1 := by omega
      rw [hk_eq, pow_succ]
      exact ⟨by linarith, by ring⟩

/-- Global + double-counting vanishing for k = 3 at a = 7 and a = 8:
on Z = A ∪ B (|B| = 3), M ∈ {0, 15}; on W_x = (A.erase x) ∪ B, m_x ∈ {0, 7};
double-counting gives 3 * M = ∑ m_x, so 7 ∣ 3 * M, forcing M = 0. -/
theorem uv_eq_zero_of_k_eq_three_a7_a8 (a : ℕ) (ha78 : a = 7 ∨ a = 8)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v)
    (hk1 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTk : (T ∩ Aᶜ).card = 3) :
    u T = 0 ∧ v T = 0 := by
  have hA0 : u A = 0 ∧ v A = 0 := u_v_A_eq_zero a A u v hA hV
  have hdich : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = 3 →
      (u R = 0 ∧ v R = 0) ∨ (u R = -((2 : ℤ) ^ (a - 4)) ∧ v R = 8) := by
    intro R hR hRk
    have hsum := card_inter_add_compl a A R
    have hRm : (R ∩ A).card = a - 3 := by omega
    have h := uv_dichotomy_of_prev_zero a (a - 3) 3 A u v (by omega) (by omega) (by omega)
      (by omega) hA hV hk2 R hR hRm hRk
    have heq : a - 3 - 1 = a - 4 := by omega
    rw [heq] at h
    norm_num at h
    exact h
  let B := T ∩ Aᶜ
  have hBcard : B.card = 3 := hTk
  have hBsub : B ⊆ Aᶜ := Finset.inter_subset_right
  have hdisjAB : Disjoint A B := Disjoint.mono_right hBsub disjoint_compl_right
  let Z := A ∪ B
  have hZcard : Z.card = a + 3 := by rw [Finset.card_union_of_disjoint hdisjAB, hA, hBcard]
  have hZA : Z ∩ A = A := by
    ext z; simp only [Z, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨_, hzA⟩ => hzA, fun hzA => ⟨Or.inl hzA, hzA⟩⟩
  have hZAc : Z ∩ Aᶜ = B := by
    ext z; simp only [Z, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
    constructor
    · rintro ⟨hzA | hzB, hnot⟩
      · exact absurd hzA hnot
      · exact hzB
    · intro hzB; exact ⟨Or.inr hzB, Finset.mem_compl.mp (hBsub hzB)⟩
  have hlow_zero : ∀ R : Finset (Fin (2 * a)), R ⊆ Z → R.card = a → (R ∩ Aᶜ).card ≠ 3 →
      u R = 0 ∧ v R = 0 := by
    intro R hRZ hRcard hne3
    have hle3 : (R ∩ Aᶜ).card ≤ 3 := by
      have : R ∩ Aᶜ ⊆ B := by rw [← hZAc]; exact Finset.inter_subset_inter_right hRZ
      exact (Finset.card_le_card this).trans hBcard.le
    have hcases : (R ∩ Aᶜ).card = 0 ∨ (R ∩ Aᶜ).card = 1 ∨ (R ∩ Aᶜ).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hsubA : R ⊆ A := by
        intro z hz; by_contra hzA
        have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
        have := Finset.card_pos.mpr ⟨z, this⟩; omega
      have hReq : R = A := Finset.eq_of_subset_of_card_le hsubA (by omega)
      rw [hReq]; exact hA0
    · exact hk1 R hRcard h1
    · exact hk2 R hRcard h2
  let Act := (Z.powersetCard a).filter (fun R => (R ∩ Aᶜ).card = 3 ∧ v R = 8)
  have hsum_Z_u : ∑ R ∈ Z.powersetCard a, u R = -(Act.card : ℤ) * (2 : ℤ) ^ (a - 4) := by
    calc ∑ R ∈ Z.powersetCard a, u R
        = ∑ R ∈ Z.powersetCard a, if (R ∩ Aᶜ).card = 3 ∧ v R = 8 then -((2 : ℤ) ^ (a - 4)) else 0 := by
          refine Finset.sum_congr rfl fun R hR => ?_
          have ⟨hRZ, hRcard⟩ := Finset.mem_powersetCard.mp hR
          by_cases h3 : (R ∩ Aᶜ).card = 3
          · rcases hdich R hRcard h3 with ⟨hu0, hv0⟩ | ⟨hu, hv⟩
            · simp [h3, hv0, hu0]
            · simp [h3, hv, hu]
          · simp [h3, (hlow_zero R hRZ hRcard h3).1]
      _ = ∑ _R ∈ Act, -((2 : ℤ) ^ (a - 4)) := by rw [← Finset.sum_filter]
      _ = -(Act.card : ℤ) * (2 : ℤ) ^ (a - 4) := by simp
  have hsum_Z_v : ∑ R ∈ Z.powersetCard a, v R = (Act.card : ℤ) * 8 := by
    calc ∑ R ∈ Z.powersetCard a, v R
        = ∑ R ∈ Z.powersetCard a, if (R ∩ Aᶜ).card = 3 ∧ v R = 8 then (8 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun R hR => ?_
          have ⟨hRZ, hRcard⟩ := Finset.mem_powersetCard.mp hR
          by_cases h3 : (R ∩ Aᶜ).card = 3
          · rcases hdich R hRcard h3 with ⟨_, hv0⟩ | ⟨_, hv⟩
            · simp [h3, hv0]
            · simp [h3, hv]
          · simp [h3, (hlow_zero R hRZ hRcard h3).2]
      _ = ∑ _R ∈ Act, (8 : ℤ) := by rw [← Finset.sum_filter]
      _ = (Act.card : ℤ) * 8 := by simp
  have hM_cases : Act.card = 0 ∨ Act.card = 15 := by
    obtain ⟨_, _, hmulZ, _, _⟩ := hV Z
    simp only [F, G, hZA, hZAc, hA, hBcard, hZcard, hsum_Z_u, hsum_Z_v] at hmulZ
    have hpowA : (2 : ℤ) ^ a = 16 * (2 : ℤ) ^ (a - 4) := by
      have : a = (a - 4) + 4 := by omega
      conv_lhs => rw [this, pow_two_add_const]
      norm_num
    have hpowZ : (2 : ℤ) ^ (a + 3) = 128 * (2 : ℤ) ^ (a - 4) := by
      have : a + 3 = (a - 4) + 7 := by omega
      conv_lhs => rw [this, pow_two_add_const]
      norm_num
    rw [hpowA, hpowZ] at hmulZ
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 4) := by positivity
    have hquad : (Act.card : ℤ) * (15 - (Act.card : ℤ)) = 0 := by nlinarith
    rcases mul_eq_zero.mp hquad with h | h
    · left; exact_mod_cast h
    · right; omega
  have hmx_cases : ∀ x ∈ A, (Act.filter (fun R => x ∉ R)).card = 0 ∨
      (Act.filter (fun R => x ∉ R)).card = 7 := by
    intro x hxA
    let W := (A.erase x) ∪ B
    have hdisjWB : Disjoint (A.erase x) B := Disjoint.mono_left (Finset.erase_subset x A) hdisjAB
    have hWcard : W.card = a + 2 := by
      rw [Finset.card_union_of_disjoint hdisjWB, Finset.card_erase_of_mem hxA, hA, hBcard]; omega
    have hWA : W ∩ A = A.erase x := by
      ext z; simp only [W, Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hzA⟩ | hzB, hzA'⟩
        · exact ⟨hne, hzA⟩
        · exact absurd hzA' (Finset.mem_compl.mp (hBsub hzB))
      · rintro ⟨hne, hzA⟩; exact ⟨Or.inl ⟨hne, hzA⟩, hzA⟩
    have hWAc : W ∩ Aᶜ = B := by
      ext z; simp only [W, Finset.mem_inter, Finset.mem_union, Finset.mem_erase, Finset.mem_compl]
      constructor
      · rintro ⟨⟨_, hzA⟩ | hzB, hnot⟩
        · exact absurd hzA hnot
        · exact hzB
      · intro hzB; exact ⟨Or.inr hzB, Finset.mem_compl.mp (hBsub hzB)⟩
    have hW_sub_Z : W ⊆ Z := Finset.union_subset_union_left (Finset.erase_subset x A)
    have hActW_eq : (W.powersetCard a).filter (fun R => (R ∩ Aᶜ).card = 3 ∧ v R = 8) =
        Act.filter (fun R => x ∉ R) := by
      ext R
      simp only [Act, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hRW, hRcard⟩, h3, hv⟩
        refine ⟨⟨⟨hRW.trans hW_sub_Z, hRcard⟩, h3, hv⟩, ?_⟩
        intro hxR
        have hxW := hRW hxR
        simp only [W, Finset.mem_union, Finset.mem_erase] at hxW
        rcases hxW with ⟨hne, _⟩ | hxB
        · exact hne rfl
        · exact (Finset.mem_compl.mp (hBsub hxB)) hxA
      · rintro ⟨⟨⟨hRZ, hRcard⟩, h3, hv⟩, hxR⟩
        refine ⟨⟨?_, hRcard⟩, h3, hv⟩
        intro z hzR
        have hzZ := hRZ hzR
        simp only [Z, W, Finset.mem_union, Finset.mem_erase] at hzZ ⊢
        rcases hzZ with hzA | hzB
        · exact Or.inl ⟨fun h => hxR (h ▸ hzR), hzA⟩
        · exact Or.inr hzB
    have hsum_W_u : ∑ R ∈ W.powersetCard a, u R =
        -((Act.filter (fun R => x ∉ R)).card : ℤ) * (2 : ℤ) ^ (a - 4) := by
      calc ∑ R ∈ W.powersetCard a, u R
          = ∑ R ∈ W.powersetCard a, if (R ∩ Aᶜ).card = 3 ∧ v R = 8 then -((2 : ℤ) ^ (a - 4)) else 0 := by
            refine Finset.sum_congr rfl fun R hR => ?_
            have ⟨hRW, hRcard⟩ := Finset.mem_powersetCard.mp hR
            by_cases h3 : (R ∩ Aᶜ).card = 3
            · rcases hdich R hRcard h3 with ⟨hu0, hv0⟩ | ⟨hu, hv⟩
              · simp [h3, hv0, hu0]
              · simp [h3, hv, hu]
            · simp [h3, (hlow_zero R (hRW.trans hW_sub_Z) hRcard h3).1]
        _ = ∑ _R ∈ (W.powersetCard a).filter (fun R => (R ∩ Aᶜ).card = 3 ∧ v R = 8),
            -((2 : ℤ) ^ (a - 4)) := by rw [← Finset.sum_filter]
        _ = -((Act.filter (fun R => x ∉ R)).card : ℤ) * (2 : ℤ) ^ (a - 4) := by
            rw [hActW_eq]; simp
    have hsum_W_v : ∑ R ∈ W.powersetCard a, v R =
        ((Act.filter (fun R => x ∉ R)).card : ℤ) * 8 := by
      calc ∑ R ∈ W.powersetCard a, v R
          = ∑ R ∈ W.powersetCard a, if (R ∩ Aᶜ).card = 3 ∧ v R = 8 then (8 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun R hR => ?_
            have ⟨hRW, hRcard⟩ := Finset.mem_powersetCard.mp hR
            by_cases h3 : (R ∩ Aᶜ).card = 3
            · rcases hdich R hRcard h3 with ⟨_, hv0⟩ | ⟨_, hv⟩
              · simp [h3, hv0]
              · simp [h3, hv]
            · simp [h3, (hlow_zero R (hRW.trans hW_sub_Z) hRcard h3).2]
        _ = ∑ _R ∈ (W.powersetCard a).filter (fun R => (R ∩ Aᶜ).card = 3 ∧ v R = 8), (8 : ℤ) := by
            rw [← Finset.sum_filter]
        _ = ((Act.filter (fun R => x ∉ R)).card : ℤ) * 8 := by
            rw [hActW_eq]; simp
    obtain ⟨_, _, hmulW, _, _⟩ := hV W
    simp only [F, G, hWA, hWAc, Finset.card_erase_of_mem hxA, hA, hBcard, hWcard,
      hsum_W_u, hsum_W_v] at hmulW
    have hpowA1 : (2 : ℤ) ^ (a - 1) = 8 * (2 : ℤ) ^ (a - 4) := by
      have : a - 1 = (a - 4) + 3 := by omega
      conv_lhs => rw [this, pow_two_add_const]
      norm_num
    have hpowW : (2 : ℤ) ^ (a + 2) = 64 * (2 : ℤ) ^ (a - 4) := by
      have : a + 2 = (a - 4) + 6 := by omega
      conv_lhs => rw [this, pow_two_add_const]
      norm_num
    rw [hpowA1, hpowW] at hmulW
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 4) := by positivity
    have hquad : ((Act.filter (fun R => x ∉ R)).card : ℤ) *
        (7 - ((Act.filter (fun R => x ∉ R)).card : ℤ)) = 0 := by nlinarith
    rcases mul_eq_zero.mp hquad with h | h
    · left; exact_mod_cast h
    · right; omega
  have hdc : 3 * Act.card = ∑ x ∈ A, (Act.filter (fun R => x ∉ R)).card := by
    calc 3 * Act.card
        = ∑ R ∈ Act, (A.filter (fun x => x ∉ R)).card := by
          trans ∑ _R ∈ Act, 3
          · simp [mul_comm]
          · refine Finset.sum_congr rfl fun R hR => ?_
            have hRcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
            have h3 := (Finset.mem_filter.mp hR).2.1
            have hsum := card_inter_add_compl a A R
            have hRA : (R ∩ A).card = a - 3 := by omega
            have heq : A.filter (fun x => x ∉ R) = A \ (R ∩ A) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; tauto
            have hadd := Finset.card_sdiff_add_card_eq_card (s := R ∩ A) (t := A) Finset.inter_subset_right
            rw [heq]; omega
      _ = ∑ R ∈ Act, ∑ x ∈ A, if x ∉ R then 1 else 0 := by
          refine Finset.sum_congr rfl fun R _ => by rw [Finset.card_filter]
      _ = ∑ x ∈ A, ∑ R ∈ Act, if x ∉ R then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ A, (Act.filter (fun R => x ∉ R)).card := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
  have h7dvd : 7 ∣ ∑ x ∈ A, (Act.filter (fun R => x ∉ R)).card := by
    refine Finset.dvd_sum fun x hx => ?_
    rcases hmx_cases x hx with h | h
    · rw [h]; exact dvd_zero 7
    · rw [h]
  rw [← hdc] at h7dvd
  have hAct0 : Act.card = 0 := by
    rcases hM_cases with h | h
    · exact h
    · rw [h] at h7dvd; norm_num at h7dvd
  have hT_sub_Z : T ⊆ Z := by
    intro z hzT
    by_cases hzA : z ∈ A
    · exact Finset.mem_union_left B hzA
    · exact Finset.mem_union_right A (Finset.mem_inter.mpr ⟨hzT, Finset.mem_compl.mpr hzA⟩)
  rcases hdich T hT hTk with h0 | ⟨_, hv8⟩
  · exact h0
  · exfalso
    have hT_in_Act : T ∈ Act :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hT_sub_Z, hT⟩, hTk, hv8⟩
    have : 0 < Act.card := Finset.card_pos.mpr ⟨T, hT_in_Act⟩
    omega

/-- Complete rigidity at a = 7 (given the uniform k = 1, 2 zero-edge theorems of brick 2ji). -/
theorem all_zero_of_a_eq_seven (A : Finset (Fin (2 * 7))) (u v : Finset (Fin (2 * 7)) → ℤ)
    (hA : A.card = 7) (hV : Valid 7 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (hk2' : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ A).card = 2 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 7))) (hT : T.card = 7) :
    u T = 0 ∧ v T = 0 := by
  have hsum := card_inter_add_compl 7 A T
  rw [hT] at hsum
  have hAc : Aᶜ.card = 7 := card_Ac 7 A hA
  have hV' : Valid 7 Aᶜ v u := valid_symm 7 A u v hV
  have hcases : (T ∩ Aᶜ).card = 0 ∨ (T ∩ Aᶜ).card = 1 ∨ (T ∩ Aᶜ).card = 2 ∨
      (T ∩ Aᶜ).card = 3 ∨ (T ∩ A).card = 3 ∨ (T ∩ A).card = 2 ∨
      (T ∩ A).card = 1 ∨ (T ∩ A).card = 0 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hsubA : T ⊆ A := by
      intro z hz; by_contra hzA
      have : z ∈ T ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
      have := Finset.card_pos.mpr ⟨z, this⟩; omega
    have hTeq : T = A := Finset.eq_of_subset_of_card_le hsubA (by omega)
    rw [hTeq]; exact u_v_A_eq_zero 7 A u v hA hV
  · exact hk1 T hT h1
  · exact hk2 T hT h2
  · exact uv_eq_zero_of_k_eq_three_a7_a8 7 (Or.inl rfl) A u v hA hV hk1 hk2 T hT h3
  · have hk1_s : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ Aᶜᶜ).card = 1 → v R = 0 ∧ u R = 0 := by
      intro R hR h1'; rw [compl_compl] at h1'; exact (hk1' R hR h1').symm
    have hk2_s : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ Aᶜᶜ).card = 2 → v R = 0 ∧ u R = 0 := by
      intro R hR h2'; rw [compl_compl] at h2'; exact (hk2' R hR h2').symm
    exact (uv_eq_zero_of_k_eq_three_a7_a8 7 (Or.inl rfl) Aᶜ v u hAc hV' hk1_s hk2_s T hT
      (by rw [compl_compl]; exact h4)).symm
  · exact hk2' T hT h5
  · exact hk1' T hT h6
  · have hsubAc : T ⊆ Aᶜ := by
      intro z hz; rw [Finset.mem_compl]; intro hzA
      have : z ∈ T ∩ A := Finset.mem_inter.mpr ⟨hz, hzA⟩
      have := Finset.card_pos.mpr ⟨z, this⟩; omega
    have hTeq : T = Aᶜ := Finset.eq_of_subset_of_card_le hsubAc (by omega)
    rw [hTeq]; exact (u_v_A_eq_zero 7 Aᶜ v u hAc hV').symm

theorem no_neg_u_of_a_eq_seven (A : Finset (Fin (2 * 7))) (u v : Finset (Fin (2 * 7)) → ℤ)
    (hA : A.card = 7) (hV : Valid 7 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (hk2' : ∀ R : Finset (Fin (2 * 7)), R.card = 7 → (R ∩ A).card = 2 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 7))) (hT : T.card = 7) (_hTnA : ¬ T ⊆ A) (hu : u T < 0) : False := by
  linarith [(all_zero_of_a_eq_seven A u v hA hV hk1 hk2 hk1' hk2' T hT).1]

/-- Complete rigidity at a = 8 (given the uniform k = 1, 2 zero-edge theorems of brick 2ji). -/
theorem all_zero_of_a_eq_eight (A : Finset (Fin (2 * 8))) (u v : Finset (Fin (2 * 8)) → ℤ)
    (hA : A.card = 8) (hV : Valid 8 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (hk2' : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ A).card = 2 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 8))) (hT : T.card = 8) :
    u T = 0 ∧ v T = 0 := by
  have hsum := card_inter_add_compl 8 A T
  rw [hT] at hsum
  have hAc : Aᶜ.card = 8 := card_Ac 8 A hA
  have hV' : Valid 8 Aᶜ v u := valid_symm 8 A u v hV
  have hk3 : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ Aᶜ).card = 3 → u R = 0 ∧ v R = 0 :=
    fun R hR h3 => uv_eq_zero_of_k_eq_three_a7_a8 8 (Or.inr rfl) A u v hA hV hk1 hk2 R hR h3
  have hk3' : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ A).card = 3 → u R = 0 ∧ v R = 0 := by
    intro R hR h3
    have hk1_s : ∀ S : Finset (Fin (2 * 8)), S.card = 8 → (S ∩ Aᶜᶜ).card = 1 → v S = 0 ∧ u S = 0 := by
      intro S hS h1'; rw [compl_compl] at h1'; exact (hk1' S hS h1').symm
    have hk2_s : ∀ S : Finset (Fin (2 * 8)), S.card = 8 → (S ∩ Aᶜᶜ).card = 2 → v S = 0 ∧ u S = 0 := by
      intro S hS h2'; rw [compl_compl] at h2'; exact (hk2' S hS h2').symm
    exact (uv_eq_zero_of_k_eq_three_a7_a8 8 (Or.inr rfl) Aᶜ v u hAc hV' hk1_s hk2_s R hR
      (by rw [compl_compl]; exact h3)).symm
  have hcases : (T ∩ Aᶜ).card = 0 ∨ (T ∩ Aᶜ).card = 1 ∨ (T ∩ Aᶜ).card = 2 ∨
      (T ∩ Aᶜ).card = 3 ∨ (T ∩ Aᶜ).card = 4 ∨ (T ∩ A).card = 3 ∨
      (T ∩ A).card = 2 ∨ (T ∩ A).card = 1 ∨ (T ∩ A).card = 0 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · have hsubA : T ⊆ A := by
      intro z hz; by_contra hzA
      have : z ∈ T ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
      have := Finset.card_pos.mpr ⟨z, this⟩; omega
    have hTeq : T = A := Finset.eq_of_subset_of_card_le hsubA (by omega)
    rw [hTeq]; exact u_v_A_eq_zero 8 A u v hA hV
  · exact hk1 T hT h1
  · exact hk2 T hT h2
  · exact hk3 T hT h3
  · have hTA4 : (T ∩ A).card = 4 := by omega
    have hd1 := uv_dichotomy_of_prev_zero 8 4 4 A u v rfl (by omega) (by omega) (by omega)
      hA hV hk3 T hT hTA4 h4
    have hk3_s : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ Aᶜᶜ).card = 3 → v R = 0 ∧ u R = 0 := by
      intro R hR h3'; rw [compl_compl] at h3'; exact (hk3' R hR h3').symm
    have hd2 := uv_dichotomy_of_prev_zero 8 4 4 Aᶜ v u rfl (by omega) (by omega) (by omega)
      hAc hV' hk3_s T hT h4 (by rw [compl_compl]; exact hTA4)
    rcases hd1 with h0 | ⟨_, hv_pos⟩
    · exact h0
    · rcases hd2 with ⟨hv0, hu0⟩ | ⟨hv_neg, _⟩
      · exact ⟨hu0, hv0⟩
      · norm_num at hv_pos hv_neg; linarith
  · exact hk3' T hT h5
  · exact hk2' T hT h6
  · exact hk1' T hT h7
  · have hsubAc : T ⊆ Aᶜ := by
      intro z hz; rw [Finset.mem_compl]; intro hzA
      have : z ∈ T ∩ A := Finset.mem_inter.mpr ⟨hz, hzA⟩
      have := Finset.card_pos.mpr ⟨z, this⟩; omega
    have hTeq : T = Aᶜ := Finset.eq_of_subset_of_card_le hsubAc (by omega)
    rw [hTeq]; exact (u_v_A_eq_zero 8 Aᶜ v u hAc hV').symm

theorem no_neg_u_of_a_eq_eight (A : Finset (Fin (2 * 8))) (u v : Finset (Fin (2 * 8)) → ℤ)
    (hA : A.card = 8) (hV : Valid 8 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (hk2' : ∀ R : Finset (Fin (2 * 8)), R.card = 8 → (R ∩ A).card = 2 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 8))) (hT : T.card = 8) (_hTnA : ¬ T ⊆ A) (hu : u T < 0) : False := by
  linarith [(all_zero_of_a_eq_eight A u v hA hV hk1 hk2 hk1' hk2' T hT).1]

end BalancedPolySevenEight

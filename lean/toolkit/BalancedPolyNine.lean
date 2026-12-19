import Mathlib

/-!
# Balanced multilinear factor rigidity at a = 9 (breaking the m = 6 single-step barrier)

Toolkit brick 2jk extending bricks 2ja (BalancedPolyFactor.lean), 2ji (BalancedPolyZeroEdge.lean),
and 2jj (BalancedPolySevenEight.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

In brick 2jj (BalancedPolySevenEight.lean), single-step local rigidity on an (m + 1)-element
family of (m, k)-sets stopped at m ≤ 5 because at m = 6 (7-subset S' ⊆ A) the local equation
admits the genuine nonzero solution r = 3 with d = [-1, -1, 1, 1, 1, 1, 2] (s_U = 384, s_V = -6)
alongside r = -1 (s_U = -96, s_V = 24).

This brick breaks the m = 6 barrier at a = 9 via two-step 7-to-8 subset averaging:
- local_m6_k3_on_seven: on any 7-subset S' ⊆ A at a = 9, k = 3 (with k = 1, 2 vanishing),
  either every 6-subset S ⊂ S' has u(S ∪ B) = v(S ∪ B) = 0, or (∑ u, ∑ v) ∈ {(-96, 24), (384, -6)}.
- uv_eq_zero_of_k_eq_three_a9: averaging over the eight 7-subsets of any 8-subset S'' ⊆ A
  (every 6-subset lies in exactly 2 seven-subsets) forces
    512 - 96 * c1 + 384 * c3 = 2 ^ (E + 1) and 16 + 24 * c1 - 6 * c3 = 2 ^ (12 - E)
  with 1 ≤ E ≤ 10, whose only integer solution is E = 8, c1 = 0, c3 = 0. Hence every
  (6, 3)-set has u T = 0 ∧ v T = 0.
- uv_eq_zero_of_k_eq_four_a9: at (m, k) = (5, 4) with k = 3 vanishing, local dichotomy on
  6-subsets gives u T ∈ {0, -16}, v T ∈ {0, 16}; counting on A ∪ B gives M ∈ {0, 31},
  counting on (A.erase x) ∪ B gives m_x ∈ {0, 15}, and double-counting gives 15 ∣ 4 * M,
  forcing M = 0.
- all_zero_of_a_eq_nine / no_neg_u_of_a_eq_nine: complete proof of row d3cc2a9dd8f7 at a = 9
  (taking the uniform k = 1, 2 vanishing theorems from brick 2ji BalancedPolyZeroEdge as hypotheses).

Created with AI assistance.
-/

namespace BalancedPolyNine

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

lemma powersetCard_eq_singleton_of_card {α : Type*} [DecidableEq α] {X : Finset α} {n : ℕ}
    (h : X.card = n) : X.powersetCard n = {X} := by
  ext R
  simp only [Finset.mem_powersetCard, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hcard⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · rintro rfl
    exact ⟨Finset.Subset.refl _, h⟩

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
  exact ⟨p, hp, by push_cast; rfl, by push_cast; rfl⟩

lemma FG_pow_two {a : ℕ} {A : Finset (Fin (2 * a))} {u v : Finset (Fin (2 * a)) → ℤ}
    (hV : Valid a A u v) (X : Finset (Fin (2 * a))) :
    ∃ p ≤ X.card, F a A u X = (2 : ℤ) ^ p ∧ G a A v X = (2 : ℤ) ^ (X.card - p) := by
  obtain ⟨hF, hG, hmul, _, _⟩ := hV X
  exact int_pow_two_of_mul_eq_pow_two hF hG hmul

lemma FG_pow_two_strict {a : ℕ} {A : Finset (Fin (2 * a))} {u v : Finset (Fin (2 * a)) → ℤ}
    (hV : Valid a A u v) (X : Finset (Fin (2 * a)))
    (hnA : ¬ X ⊆ A) (hnAc : ¬ X ⊆ Aᶜ) :
    ∃ p, 1 ≤ p ∧ p + 1 ≤ X.card ∧
      F a A u X = (2 : ℤ) ^ p ∧ G a A v X = (2 : ℤ) ^ (X.card - p) := by
  obtain ⟨p, hp, hF, hG⟩ := FG_pow_two hV X
  obtain ⟨_, _, _, hF1, hG1⟩ := hV X
  have hp0 : p ≠ 0 := by
    intro h0; subst h0; simp only [pow_zero] at hF; exact hnAc (hF1.mp hF)
  have hpX : p ≠ X.card := by
    intro hX; subst hX; simp only [Nat.sub_self, pow_zero] at hG; exact hnA (hG1.mp hG)
  exact ⟨p, by omega, by omega, hF, hG⟩

lemma u_v_A_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : u A = 0 ∧ v A = 0 := by
  obtain ⟨_, _, hmul, _, hG1⟩ := hV A
  have hGA : G a A v A = 1 := hG1.mpr (Finset.Subset.refl A)
  have hFA : F a A u A = (2 : ℤ) ^ a := by
    rw [hGA, mul_one, hA] at hmul; exact hmul
  have hpow : A.powersetCard a = {A} := powersetCard_eq_singleton_of_card hA
  have hFA' : F a A u A = (2 : ℤ) ^ a + u A := by
    simp [F, hpow, hA]
  have hGA' : G a A v A = 1 + v A := by
    have hdisj : A ∩ Aᶜ = ∅ := by ext z; simp
    simp [G, hpow, hdisj]
  constructor <;> linarith

/-- Every a-subset R of S ∪ B (with S ⊆ A, B ⊆ Aᶜ, |B| = k ≤ a) has |R ∩ Aᶜ| ≤ k,
    and equals k iff B ⊆ R, i.e., R = T ∪ B for a unique (a - k)-subset T ⊆ S. -/
lemma sum_powersetCard_union_eq_of_lt_zero {a k : ℕ} (hka : k ≤ a)
    {A : Finset (Fin (2 * a))} {f : Finset (Fin (2 * a)) → ℤ}
    (S B : Finset (Fin (2 * a))) (hSA : S ⊆ A) (hBAc : B ⊆ Aᶜ) (hBk : B.card = k)
    (hlt : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → f R = 0) :
    ∑ R ∈ (S ∪ B).powersetCard a, f R = ∑ T ∈ S.powersetCard (a - k), f (T ∪ B) := by
  have hdisj_SB : Disjoint S B := Disjoint.mono hSA hBAc disjoint_compl_right
  have h_only : ∑ R ∈ (S ∪ B).powersetCard a, f R =
      ∑ R ∈ ((S ∪ B).powersetCard a).filter (fun R => B ⊆ R), f R := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [Finset.mem_powersetCard] at hR
    by_cases hBR : B ⊆ R
    · simp [hBR]
    · simp only [hBR, ↓reduceIte]
      apply hlt R hR.2
      have hsub : R ∩ Aᶜ ⊆ B := by
        intro z hz
        rw [Finset.mem_inter, Finset.mem_compl] at hz
        rcases Finset.mem_union.mp (hR.1 hz.1) with hzS | hzB
        · exact absurd (hSA hzS) hz.2
        · exact hzB
      have hne : R ∩ Aᶜ ≠ B := by
        intro heq
        apply hBR
        rw [← heq]
        exact Finset.inter_subset_left
      have hssub : R ∩ Aᶜ ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      have hltc := Finset.card_lt_card hssub
      omega
  rw [h_only]
  symm
  refine Finset.sum_bij (fun T _ => T ∪ B) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    have hdisj_TB : Disjoint T B := Disjoint.mono hT.1 (Finset.Subset.refl B) hdisj_SB
    refine ⟨⟨Finset.union_subset_union_left hT.1, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj_TB, hT.2, hBk]
    omega
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_powersetCard] at hT₁ hT₂
    have hd1 : Disjoint T₁ B := Disjoint.mono hT₁.1 (Finset.Subset.refl B) hdisj_SB
    have hd2 : Disjoint T₂ B := Disjoint.mono hT₂.1 (Finset.Subset.refl B) hdisj_SB
    ext z
    constructor
    · intro hz
      have : z ∈ T₁ ∪ B := Finset.mem_union_left B hz
      rw [heq] at this
      rcases Finset.mem_union.mp this with h | h
      · exact h
      · exact absurd h (Finset.disjoint_left.mp hd1 hz)
    · intro hz
      have : z ∈ T₂ ∪ B := Finset.mem_union_left B hz
      rw [← heq] at this
      rcases Finset.mem_union.mp this with h | h
      · exact h
      · exact absurd h (Finset.disjoint_left.mp hd2 hz)
  · intro R hR
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
    refine ⟨R ∩ S, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, ?_⟩
      have hR_eq : R = (R ∩ S) ∪ B := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_union.mp (hR.1.1 hz) with hzS | hzB
          · exact Finset.mem_union_left B (Finset.mem_inter.mpr ⟨hz, hzS⟩)
          · exact Finset.mem_union_right _ hzB
        · intro hz
          rcases Finset.mem_union.mp hz with h | h
          · exact (Finset.mem_inter.mp h).1
          · exact hR.2 h
      have hdisj_RS_B : Disjoint (R ∩ S) B :=
        Disjoint.mono Finset.inter_subset_right (Finset.Subset.refl B) hdisj_SB
      have hcard : R.card = (R ∩ S).card + B.card := by
        conv_lhs => rw [hR_eq]
        exact Finset.card_union_of_disjoint hdisj_RS_B
      omega
    · ext z
      constructor
      · intro hz
        rcases Finset.mem_union.mp hz with h | h
        · exact (Finset.mem_inter.mp h).1
        · exact hR.2 h
      · intro hz
        rcases Finset.mem_union.mp (hR.1.1 hz) with hzS | hzB
        · exact Finset.mem_union_left B (Finset.mem_inter.mpr ⟨hz, hzS⟩)
        · exact Finset.mem_union_right _ hzB
  · intro T _; rfl

lemma union_inter_A {a : ℕ} {A S B : Finset (Fin (2 * a))} (hSA : S ⊆ A) (hBAc : B ⊆ Aᶜ) :
    (S ∪ B) ∩ A = S := by
  ext z; simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hS | hB, hA⟩
    · exact hS
    · exact absurd hA (Finset.mem_compl.mp (hBAc hB))
  · intro hS; exact ⟨Or.inl hS, hSA hS⟩

lemma union_inter_Ac {a : ℕ} {A S B : Finset (Fin (2 * a))} (hSA : S ⊆ A) (hBAc : B ⊆ Aᶜ) :
    (S ∪ B) ∩ Aᶜ = B := by
  ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
  constructor
  · rintro ⟨hS | hB, hnA⟩
    · exact absurd (hSA hS) hnA
    · exact hB
  · intro hB; exact ⟨Or.inr hB, Finset.mem_compl.mp (hBAc hB)⟩

/-- Decidable finite-count solver: checks that no list of counts summing to rem hits (tU, tV). -/
def noCountSol (tU tV : ℤ) : ℕ → List (ℤ × ℤ) → Bool
  | 0, [] => !(tU == 0 && tV == 0)
  | _ + 1, [] => true
  | rem, (du, dv) :: rest =>
    (List.range (rem + 1)).all fun c =>
      noCountSol (tU - (c : ℤ) * du) (tV - (c : ℤ) * dv) (rem - c) rest

def sumPair1 : List ℕ → List (ℤ × ℤ) → ℤ
  | c :: cs, (du, _) :: rest => (c : ℤ) * du + sumPair1 cs rest
  | _, _ => 0

def sumPair2 : List ℕ → List (ℤ × ℤ) → ℤ
  | c :: cs, (_, dv) :: rest => (c : ℤ) * dv + sumPair2 cs rest
  | _, _ => 0

lemma noCountSol_sound : ∀ (pairs : List (ℤ × ℤ)) (counts : List ℕ) (rem : ℕ) (tU tV : ℤ),
    noCountSol tU tV rem pairs = true →
    counts.length = pairs.length →
    counts.sum = rem →
    sumPair1 counts pairs = tU →
    sumPair2 counts pairs = tV →
    False
  | [], [], 0, tU, tV, hok, _, _, hU, hV => by
    simp only [sumPair1, sumPair2] at hU hV
    subst hU; subst hV
    simp [noCountSol] at hok
  | [], [], _ + 1, _, _, _, _, hsum, _, _ => by
    simp at hsum
  | [], _ :: _, _, _, _, _, hlen, _, _, _ => by
    simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _ => by
    simp at hlen
  | (du, dv) :: rest, c :: cs, rem, tU, tV, hok, hlen, hsum, hU, hV => by
    simp only [List.sum_cons, sumPair1, sumPair2] at hsum hV hU
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hc_le : c ≤ rem := by omega
    have hc_mem : c ∈ List.range (rem + 1) := List.mem_range.mpr (by omega)
    simp only [noCountSol, List.all_eq_true] at hok
    exact noCountSol_sound rest cs (rem - c) (tU - (c : ℤ) * du) (tV - (c : ℤ) * dv)
      (hok c hc_mem) hlen (by omega) (by linarith) (by linarith)

def m6k3Pairs : List (ℤ × ℤ) :=
  [(-62, 248), (-60, 120), (-56, 56), (-48, 24), (-32, 8), (0, 0), (64, -4), (192, -6)]

lemma m6k3_no_D1 : noCountSol (-126) 504 7 m6k3Pairs = true := by decide
lemma m6k3_no_D2 : noCountSol (-124) 248 7 m6k3Pairs = true := by decide
lemma m6k3_no_D3 : noCountSol (-120) 120 7 m6k3Pairs = true := by decide
lemma m6k3_no_D4 : noCountSol (-112) 56 7 m6k3Pairs = true := by decide
lemma m6k3_no_D6 : noCountSol (-64) 8 7 m6k3Pairs = true := by decide
lemma m6k3_no_D8 : noCountSol 128 (-4) 7 m6k3Pairs = true := by decide

/-- Pure integer trichotomy for a 7-element family at m = 6, k = 3 (a = 9). -/
lemma local_m6_k3_arith (d : Fin 7 → ℕ) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ 8)
    (D : ℕ) (hD1 : 1 ≤ D) (hD9 : D ≤ 9)
    (hF : (128 : ℤ) + ∑ i : Fin 7, ((2 : ℤ) ^ (d i) - 64) = (2 : ℤ) ^ D)
    (hG : (8 : ℤ) + ∑ i : Fin 7, ((2 : ℤ) ^ (9 - d i) - 8) = (2 : ℤ) ^ (10 - D)) :
    (D = 7 ∧ ∀ i, d i = 6) ∨ D = 5 ∨ D = 9 := by
  let cn : ℕ → ℕ := fun k => (Finset.univ.filter (fun i : Fin 7 => d i = k)).card
  have hsum_cn : cn 1 + cn 2 + cn 3 + cn 4 + cn 5 + cn 6 + cn 7 + cn 8 = 7 := by
    have hpart : ∀ i : Fin 7,
        (if d i = 1 then (1 : ℕ) else 0) + (if d i = 2 then 1 else 0) +
        (if d i = 3 then 1 else 0) + (if d i = 4 then 1 else 0) +
        (if d i = 5 then 1 else 0) + (if d i = 6 then 1 else 0) +
        (if d i = 7 then 1 else 0) + (if d i = 8 then 1 else 0) = 1 := by
      intro i; obtain ⟨h1, h8⟩ := hd i; interval_cases (d i) <;> rfl
    have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hpart i)
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at htot
    simpa [cn] using htot
  have hsum_u : ∑ i : Fin 7, ((2 : ℤ) ^ (d i) - 64) =
      (cn 1 : ℤ) * (-62) + (cn 2 : ℤ) * (-60) + (cn 3 : ℤ) * (-56) + (cn 4 : ℤ) * (-48) +
      (cn 5 : ℤ) * (-32) + (cn 6 : ℤ) * 0 + (cn 7 : ℤ) * 64 + (cn 8 : ℤ) * 192 := by
    have hterm : ∀ i : Fin 7, (2 : ℤ) ^ (d i) - 64 =
        (if d i = 1 then (1 : ℤ) else 0) * (-62) + (if d i = 2 then 1 else 0) * (-60) +
        (if d i = 3 then 1 else 0) * (-56) + (if d i = 4 then 1 else 0) * (-48) +
        (if d i = 5 then 1 else 0) * (-32) + (if d i = 6 then 1 else 0) * 0 +
        (if d i = 7 then 1 else 0) * 64 + (if d i = 8 then 1 else 0) * 192 := by
      intro i; obtain ⟨h1, h8⟩ := hd i; interval_cases (d i) <;> norm_num
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
    rfl
  have hsum_v : ∑ i : Fin 7, ((2 : ℤ) ^ (9 - d i) - 8) =
      (cn 1 : ℤ) * 248 + (cn 2 : ℤ) * 120 + (cn 3 : ℤ) * 56 + (cn 4 : ℤ) * 24 +
      (cn 5 : ℤ) * 8 + (cn 6 : ℤ) * 0 + (cn 7 : ℤ) * (-4) + (cn 8 : ℤ) * (-6) := by
    have hterm : ∀ i : Fin 7, (2 : ℤ) ^ (9 - d i) - 8 =
        (if d i = 1 then (1 : ℤ) else 0) * 248 + (if d i = 2 then 1 else 0) * 120 +
        (if d i = 3 then 1 else 0) * 56 + (if d i = 4 then 1 else 0) * 24 +
        (if d i = 5 then 1 else 0) * 8 + (if d i = 6 then 1 else 0) * 0 +
        (if d i = 7 then 1 else 0) * (-4) + (if d i = 8 then 1 else 0) * (-6) := by
      intro i; obtain ⟨h1, h8⟩ := hd i; interval_cases (d i) <;> norm_num
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
    rfl
  set SU : ℤ := ∑ i : Fin 7, ((2 : ℤ) ^ (d i) - 64)
  set SV : ℤ := ∑ i : Fin 7, ((2 : ℤ) ^ (9 - d i) - 8)
  let cs : List ℕ := [cn 1, cn 2, cn 3, cn 4, cn 5, cn 6, cn 7, cn 8]
  have hcs_len : cs.length = m6k3Pairs.length := rfl
  have hcs_sum : cs.sum = 7 := by simp only [cs, List.sum_cons, List.sum_nil, add_zero]; omega
  have hcs_U : sumPair1 cs m6k3Pairs = SU := by
    rw [hsum_u]; simp [cs, m6k3Pairs, sumPair1]; ring
  have hcs_V : sumPair2 cs m6k3Pairs = SV := by
    rw [hsum_v]; simp [cs, m6k3Pairs, sumPair2]; ring
  interval_cases D
  · exact absurd (noCountSol_sound m6k3Pairs cs 7 (-126) 504 m6k3_no_D1 hcs_len hcs_sum
      (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
  · exact absurd (noCountSol_sound m6k3Pairs cs 7 (-124) 248 m6k3_no_D2 hcs_len hcs_sum
      (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
  · exact absurd (noCountSol_sound m6k3Pairs cs 7 (-120) 120 m6k3_no_D3 hcs_len hcs_sum
      (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
  · exact absurd (noCountSol_sound m6k3Pairs cs 7 (-112) 56 m6k3_no_D4 hcs_len hcs_sum
      (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
  · exact Or.inr (Or.inl rfl)
  · exact absurd (noCountSol_sound m6k3Pairs cs 7 (-64) 8 m6k3_no_D6 hcs_len hcs_sum
      (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
  · left
    refine ⟨rfl, ?_⟩
    norm_num at hF hG
    have hcomb : (cn 1 : ℤ) * 1922 + (cn 2 : ℤ) * 900 + (cn 3 : ℤ) * 392 + (cn 4 : ℤ) * 144 +
        (cn 5 : ℤ) * 32 + (cn 7 : ℤ) * 32 + (cn 8 : ℤ) * 144 = 0 := by linarith
    have hcn6 : cn 6 = 7 := by omega
    intro i
    have hall : Finset.univ.filter (fun j : Fin 7 => d j = 6) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [cn] at hcn6; simp [hcn6])
    have hi : i ∈ Finset.univ.filter (fun j : Fin 7 => d j = 6) := by rw [hall]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · exact absurd (noCountSol_sound m6k3Pairs cs 7 128 (-4) m6k3_no_D8 hcs_len hcs_sum
      (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
  · exact Or.inr (Or.inr rfl)

/-- On any 7-subset S' ⊆ A and 3-subset B ⊆ Aᶜ at a = 9 (with k = 1, 2 vanishing),
    either all 6-subsets S ⊂ S' vanish, or the pair of sums is (-96, 24) or (384, -6). -/
lemma local_m6_k3_on_seven (A : Finset (Fin (2 * 9))) (u v : Finset (Fin (2 * 9)) → ℤ)
    (hV : Valid 9 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (S' B : Finset (Fin (2 * 9))) (hS'A : S' ⊆ A) (hS'7 : S'.card = 7)
    (hBAc : B ⊆ Aᶜ) (hB3 : B.card = 3) :
    ((∑ T ∈ S'.powersetCard 6, u (T ∪ B) = 0 ∧ ∑ T ∈ S'.powersetCard 6, v (T ∪ B) = 0) ∧
      ∀ T ∈ S'.powersetCard 6, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0) ∨
    (∑ T ∈ S'.powersetCard 6, u (T ∪ B) = -96 ∧ ∑ T ∈ S'.powersetCard 6, v (T ∪ B) = 24) ∨
    (∑ T ∈ S'.powersetCard 6, u (T ∪ B) = 384 ∧ ∑ T ∈ S'.powersetCard 6, v (T ∪ B) = -6) := by
  have hlt_u : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card < 3 → u R = 0 := by
    intro R hR hlt
    have h012 : (R ∩ Aᶜ).card = 0 ∨ (R ∩ Aᶜ).card = 1 ∨ (R ∩ Aᶜ).card = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · have hsub : R ⊆ A := by
        intro z hz; by_contra hzA
        have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
        have := Finset.card_pos.mpr ⟨z, this⟩; omega
      obtain ⟨_, _, hmul, _, hG1⟩ := hV R
      have hGR : G 9 A v R = 1 := hG1.mpr hsub
      have hFR : F 9 A u R = (2 : ℤ) ^ 9 := by rw [hGR, mul_one, hR] at hmul; exact hmul
      have hpow : R.powersetCard 9 = {R} := powersetCard_eq_singleton_of_card hR
      have hRA : (R ∩ A).card = 9 := by rw [Finset.inter_eq_left.mpr hsub, hR]
      have hFR' : F 9 A u R = (2 : ℤ) ^ 9 + u R := by simp [F, hpow, hRA]
      linarith
    · exact (hk1 R hR h1).1
    · exact (hk2 R hR h2).1
  have hlt_v : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card < 3 → v R = 0 := by
    intro R hR hlt
    have h012 : (R ∩ Aᶜ).card = 0 ∨ (R ∩ Aᶜ).card = 1 ∨ (R ∩ Aᶜ).card = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · have hsub : R ⊆ A := by
        intro z hz; by_contra hzA
        have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
        have := Finset.card_pos.mpr ⟨z, this⟩; omega
      obtain ⟨_, _, _, _, hG1⟩ := hV R
      have hGR : G 9 A v R = 1 := hG1.mpr hsub
      have hpow : R.powersetCard 9 = {R} := powersetCard_eq_singleton_of_card hR
      have hGR' : G 9 A v R = 1 + v R := by
        have hdisj : R ∩ Aᶜ = ∅ := Finset.card_eq_zero.mp h0
        simp [G, hpow, hdisj]
      linarith
    · exact (hk1 R hR h1).2
    · exact (hk2 R hR h2).2
  have hdisj : Disjoint S' B := Disjoint.mono hS'A hBAc disjoint_compl_right
  have hcardX : (S' ∪ B).card = 10 := by
    rw [Finset.card_union_of_disjoint hdisj, hS'7, hB3]
  have hnA : ¬ (S' ∪ B) ⊆ A := by
    intro hsub
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact (Finset.mem_compl.mp (hBAc hb)) (hsub (Finset.mem_union_right S' hb))
  have hnAc : ¬ (S' ∪ B) ⊆ Aᶜ := by
    intro hsub
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
    exact (Finset.mem_compl.mp (hsub (Finset.mem_union_left B hs))) (hS'A hs)
  obtain ⟨D, hD1, hD9, hFX, hGX⟩ := FG_pow_two_strict hV (S' ∪ B) hnA hnAc
  rw [hcardX] at hD9 hGX
  have hFX_eq : F 9 A u (S' ∪ B) = 128 + ∑ T ∈ S'.powersetCard 6, u (T ∪ B) := by
    unfold F
    rw [union_inter_A hS'A hBAc, hS'7,
        sum_powersetCard_union_eq_of_lt_zero (by omega) S' B hS'A hBAc hB3 hlt_u]
    norm_num
  have hGX_eq : G 9 A v (S' ∪ B) = 8 + ∑ T ∈ S'.powersetCard 6, v (T ∪ B) := by
    unfold G
    rw [union_inter_Ac hS'A hBAc, hB3,
        sum_powersetCard_union_eq_of_lt_zero (by omega) S' B hS'A hBAc hB3 hlt_v]
    norm_num
  have hcard6 : (S'.powersetCard 6).card = 7 := by
    rw [Finset.card_powersetCard, hS'7]; decide
  let e : Fin 7 ≃ {T // T ∈ S'.powersetCard 6} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard6)).symm
  have hT_exp : ∀ T ∈ S'.powersetCard 6, ∃ dT : ℕ, 1 ≤ dT ∧ dT ≤ 8 ∧
      u (T ∪ B) = (2 : ℤ) ^ dT - 64 ∧ v (T ∪ B) = (2 : ℤ) ^ (9 - dT) - 8 := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hTA : T ⊆ A := hT.1.trans hS'A
    have hdTB : Disjoint T B := Disjoint.mono hTA hBAc disjoint_compl_right
    have hcardTB : (T ∪ B).card = 9 := by rw [Finset.card_union_of_disjoint hdTB, hT.2, hB3]
    have hnA' : ¬ (T ∪ B) ⊆ A := by
      intro hsub
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact (Finset.mem_compl.mp (hBAc hb)) (hsub (Finset.mem_union_right T hb))
    have hnAc' : ¬ (T ∪ B) ⊆ Aᶜ := by
      intro hsub
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact (Finset.mem_compl.mp (hsub (Finset.mem_union_left B ht))) (hTA ht)
    obtain ⟨dT, hd1, hd8, hFT, hGT⟩ := FG_pow_two_strict hV (T ∪ B) hnA' hnAc'
    rw [hcardTB] at hd8 hGT
    have hpow : (T ∪ B).powersetCard 9 = {T ∪ B} := powersetCard_eq_singleton_of_card hcardTB
    have hFT' : F 9 A u (T ∪ B) = 64 + u (T ∪ B) := by
      unfold F; rw [union_inter_A hTA hBAc, hT.2, hpow, Finset.sum_singleton]; norm_num
    have hGT' : G 9 A v (T ∪ B) = 8 + v (T ∪ B) := by
      unfold G; rw [union_inter_Ac hTA hBAc, hB3, hpow, Finset.sum_singleton]; norm_num
    exact ⟨dT, hd1, by omega, by linarith, by linarith⟩
  choose dT hd1 hd8 huT hvT using fun i : Fin 7 => hT_exp (e i).1 (e i).2
  have hsum_u_eq : ∑ T ∈ S'.powersetCard 6, u (T ∪ B) = ∑ i : Fin 7, ((2 : ℤ) ^ (dT i) - 64) := by
    symm
    refine Finset.sum_bij (fun i _ => (e i).1) (fun i _ => (e i).2)
      (fun i _ j _ hij => e.injective (Subtype.ext hij))
      (fun T hT => ⟨e.symm ⟨T, hT⟩, Finset.mem_univ _, by simp⟩)
      (fun i _ => (huT i).symm)
  have hsum_v_eq : ∑ T ∈ S'.powersetCard 6, v (T ∪ B) = ∑ i : Fin 7, ((2 : ℤ) ^ (9 - dT i) - 8) := by
    symm
    refine Finset.sum_bij (fun i _ => (e i).1) (fun i _ => (e i).2)
      (fun i _ j _ hij => e.injective (Subtype.ext hij))
      (fun T hT => ⟨e.symm ⟨T, hT⟩, Finset.mem_univ _, by simp⟩)
      (fun i _ => (hvT i).symm)
  have hF_arith : (128 : ℤ) + ∑ i : Fin 7, ((2 : ℤ) ^ (dT i) - 64) = (2 : ℤ) ^ D := by
    rw [← hsum_u_eq, ← hFX_eq, hFX]
  have hG_arith : (8 : ℤ) + ∑ i : Fin 7, ((2 : ℤ) ^ (9 - dT i) - 8) = (2 : ℤ) ^ (10 - D) := by
    rw [← hsum_v_eq, ← hGX_eq, hGX]
  rcases local_m6_k3_arith dT (fun i => ⟨hd1 i, hd8 i⟩) D hD1 (by omega) hF_arith hG_arith with
      ⟨rfl, hall6⟩ | rfl | rfl
  · left
    refine ⟨⟨by norm_num at hFX; linarith, by norm_num at hGX; linarith⟩, ?_⟩
    intro T hT
    let i := e.symm ⟨T, hT⟩
    have hei : (e i).1 = T := by simp [i]
    have hdi := hall6 i
    have hu := huT i
    have hv := hvT i
    rw [hei, hdi] at hu hv
    norm_num at hu hv
    exact ⟨hu, hv⟩
  · right; left
    norm_num at hFX hGX
    exact ⟨by linarith, by linarith⟩
  · right; right
    norm_num at hFX hGX
    exact ⟨by linarith, by linarith⟩

/-- Double-counting on any 8-subset S'' ⊆ A: every 6-subset T ⊂ S'' lies in exactly 2 seven-subsets. -/
lemma double_count_6_in_7_of_8 {α : Type*} [DecidableEq α] (S'' : Finset α) (h8 : S''.card = 8)
    (f : Finset α → ℤ) :
    ∑ S' ∈ S''.powersetCard 7, ∑ T ∈ S'.powersetCard 6, f T =
    2 * ∑ T ∈ S''.powersetCard 6, f T := by
  have hlhs : ∑ S' ∈ S''.powersetCard 7, ∑ T ∈ S'.powersetCard 6, f T =
      ∑ T ∈ S''.powersetCard 6, ∑ S' ∈ (S''.powersetCard 7).filter (fun S' => T ⊆ S'), f T := by
    trans ∑ S' ∈ S''.powersetCard 7, ∑ T ∈ (S''.powersetCard 6).filter (fun T => T ⊆ S'), f T
    · refine Finset.sum_congr rfl fun S' hS' => ?_
      rw [Finset.mem_powersetCard] at hS'
      congr 1; ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨hTS', hT6⟩ => ⟨⟨hTS'.trans hS'.1, hT6⟩, hTS'⟩, fun ⟨⟨_, hT6⟩, hTS'⟩ => ⟨hTS', hT6⟩⟩
    · simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powersetCard] at hT
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcnt : ((S''.powersetCard 7).filter (fun S' => T ⊆ S')).card = 2 := by
    have hbij : ((S''.powersetCard 7).filter (fun S' => T ⊆ S')).card = (S'' \ T).card := by
      symm
      refine Finset.card_bij (fun x _ => insert x T) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset hx.1 hT.1, ?_⟩, Finset.subset_insert x T⟩
        rw [Finset.card_insert_of_notMem hx.2, hT.2]
      · intro x hx y hy heq
        rw [Finset.mem_sdiff] at hx hy
        have hx' : x ∈ insert y T := heq ▸ Finset.mem_insert_self x T
        rcases Finset.mem_insert.mp hx' with rfl | hxT
        · rfl
        · exact absurd hxT hx.2
      · intro S' hS'
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS'
        have hsd : (S' \ T).card = 1 := by
          rw [Finset.card_sdiff_of_subset hS'.2, hS'.1.2, hT.2]
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd
        have hx_in : x ∈ S' \ T := by rw [hx]; exact Finset.mem_singleton_self x
        rw [Finset.mem_sdiff] at hx_in
        refine ⟨x, Finset.mem_sdiff.mpr ⟨hS'.1.1 hx_in.1, hx_in.2⟩, ?_⟩
        ext z
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hzT)
          · exact hx_in.1
          · exact hS'.2 hzT
        · intro hzS'
          by_cases hzT : z ∈ T
          · exact Or.inr hzT
          · have : z ∈ S' \ T := Finset.mem_sdiff.mpr ⟨hzS', hzT⟩
            rw [hx, Finset.mem_singleton] at this
            exact Or.inl this
    rw [hbij, Finset.card_sdiff_of_subset hT.1, h8, hT.2]
  rw [hcnt]; ring

/-- Uniform k = 3 vanishing at a = 9 via 7-to-8 subset averaging. -/
theorem uv_eq_zero_of_k_eq_three_a9 (A : Finset (Fin (2 * 9))) (u v : Finset (Fin (2 * 9)) → ℤ)
    (hA : A.card = 9) (hV : Valid 9 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 9))) (hT : T.card = 9) (hTk3 : (T ∩ Aᶜ).card = 3) :
    u T = 0 ∧ v T = 0 := by
  have hsum := card_inter_add_compl 9 A T
  rw [hT, hTk3] at hsum
  set S0 := T ∩ A
  set B := T ∩ Aᶜ
  have hS06 : S0.card = 6 := by omega
  have hS0A : S0 ⊆ A := Finset.inter_subset_right
  have hBAc : B ⊆ Aᶜ := Finset.inter_subset_right
  have hTeq : T = S0 ∪ B := by
    ext z; simp only [S0, B, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have hdiff_pos : 0 < (A \ S0).card := by
    rw [Finset.card_sdiff_of_subset hS0A, hA, hS06]; omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hx0
  set S'' := A.erase x0
  have hS''A : S'' ⊆ A := Finset.erase_subset x0 A
  have hS''8 : S''.card = 8 := by rw [Finset.card_erase_of_mem hx0.1, hA]
  have hS0_sub : S0 ⊆ S'' := Finset.subset_erase.mpr ⟨hS0A, hx0.2⟩
  have hloc : ∀ S' ∈ S''.powersetCard 7,
      ((∑ R ∈ S'.powersetCard 6, u (R ∪ B) = 0 ∧ ∑ R ∈ S'.powersetCard 6, v (R ∪ B) = 0) ∧
        ∀ R ∈ S'.powersetCard 6, u (R ∪ B) = 0 ∧ v (R ∪ B) = 0) ∨
      (∑ R ∈ S'.powersetCard 6, u (R ∪ B) = -96 ∧ ∑ R ∈ S'.powersetCard 6, v (R ∪ B) = 24) ∨
      (∑ R ∈ S'.powersetCard 6, u (R ∪ B) = 384 ∧ ∑ R ∈ S'.powersetCard 6, v (R ∪ B) = -6) := by
    intro S' hS'
    rw [Finset.mem_powersetCard] at hS'
    exact local_m6_k3_on_seven A u v hV hk1 hk2 S' B (hS'.1.trans hS''A) hS'.2 hBAc hTk3
  set P7 := S''.powersetCard 7
  set c1 : ℤ := ((P7.filter (fun S' => ∑ R ∈ S'.powersetCard 6, u (R ∪ B) = -96)).card : ℤ)
  set c3 : ℤ := ((P7.filter (fun S' => ∑ R ∈ S'.powersetCard 6, u (R ∪ B) = 384)).card : ℤ)
  have hc1_nn : 0 ≤ c1 := Nat.cast_nonneg _
  have hc3_nn : 0 ≤ c3 := Nat.cast_nonneg _
  have hsum_u7 : ∑ S' ∈ P7, ∑ R ∈ S'.powersetCard 6, u (R ∪ B) = (-96) * c1 + 384 * c3 := by
    have hterm : ∀ S' ∈ P7, ∑ R ∈ S'.powersetCard 6, u (R ∪ B) =
        (-96) * (if ∑ R ∈ S'.powersetCard 6, u (R ∪ B) = -96 then (1 : ℤ) else 0) +
        384 * (if ∑ R ∈ S'.powersetCard 6, u (R ∪ B) = 384 then (1 : ℤ) else 0) := by
      intro S' hS'
      rcases hloc S' hS' with ⟨⟨h0, _⟩, _⟩ | ⟨hm, _⟩ | ⟨hp, _⟩
      · simp [h0]
      · simp [hm]
      · simp [hp]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, c1, c3]
  have hsum_v7 : ∑ S' ∈ P7, ∑ R ∈ S'.powersetCard 6, v (R ∪ B) = 24 * c1 + (-6) * c3 := by
    have hterm : ∀ S' ∈ P7, ∑ R ∈ S'.powersetCard 6, v (R ∪ B) =
        24 * (if ∑ R ∈ S'.powersetCard 6, u (R ∪ B) = -96 then (1 : ℤ) else 0) +
        (-6) * (if ∑ R ∈ S'.powersetCard 6, u (R ∪ B) = 384 then (1 : ℤ) else 0) := by
      intro S' hS'
      rcases hloc S' hS' with ⟨⟨h0u, h0v⟩, _⟩ | ⟨hmu, hmv⟩ | ⟨hpu, hpv⟩
      · simp [h0u, h0v]
      · simp [hmu, hmv]
      · simp [hpu, hpv]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, c1, c3]
  have hdc_u := double_count_6_in_7_of_8 S'' hS''8 (fun R => u (R ∪ B))
  have hdc_v := double_count_6_in_7_of_8 S'' hS''8 (fun R => v (R ∪ B))
  have hlt_u : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card < 3 → u R = 0 := by
    intro R hR hlt
    have h012 : (R ∩ Aᶜ).card = 0 ∨ (R ∩ Aᶜ).card = 1 ∨ (R ∩ Aᶜ).card = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · have hsub : R ⊆ A := by
        intro z hz; by_contra hzA
        have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
        have := Finset.card_pos.mpr ⟨z, this⟩; omega
      have hRA : R = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hRA]; exact (u_v_A_eq_zero 9 A u v hA hV).1
    · exact (hk1 R hR h1).1
    · exact (hk2 R hR h2).1
  have hlt_v : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card < 3 → v R = 0 := by
    intro R hR hlt
    have h012 : (R ∩ Aᶜ).card = 0 ∨ (R ∩ Aᶜ).card = 1 ∨ (R ∩ Aᶜ).card = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · have hsub : R ⊆ A := by
        intro z hz; by_contra hzA
        have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
        have := Finset.card_pos.mpr ⟨z, this⟩; omega
      have hRA : R = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hRA]; exact (u_v_A_eq_zero 9 A u v hA hV).2
    · exact (hk1 R hR h1).2
    · exact (hk2 R hR h2).2
  have hdisj : Disjoint S'' B := Disjoint.mono hS''A hBAc disjoint_compl_right
  have hcardX : (S'' ∪ B).card = 11 := by rw [Finset.card_union_of_disjoint hdisj, hS''8, hTk3]
  have hnA : ¬ (S'' ∪ B) ⊆ A := by
    intro hsub
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact (Finset.mem_compl.mp (hBAc hb)) (hsub (Finset.mem_union_right S'' hb))
  have hnAc : ¬ (S'' ∪ B) ⊆ Aᶜ := by
    intro hsub
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S''.card)
    exact (Finset.mem_compl.mp (hsub (Finset.mem_union_left B hs))) (hS''A hs)
  obtain ⟨E, hE1, hE10, hFX, hGX⟩ := FG_pow_two_strict hV (S'' ∪ B) hnA hnAc
  rw [hcardX] at hE10 hGX
  have hE10' : E ≤ 10 := by omega
  have hFX_eq : F 9 A u (S'' ∪ B) = 256 + ∑ R ∈ S''.powersetCard 6, u (R ∪ B) := by
    unfold F
    rw [union_inter_A hS''A hBAc, hS''8,
        sum_powersetCard_union_eq_of_lt_zero (by omega) S'' B hS''A hBAc hTk3 hlt_u]
    norm_num
  have hGX_eq : G 9 A v (S'' ∪ B) = 8 + ∑ R ∈ S''.powersetCard 6, v (R ∪ B) := by
    unfold G
    rw [union_inter_Ac hS''A hBAc, hTk3,
        sum_powersetCard_union_eq_of_lt_zero (by omega) S'' B hS''A hBAc hTk3 hlt_v]
    norm_num
  have hEqF : (512 : ℤ) + (-96) * c1 + 384 * c3 = 2 * (2 : ℤ) ^ E := by linarith
  have hEqG : (16 : ℤ) + 24 * c1 + (-6) * c3 = 2 * (2 : ℤ) ^ (11 - E) := by linarith
  have hc_zero : c1 = 0 ∧ c3 = 0 := by
    interval_cases E <;> norm_num at hEqF hEqG <;> omega
  have hdiff2 : 0 < (S'' \ S0).card := by
    rw [Finset.card_sdiff_of_subset hS0_sub, hS''8, hS06]; omega
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hdiff2
  rw [Finset.mem_sdiff] at hx1
  set S' := insert x1 S0
  have hS'_mem : S' ∈ P7 := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.insert_subset hx1.1 hS0_sub, by rw [Finset.card_insert_of_notMem hx1.2, hS06]⟩
  have hS0_in : S0 ∈ S'.powersetCard 6 := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_insert x1 S0, hS06⟩
  rcases hloc S' hS'_mem with ⟨_, hall⟩ | ⟨hm, _⟩ | ⟨hp, _⟩
  · rw [hTeq]; exact hall S0 hS0_in
  · exfalso
    have hmem : S' ∈ P7.filter (fun X => ∑ R ∈ X.powersetCard 6, u (R ∪ B) = -96) :=
      Finset.mem_filter.mpr ⟨hS'_mem, hm⟩
    have hpos : 0 < (P7.filter (fun X => ∑ R ∈ X.powersetCard 6, u (R ∪ B) = -96)).card :=
      Finset.card_pos.mpr ⟨S', hmem⟩
    have : (0 : ℤ) < c1 := Nat.cast_pos.mpr hpos
    linarith [hc_zero.1]
  · exfalso
    have hmem : S' ∈ P7.filter (fun X => ∑ R ∈ X.powersetCard 6, u (R ∪ B) = 384) :=
      Finset.mem_filter.mpr ⟨hS'_mem, hp⟩
    have hpos : 0 < (P7.filter (fun X => ∑ R ∈ X.powersetCard 6, u (R ∪ B) = 384)).card :=
      Finset.card_pos.mpr ⟨S', hmem⟩
    have : (0 : ℤ) < c3 := Nat.cast_pos.mpr hpos
    linarith [hc_zero.2]

def m5k4Pairs : List (ℤ × ℤ) :=
  [(-30, 240), (-28, 112), (-24, 48), (-16, 16), (0, 0), (32, -8), (96, -12), (224, -14)]

lemma m5k4_no_D1 : noCountSol (-62) 496 6 m5k4Pairs = true := by decide
lemma m5k4_no_D2 : noCountSol (-60) 240 6 m5k4Pairs = true := by decide
lemma m5k4_no_D3 : noCountSol (-56) 112 6 m5k4Pairs = true := by decide
lemma m5k4_no_D5 : noCountSol (-32) 16 6 m5k4Pairs = true := by decide
lemma m5k4_no_D7 : noCountSol 64 (-8) 6 m5k4Pairs = true := by decide
lemma m5k4_no_D8 : noCountSol 192 (-12) 6 m5k4Pairs = true := by decide
lemma m5k4_no_D9 : noCountSol 448 (-14) 6 m5k4Pairs = true := by decide

/-- Pure integer dichotomy for a 6-element family at m = 5, k = 4 (a = 9). -/
lemma local_m5_k4_arith (d : Fin 6 → ℕ) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ 8)
    (D : ℕ) (hD1 : 1 ≤ D) (hD9 : D ≤ 9)
    (hF : (64 : ℤ) + ∑ i : Fin 6, ((2 : ℤ) ^ (d i) - 32) = (2 : ℤ) ^ D)
    (hG : (16 : ℤ) + ∑ i : Fin 6, ((2 : ℤ) ^ (9 - d i) - 16) = (2 : ℤ) ^ (10 - D)) :
    ∀ i, d i = 5 ∨ d i = 4 := by
  let cn : ℕ → ℕ := fun k => (Finset.univ.filter (fun i : Fin 6 => d i = k)).card
  have hsum_cn : cn 1 + cn 2 + cn 3 + cn 4 + cn 5 + cn 6 + cn 7 + cn 8 = 6 := by
    have hpart : ∀ i : Fin 6,
        (if d i = 1 then (1 : ℕ) else 0) + (if d i = 2 then 1 else 0) +
        (if d i = 3 then 1 else 0) + (if d i = 4 then 1 else 0) +
        (if d i = 5 then 1 else 0) + (if d i = 6 then 1 else 0) +
        (if d i = 7 then 1 else 0) + (if d i = 8 then 1 else 0) = 1 := by
      intro i; obtain ⟨h1, h8⟩ := hd i; interval_cases (d i) <;> rfl
    have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hpart i)
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at htot
    simpa [cn] using htot
  have hsum_u : ∑ i : Fin 6, ((2 : ℤ) ^ (d i) - 32) =
      (cn 1 : ℤ) * (-30) + (cn 2 : ℤ) * (-28) + (cn 3 : ℤ) * (-24) + (cn 4 : ℤ) * (-16) +
      (cn 5 : ℤ) * 0 + (cn 6 : ℤ) * 32 + (cn 7 : ℤ) * 96 + (cn 8 : ℤ) * 224 := by
    have hterm : ∀ i : Fin 6, (2 : ℤ) ^ (d i) - 32 =
        (if d i = 1 then (1 : ℤ) else 0) * (-30) + (if d i = 2 then 1 else 0) * (-28) +
        (if d i = 3 then 1 else 0) * (-24) + (if d i = 4 then 1 else 0) * (-16) +
        (if d i = 5 then 1 else 0) * 0 + (if d i = 6 then 1 else 0) * 32 +
        (if d i = 7 then 1 else 0) * 96 + (if d i = 8 then 1 else 0) * 224 := by
      intro i; obtain ⟨h1, h8⟩ := hd i; interval_cases (d i) <;> norm_num
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
    rfl
  have hsum_v : ∑ i : Fin 6, ((2 : ℤ) ^ (9 - d i) - 16) =
      (cn 1 : ℤ) * 240 + (cn 2 : ℤ) * 112 + (cn 3 : ℤ) * 48 + (cn 4 : ℤ) * 16 +
      (cn 5 : ℤ) * 0 + (cn 6 : ℤ) * (-8) + (cn 7 : ℤ) * (-12) + (cn 8 : ℤ) * (-14) := by
    have hterm : ∀ i : Fin 6, (2 : ℤ) ^ (9 - d i) - 16 =
        (if d i = 1 then (1 : ℤ) else 0) * 240 + (if d i = 2 then 1 else 0) * 112 +
        (if d i = 3 then 1 else 0) * 48 + (if d i = 4 then 1 else 0) * 16 +
        (if d i = 5 then 1 else 0) * 0 + (if d i = 6 then 1 else 0) * (-8) +
        (if d i = 7 then 1 else 0) * (-12) + (if d i = 8 then 1 else 0) * (-14) := by
      intro i; obtain ⟨h1, h8⟩ := hd i; interval_cases (d i) <;> norm_num
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
    rfl
  set SU : ℤ := ∑ i : Fin 6, ((2 : ℤ) ^ (d i) - 32)
  set SV : ℤ := ∑ i : Fin 6, ((2 : ℤ) ^ (9 - d i) - 16)
  let cs : List ℕ := [cn 1, cn 2, cn 3, cn 4, cn 5, cn 6, cn 7, cn 8]
  have hcs_len : cs.length = m5k4Pairs.length := rfl
  have hcs_sum : cs.sum = 6 := by simp only [cs, List.sum_cons, List.sum_nil, add_zero]; omega
  have hcs_U : sumPair1 cs m5k4Pairs = SU := by
    rw [hsum_u]; simp [cs, m5k4Pairs, sumPair1]; ring
  have hcs_V : sumPair2 cs m5k4Pairs = SV := by
    rw [hsum_v]; simp [cs, m5k4Pairs, sumPair2]; ring
  have h45 : cn 4 + cn 5 = 6 := by
    interval_cases D
    · exact absurd (noCountSol_sound m5k4Pairs cs 6 (-62) 496 m5k4_no_D1 hcs_len hcs_sum
        (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
    · exact absurd (noCountSol_sound m5k4Pairs cs 6 (-60) 240 m5k4_no_D2 hcs_len hcs_sum
        (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
    · exact absurd (noCountSol_sound m5k4Pairs cs 6 (-56) 112 m5k4_no_D3 hcs_len hcs_sum
        (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
    · norm_num at hF hG
      have hcomb : (cn 1 : ℤ) * 210 + (cn 2 : ℤ) * 84 + (cn 3 : ℤ) * 24 +
          (cn 6 : ℤ) * 24 + (cn 7 : ℤ) * 84 + (cn 8 : ℤ) * 210 = 0 := by linarith
      have hcomb' : cn 1 * 210 + cn 2 * 84 + cn 3 * 24 + cn 6 * 24 + cn 7 * 84 + cn 8 * 210 = 0 := by
        exact_mod_cast hcomb
      clear hF hG hcomb hsum_u hsum_v hcs_U hcs_V hcs_len hcs_sum
      omega
    · exact absurd (noCountSol_sound m5k4Pairs cs 6 (-32) 16 m5k4_no_D5 hcs_len hcs_sum
        (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
    · norm_num at hF hG
      have hcomb : (cn 1 : ℤ) * 210 + (cn 2 : ℤ) * 84 + (cn 3 : ℤ) * 24 +
          (cn 6 : ℤ) * 24 + (cn 7 : ℤ) * 84 + (cn 8 : ℤ) * 210 = 0 := by linarith
      have hcomb' : cn 1 * 210 + cn 2 * 84 + cn 3 * 24 + cn 6 * 24 + cn 7 * 84 + cn 8 * 210 = 0 := by
        exact_mod_cast hcomb
      clear hF hG hcomb hsum_u hsum_v hcs_U hcs_V hcs_len hcs_sum
      omega
    · exact absurd (noCountSol_sound m5k4Pairs cs 6 64 (-8) m5k4_no_D7 hcs_len hcs_sum
        (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
    · exact absurd (noCountSol_sound m5k4Pairs cs 6 192 (-12) m5k4_no_D8 hcs_len hcs_sum
        (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
    · exact absurd (noCountSol_sound m5k4Pairs cs 6 448 (-14) m5k4_no_D9 hcs_len hcs_sum
        (by rw [hcs_U]; norm_num at hF; linarith) (by rw [hcs_V]; norm_num at hG; linarith)) id
  intro i
  by_contra hne
  push Not at hne
  have hsub : (Finset.univ.filter (fun j : Fin 6 => d j = 4)) ∪
              (Finset.univ.filter (fun j : Fin 6 => d j = 5)) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ j⟩
    intro rfl
    rcases Finset.mem_union.mp hj with h4 | h5
    · exact hne.2 (Finset.mem_filter.mp h4).2
    · exact hne.1 (Finset.mem_filter.mp h5).2
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 6 => d j = 4))
                        (Finset.univ.filter (fun j : Fin 6 => d j = 5)) := by
    rw [Finset.disjoint_filter]; intro j _ h4 h5; omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ i)] at hle
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  dsimp only [cn] at h45
  omega

/-- Uniform k = 4 vanishing at a = 9 via dichotomy + A ∪ B / (A.erase x) ∪ B double-counting. -/
theorem uv_eq_zero_of_k_eq_four_a9 (A : Finset (Fin (2 * 9))) (u v : Finset (Fin (2 * 9)) → ℤ)
    (hA : A.card = 9) (hV : Valid 9 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (hk3 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 3 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 9))) (hT : T.card = 9) (hTk4 : (T ∩ Aᶜ).card = 4) :
    u T = 0 ∧ v T = 0 := by
  have hlt_u : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card < 4 → u R = 0 := by
    intro R hR hlt
    have h0123 : (R ∩ Aᶜ).card = 0 ∨ (R ∩ Aᶜ).card = 1 ∨ (R ∩ Aᶜ).card = 2 ∨
        (R ∩ Aᶜ).card = 3 := by omega
    rcases h0123 with h0 | h1 | h2 | h3
    · have hsub : R ⊆ A := by
        intro z hz; by_contra hzA
        have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
        have := Finset.card_pos.mpr ⟨z, this⟩; omega
      have hRA : R = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hRA]; exact (u_v_A_eq_zero 9 A u v hA hV).1
    · exact (hk1 R hR h1).1
    · exact (hk2 R hR h2).1
    · exact (hk3 R hR h3).1
  have hlt_v : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card < 4 → v R = 0 := by
    intro R hR hlt
    have h0123 : (R ∩ Aᶜ).card = 0 ∨ (R ∩ Aᶜ).card = 1 ∨ (R ∩ Aᶜ).card = 2 ∨
        (R ∩ Aᶜ).card = 3 := by omega
    rcases h0123 with h0 | h1 | h2 | h3
    · have hsub : R ⊆ A := by
        intro z hz; by_contra hzA
        have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
        have := Finset.card_pos.mpr ⟨z, this⟩; omega
      have hRA : R = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hRA]; exact (u_v_A_eq_zero 9 A u v hA hV).2
    · exact (hk1 R hR h1).2
    · exact (hk2 R hR h2).2
    · exact (hk3 R hR h3).2
  set B := T ∩ Aᶜ
  have hBAc : B ⊆ Aᶜ := Finset.inter_subset_right
  have hdich : ∀ S ∈ A.powersetCard 5,
      (u (S ∪ B) = 0 ∧ v (S ∪ B) = 0) ∨ (u (S ∪ B) = -16 ∧ v (S ∪ B) = 16) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hdiff : 0 < (A \ S).card := by rw [Finset.card_sdiff_of_subset hS.1, hA, hS.2]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff
    rw [Finset.mem_sdiff] at hx
    set S' := insert x S
    have hS'A : S' ⊆ A := Finset.insert_subset hx.1 hS.1
    have hS'6 : S'.card = 6 := by rw [Finset.card_insert_of_notMem hx.2, hS.2]
    have hdisj : Disjoint S' B := Disjoint.mono hS'A hBAc disjoint_compl_right
    have hcardX : (S' ∪ B).card = 10 := by rw [Finset.card_union_of_disjoint hdisj, hS'6, hTk4]
    have hnA : ¬ (S' ∪ B) ⊆ A := by
      intro hsub
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact (Finset.mem_compl.mp (hBAc hb)) (hsub (Finset.mem_union_right S' hb))
    have hnAc : ¬ (S' ∪ B) ⊆ Aᶜ := by
      intro hsub
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
      exact (Finset.mem_compl.mp (hsub (Finset.mem_union_left B hs))) (hS'A hs)
    obtain ⟨D, hD1, hD9, hFX, hGX⟩ := FG_pow_two_strict hV (S' ∪ B) hnA hnAc
    rw [hcardX] at hD9 hGX
    have hFX_eq : F 9 A u (S' ∪ B) = 64 + ∑ R ∈ S'.powersetCard 5, u (R ∪ B) := by
      unfold F
      rw [union_inter_A hS'A hBAc, hS'6,
          sum_powersetCard_union_eq_of_lt_zero (by omega) S' B hS'A hBAc hTk4 hlt_u]
      norm_num
    have hGX_eq : G 9 A v (S' ∪ B) = 16 + ∑ R ∈ S'.powersetCard 5, v (R ∪ B) := by
      unfold G
      rw [union_inter_Ac hS'A hBAc, hTk4,
          sum_powersetCard_union_eq_of_lt_zero (by omega) S' B hS'A hBAc hTk4 hlt_v]
      norm_num
    have hcard5 : (S'.powersetCard 5).card = 6 := by
      rw [Finset.card_powersetCard, hS'6]; decide
    let e : Fin 6 ≃ {R // R ∈ S'.powersetCard 5} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard5)).symm
    have hR_exp : ∀ R ∈ S'.powersetCard 5, ∃ dR : ℕ, 1 ≤ dR ∧ dR ≤ 8 ∧
        u (R ∪ B) = (2 : ℤ) ^ dR - 32 ∧ v (R ∪ B) = (2 : ℤ) ^ (9 - dR) - 16 := by
      intro R hR
      rw [Finset.mem_powersetCard] at hR
      have hRA : R ⊆ A := hR.1.trans hS'A
      have hdRB : Disjoint R B := Disjoint.mono hRA hBAc disjoint_compl_right
      have hcardRB : (R ∪ B).card = 9 := by rw [Finset.card_union_of_disjoint hdRB, hR.2, hTk4]
      have hnA' : ¬ (R ∪ B) ⊆ A := by
        intro hsub
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        exact (Finset.mem_compl.mp (hBAc hb)) (hsub (Finset.mem_union_right R hb))
      have hnAc' : ¬ (R ∪ B) ⊆ Aᶜ := by
        intro hsub
        obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        exact (Finset.mem_compl.mp (hsub (Finset.mem_union_left B hr))) (hRA hr)
      obtain ⟨dR, hd1, hd8, hFR, hGR⟩ := FG_pow_two_strict hV (R ∪ B) hnA' hnAc'
      rw [hcardRB] at hd8 hGR
      have hpow : (R ∪ B).powersetCard 9 = {R ∪ B} := powersetCard_eq_singleton_of_card hcardRB
      have hFR' : F 9 A u (R ∪ B) = 32 + u (R ∪ B) := by
        unfold F; rw [union_inter_A hRA hBAc, hR.2, hpow, Finset.sum_singleton]; norm_num
      have hGR' : G 9 A v (R ∪ B) = 16 + v (R ∪ B) := by
        unfold G; rw [union_inter_Ac hRA hBAc, hTk4, hpow, Finset.sum_singleton]; norm_num
      exact ⟨dR, hd1, by omega, by linarith, by linarith⟩
    choose dR hd1 hd8 huR hvR using fun i : Fin 6 => hR_exp (e i).1 (e i).2
    have hsum_u_eq : ∑ R ∈ S'.powersetCard 5, u (R ∪ B) = ∑ i : Fin 6, ((2 : ℤ) ^ (dR i) - 32) := by
      symm
      refine Finset.sum_bij (fun i _ => (e i).1) (fun i _ => (e i).2)
        (fun i _ j _ hij => e.injective (Subtype.ext hij))
        (fun R hR => ⟨e.symm ⟨R, hR⟩, Finset.mem_univ _, by simp⟩)
        (fun i _ => (huR i).symm)
    have hsum_v_eq : ∑ R ∈ S'.powersetCard 5, v (R ∪ B) = ∑ i : Fin 6, ((2 : ℤ) ^ (9 - dR i) - 16) := by
      symm
      refine Finset.sum_bij (fun i _ => (e i).1) (fun i _ => (e i).2)
        (fun i _ j _ hij => e.injective (Subtype.ext hij))
        (fun R hR => ⟨e.symm ⟨R, hR⟩, Finset.mem_univ _, by simp⟩)
        (fun i _ => (hvR i).symm)
    have h45 := local_m5_k4_arith dR (fun i => ⟨hd1 i, hd8 i⟩) D hD1 (by omega)
      (by rw [← hsum_u_eq, ← hFX_eq, hFX]) (by rw [← hsum_v_eq, ← hGX_eq, hGX])
    have hS_in : S ∈ S'.powersetCard 5 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_insert x S, hS.2⟩
    let i := e.symm ⟨S, hS_in⟩
    have hei : (e i).1 = S := by simp [i]
    have hu := huR i; have hv := hvR i
    rw [hei] at hu hv
    rcases h45 i with h5 | h4
    · rw [h5] at hu hv; norm_num at hu hv; exact Or.inl ⟨hu, hv⟩
    · rw [h4] at hu hv; norm_num at hu hv; exact Or.inr ⟨hu, hv⟩
  set bad := (A.powersetCard 5).filter (fun S => u (S ∪ B) = -16)
  set M : ℤ := (bad.card : ℤ)
  have hsum_bad : ∀ X ⊆ A,
      ∑ S ∈ X.powersetCard 5, u (S ∪ B) = (-16) * (((X.powersetCard 5).filter (fun S => u (S ∪ B) = -16)).card : ℤ) ∧
      ∑ S ∈ X.powersetCard 5, v (S ∪ B) = 16 * (((X.powersetCard 5).filter (fun S => u (S ∪ B) = -16)).card : ℤ) := by
    intro X hXA
    constructor
    · have hterm : ∀ S ∈ X.powersetCard 5, u (S ∪ B) =
          (-16) * (if u (S ∪ B) = -16 then (1 : ℤ) else 0) := by
        intro S hS
        have hS' : S ∈ A.powersetCard 5 :=
          Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hS).1.trans hXA, (Finset.mem_powersetCard.mp hS).2⟩
        rcases hdich S hS' with ⟨h0, _⟩ | ⟨hm, _⟩
        · simp [h0]
        · simp [hm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_boole]
    · have hterm : ∀ S ∈ X.powersetCard 5, v (S ∪ B) =
          16 * (if u (S ∪ B) = -16 then (1 : ℤ) else 0) := by
        intro S hS
        have hS' : S ∈ A.powersetCard 5 :=
          Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hS).1.trans hXA, (Finset.mem_powersetCard.mp hS).2⟩
        rcases hdich S hS' with ⟨h0u, h0v⟩ | ⟨hmu, hmv⟩
        · simp [h0u, h0v]
        · simp [hmu, hmv]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_boole]
  have hM_dich : M = 0 ∨ M = 31 := by
    obtain ⟨_, _, hmul, _, _⟩ := hV (A ∪ B)
    have hdisj : Disjoint A B := Disjoint.mono (Finset.Subset.refl A) hBAc disjoint_compl_right
    have hcard : (A ∪ B).card = 13 := by rw [Finset.card_union_of_disjoint hdisj, hA, hTk4]
    have hFA : F 9 A u (A ∪ B) = 512 - 16 * M := by
      unfold F
      rw [union_inter_A (Finset.Subset.refl A) hBAc, hA,
          sum_powersetCard_union_eq_of_lt_zero (by omega) A B (Finset.Subset.refl A) hBAc hTk4 hlt_u,
          (hsum_bad A (Finset.Subset.refl A)).1]
      norm_num; ring
    have hGA : G 9 A v (A ∪ B) = 16 + 16 * M := by
      unfold G
      rw [union_inter_Ac (Finset.Subset.refl A) hBAc, hTk4,
          sum_powersetCard_union_eq_of_lt_zero (by omega) A B (Finset.Subset.refl A) hBAc hTk4 hlt_v,
          (hsum_bad A (Finset.Subset.refl A)).2]
      norm_num; ring
    rw [hFA, hGA, hcard] at hmul
    have hfac : M * (M - 31) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h31
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hmx_dich : ∀ x ∈ A,
      let mx : ℤ := ((((A.erase x).powersetCard 5).filter (fun S => u (S ∪ B) = -16)).card : ℤ)
      mx = 0 ∨ mx = 15 := by
    intro x hx
    set Ax := A.erase x
    have hAxA : Ax ⊆ A := Finset.erase_subset x A
    have hAx8 : Ax.card = 8 := by rw [Finset.card_erase_of_mem hx, hA]
    set mx : ℤ := (((Ax.powersetCard 5).filter (fun S => u (S ∪ B) = -16)).card : ℤ)
    obtain ⟨_, _, hmul, _, _⟩ := hV (Ax ∪ B)
    have hdisj : Disjoint Ax B := Disjoint.mono hAxA hBAc disjoint_compl_right
    have hcard : (Ax ∪ B).card = 12 := by rw [Finset.card_union_of_disjoint hdisj, hAx8, hTk4]
    have hFA : F 9 A u (Ax ∪ B) = 256 - 16 * mx := by
      unfold F
      rw [union_inter_A hAxA hBAc, hAx8,
          sum_powersetCard_union_eq_of_lt_zero (by omega) Ax B hAxA hBAc hTk4 hlt_u,
          (hsum_bad Ax hAxA).1]
      norm_num; ring
    have hGA : G 9 A v (Ax ∪ B) = 16 + 16 * mx := by
      unfold G
      rw [union_inter_Ac hAxA hBAc, hTk4,
          sum_powersetCard_union_eq_of_lt_zero (by omega) Ax B hAxA hBAc hTk4 hlt_v,
          (hsum_bad Ax hAxA).2]
      norm_num; ring
    rw [hFA, hGA, hcard] at hmul
    have hfac : mx * (mx - 15) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h15
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hdc : ∑ x ∈ A, ((((A.erase x).powersetCard 5).filter (fun S => u (S ∪ B) = -16)).card : ℤ) = 4 * M := by
    have hstep : ∀ x ∈ A,
        ((((A.erase x).powersetCard 5).filter (fun S => u (S ∪ B) = -16)).card : ℤ) =
        ∑ S ∈ bad, (if x ∉ S then (1 : ℤ) else 0) := by
      intro x hx
      rw [Finset.sum_boole]
      congr 2; ext S
      simp only [bad, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
      tauto
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ S ∈ bad, ∑ x ∈ A, (if x ∉ S then (1 : ℤ) else 0) = 4 := by
      intro S hS
      rw [Finset.sum_boole]
      have hS' := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
      have hfilt : A.filter (fun x => x ∉ S) = A \ S := by ext z; simp [Finset.mem_sdiff]
      rw [hfilt, Finset.card_sdiff_of_subset hS'.1, hA, hS'.2]; norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have h15_dvd : (15 : ℤ) ∣ 4 * M := by
    rw [← hdc]
    refine Finset.dvd_sum fun x hx => ?_
    rcases hmx_dich x hx with h0 | h15
    · rw [h0]; exact dvd_zero 15
    · rw [h15]
  have hM0 : M = 0 := by
    rcases hM_dich with h0 | h31
    · exact h0
    · exfalso; rw [h31] at h15_dvd; norm_num at h15_dvd
  have hsum := card_inter_add_compl 9 A T
  rw [hT, hTk4] at hsum
  set S0 := T ∩ A
  have hS0_in : S0 ∈ A.powersetCard 5 :=
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by omega⟩
  have hTeq : T = S0 ∪ B := by
    ext z; simp only [S0, B, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  rw [hTeq]
  rcases hdich S0 hS0_in with h0 | ⟨hm, _⟩
  · exact h0
  · exfalso
    have hmem : S0 ∈ bad := Finset.mem_filter.mpr ⟨hS0_in, hm⟩
    have hpos : (0 : ℤ) < M := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨S0, hmem⟩)
    linarith

/-- Complete rigidity at a = 9 (given the uniform k = 1, 2 zero-edge theorems of brick 2ji). -/
theorem all_zero_of_a_eq_nine (A : Finset (Fin (2 * 9))) (u v : Finset (Fin (2 * 9)) → ℤ)
    (hA : A.card = 9) (hV : Valid 9 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (hk2' : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ A).card = 2 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 9))) (hT : T.card = 9) :
    u T = 0 ∧ v T = 0 := by
  have hsum := card_inter_add_compl 9 A T
  rw [hT] at hsum
  have hAc : Aᶜ.card = 9 := card_Ac 9 A hA
  have hV' : Valid 9 Aᶜ v u := valid_symm 9 A u v hV
  have hk3 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 3 → u R = 0 ∧ v R = 0 :=
    fun R hR h3 => uv_eq_zero_of_k_eq_three_a9 A u v hA hV hk1 hk2 R hR h3
  have hk1_s : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜᶜ).card = 1 → v R = 0 ∧ u R = 0 := by
    intro R hR h1'; rw [compl_compl] at h1'; exact (hk1' R hR h1').symm
  have hk2_s : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜᶜ).card = 2 → v R = 0 ∧ u R = 0 := by
    intro R hR h2'; rw [compl_compl] at h2'; exact (hk2' R hR h2').symm
  have hk3_s : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜᶜ).card = 3 → v R = 0 ∧ u R = 0 :=
    fun R hR h3 => uv_eq_zero_of_k_eq_three_a9 Aᶜ v u hAc hV' hk1_s hk2_s R hR h3
  have hcases : (T ∩ Aᶜ).card = 0 ∨ (T ∩ Aᶜ).card = 1 ∨ (T ∩ Aᶜ).card = 2 ∨
      (T ∩ Aᶜ).card = 3 ∨ (T ∩ Aᶜ).card = 4 ∨ (T ∩ A).card = 4 ∨
      (T ∩ A).card = 3 ∨ (T ∩ A).card = 2 ∨ (T ∩ A).card = 1 ∨ (T ∩ A).card = 0 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · have hsubA : T ⊆ A := by
      intro z hz; by_contra hzA
      have : z ∈ T ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
      have := Finset.card_pos.mpr ⟨z, this⟩; omega
    have hTeq : T = A := Finset.eq_of_subset_of_card_le hsubA (by omega)
    rw [hTeq]; exact u_v_A_eq_zero 9 A u v hA hV
  · exact hk1 T hT h1
  · exact hk2 T hT h2
  · exact hk3 T hT h3
  · exact uv_eq_zero_of_k_eq_four_a9 A u v hA hV hk1 hk2 hk3 T hT h4
  · exact (uv_eq_zero_of_k_eq_four_a9 Aᶜ v u hAc hV' hk1_s hk2_s hk3_s T hT
      (by rw [compl_compl]; exact h5)).symm
  · exact (hk3_s T hT (by rw [compl_compl]; exact h6)).symm
  · exact hk2' T hT h7
  · exact hk1' T hT h8
  · have hsubAc : T ⊆ Aᶜ := by
      intro z hz; rw [Finset.mem_compl]; intro hzA
      have : z ∈ T ∩ A := Finset.mem_inter.mpr ⟨hz, hzA⟩
      have := Finset.card_pos.mpr ⟨z, this⟩; omega
    have hTeq : T = Aᶜ := Finset.eq_of_subset_of_card_le hsubAc (by omega)
    rw [hTeq]; exact (u_v_A_eq_zero 9 Aᶜ v u hAc hV').symm

theorem no_neg_u_of_a_eq_nine (A : Finset (Fin (2 * 9))) (u v : Finset (Fin (2 * 9)) → ℤ)
    (hA : A.card = 9) (hV : Valid 9 A u v)
    (hk1 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 1 → u R = 0 ∧ v R = 0)
    (hk2 : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ Aᶜ).card = 2 → u R = 0 ∧ v R = 0)
    (hk1' : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ A).card = 1 → u R = 0 ∧ v R = 0)
    (hk2' : ∀ R : Finset (Fin (2 * 9)), R.card = 9 → (R ∩ A).card = 2 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * 9))) (hT : T.card = 9) (_hTnA : ¬ T ⊆ A) (hu : u T < 0) : False := by
  linarith [(all_zero_of_a_eq_nine A u v hA hV hk1 hk2 hk1' hk2' T hT).1]

end BalancedPolyNine

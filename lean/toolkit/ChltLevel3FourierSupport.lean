import Mathlib

/-!
# Brick 2nc: CHLT Level-3 Fourier Support Bound under Shift-Eigenfunction Invariance

**DMP / PDL IM Frame**
- **Target hub row:** `e2b61c4445e6` (`prove open L2 t0 r1 30p`, owner `lead-not-equal`,
  parent `8c13f20dc249`, `defs: none`, area `not-gates`, CHLT level-3 Fourier growth).
- **COUNT:** For `g : (Fin n → ZMod 2) → ℚ` and `J : Finset (Fin n)`, each `i ∉ J` gives a
  shift `v` with `v i = 1`, `v k = 0` for `k ∉ J, k ≠ i`, and scalar `a : ℚ` with
  `∀ x, g (x + v) = a * g x`. Every nonzero Fourier coefficient `F g S ≠ 0` is uniquely
  determined by `S ∩ J`, so at most `|(J.powerset.filter (·.card ≤ 3))| ≤ (|J| + 1)^3`
  sets `S ∈ A` (with `|S| = 3`) contribute to `∑ S ∈ A, |F g S|`.
- **WHY-LINKS:**
  1. `neg_one_pow_zmod2_add`: character multiplicativity on `ZMod 2`.
  2. `fourier_shift`: change of variables `x ↦ x + v` gives `F g S = a * χ_S(v) * F g S`.
  3. `sign_eq_of_fourier_ne_zero`: `F g S ≠ 0 → χ_S(v) = a`.
  4. `eq_of_inter_eq_of_fourier_ne_zero`: `F g S₁ ≠ 0 ∧ F g S₂ ≠ 0 ∧ S₁ ∩ J = S₂ ∩ J → S₁ = S₂`.
  5. `card_powerset_le_three_le`: `∑_{k=0}^3 C(m, k) ≤ (m + 1)^3`.
  6. `abs_fourier_le`: triangle inequality `|F g S| ≤ ∑ x, |g x|`.
  7. `hub_e2b61c4445e6`: exact hub statement.
- **TICKS:** Finite sums over `Fin n → ZMod 2` and `Finset (Fin n)`; pure algebra + `Finset`
  injection, no hub imports, no `sorry`, no `native_decide`, standard axioms only.
- **BREAK:** `break_without_shift_invariance` on `n = 4`, `J = ∅`, `g = δ_0`:
  shift invariance fails, `|F g S| = 1` for all 4 subsets `S` of size 3, giving LHS `= 4 > 1 = (0 + 1)^3 * 1`.
- **GG parts & relations:** SAY = `hub_e2b61c4445e6`; COUNT = `card_powerset_le_three_le`;
  ANSWER = proved under standard axioms.
-/

namespace KBL.ChltLevel3FourierSupport

open scoped BigOperators

/-- Unnormalized Walsh-Fourier coefficient of `g` at subset `S`. -/
def fourier {n : ℕ} (g : (Fin n → ZMod 2) → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ x : Fin n → ZMod 2, g x * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val)

lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℚ) ^ (a + b).val = (-1 : ℚ) ^ a.val * (-1 : ℚ) ^ b.val := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb : b = 0 ∨ b = 1 := by
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [ZMod.val_add, h1]

lemma neg_one_pow_sum_eq_prod {α : Type*} (S : Finset α) (f : α → ℕ) :
    (-1 : ℚ) ^ (∑ i ∈ S, f i) = ∏ i ∈ S, (-1 : ℚ) ^ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

lemma neg_one_pow_sum_add {n : ℕ} (S : Finset (Fin n)) (x v : Fin n → ZMod 2) :
    (-1 : ℚ) ^ (∑ i ∈ S, ((x + v) i).val) =
      (-1 : ℚ) ^ (∑ i ∈ S, (x i).val) * (-1 : ℚ) ^ (∑ i ∈ S, (v i).val) := by
  rw [neg_one_pow_sum_eq_prod, neg_one_pow_sum_eq_prod, neg_one_pow_sum_eq_prod,
      ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact neg_one_pow_zmod2_add (x i) (v i)

lemma fourier_shift {n : ℕ} (g : (Fin n → ZMod 2) → ℚ) (v : Fin n → ZMod 2) (a : ℚ)
    (hshift : ∀ x, g (x + v) = a * g x) (S : Finset (Fin n)) :
    fourier g S = a * (-1 : ℚ) ^ (∑ i ∈ S, (v i).val) * fourier g S := by
  calc
    fourier g S
      = ∑ x : Fin n → ZMod 2, g x * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val) := rfl
    _ = ∑ x : Fin n → ZMod 2, g (x + v) * (-1 : ℚ) ^ (∑ i ∈ S, ((x + v) i).val) := by
        symm
        exact Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)
    _ = ∑ x : Fin n → ZMod 2,
          (a * (-1 : ℚ) ^ (∑ i ∈ S, (v i).val)) * (g x * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val)) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [hshift x, neg_one_pow_sum_add]
        ring
    _ = a * (-1 : ℚ) ^ (∑ i ∈ S, (v i).val) * fourier g S := by
        rw [← Finset.mul_sum]
        rfl

lemma sign_eq_of_fourier_ne_zero {n : ℕ} (g : (Fin n → ZMod 2) → ℚ) (v : Fin n → ZMod 2) (a : ℚ)
    (hshift : ∀ x, g (x + v) = a * g x) (S : Finset (Fin n)) (hF : fourier g S ≠ 0) :
    (-1 : ℚ) ^ (∑ i ∈ S, (v i).val) = a := by
  have h := fourier_shift g v a hshift S
  have hmul : a * (-1 : ℚ) ^ (∑ i ∈ S, (v i).val) = 1 := by
    have h' : (a * (-1 : ℚ) ^ (∑ i ∈ S, (v i).val) - 1) * fourier g S = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · linarith
    · exact absurd h0 hF
  have hsq : ((-1 : ℚ) ^ (∑ i ∈ S, (v i).val)) * ((-1 : ℚ) ^ (∑ i ∈ S, (v i).val)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-1 : ℚ) ^ (∑ i ∈ S, (v i).val)
      = 1 * (-1 : ℚ) ^ (∑ i ∈ S, (v i).val) := by ring
    _ = (a * (-1 : ℚ) ^ (∑ i ∈ S, (v i).val)) * (-1 : ℚ) ^ (∑ i ∈ S, (v i).val) := by rw [hmul]
    _ = a * (((-1 : ℚ) ^ (∑ i ∈ S, (v i).val)) * ((-1 : ℚ) ^ (∑ i ∈ S, (v i).val))) := by ring
    _ = a * 1 := by rw [hsq]
    _ = a := by ring

lemma sum_sdiff_eq_ite {n : ℕ} (S J : Finset (Fin n)) (i : Fin n) (hi : i ∉ J)
    (v : Fin n → ZMod 2) (hvi : v i = 1) (hv0 : ∀ k ∉ J, k ≠ i → v k = 0) :
    ∑ k ∈ S \ J, (v k).val = if i ∈ S then 1 else 0 := by
  by_cases hiS : i ∈ S
  · simp only [hiS, ↓reduceIte]
    have hiSJ : i ∈ S \ J := Finset.mem_sdiff.mpr ⟨hiS, hi⟩
    rw [Finset.sum_eq_single i]
    · rw [hvi]; rfl
    · intro k hk hki
      have hkJ : k ∉ J := (Finset.mem_sdiff.mp hk).2
      rw [hv0 k hkJ hki]; rfl
    · intro hni; exact absurd hiSJ hni
  · simp only [hiS, ↓reduceIte]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hkS : k ∈ S := (Finset.mem_sdiff.mp hk).1
    have hkJ : k ∉ J := (Finset.mem_sdiff.mp hk).2
    have hki : k ≠ i := fun h => hiS (h ▸ hkS)
    rw [hv0 k hkJ hki]; rfl

lemma eq_of_inter_eq_of_fourier_ne_zero {n : ℕ} (g : (Fin n → ZMod 2) → ℚ) (J : Finset (Fin n))
    (hinv : ∀ i ∉ J, ∃ v : Fin n → ZMod 2, v i = 1 ∧ (∀ k ∉ J, k ≠ i → v k = 0) ∧
      ∃ a : ℚ, ∀ x, g (x + v) = a * g x)
    {S₁ S₂ : Finset (Fin n)} (hF₁ : fourier g S₁ ≠ 0) (hF₂ : fourier g S₂ ≠ 0)
    (hinter : S₁ ∩ J = S₂ ∩ J) : S₁ = S₂ := by
  ext i
  by_cases hiJ : i ∈ J
  · constructor
    · intro h1
      have : i ∈ S₁ ∩ J := Finset.mem_inter.mpr ⟨h1, hiJ⟩
      rw [hinter] at this
      exact (Finset.mem_inter.mp this).1
    · intro h2
      have : i ∈ S₂ ∩ J := Finset.mem_inter.mpr ⟨h2, hiJ⟩
      rw [← hinter] at this
      exact (Finset.mem_inter.mp this).1
  · obtain ⟨v, hvi, hv0, a, hshift⟩ := hinv i hiJ
    have hs1 := sign_eq_of_fourier_ne_zero g v a hshift S₁ hF₁
    have hs2 := sign_eq_of_fourier_ne_zero g v a hshift S₂ hF₂
    have heq : (-1 : ℚ) ^ (∑ k ∈ S₁, (v k).val) = (-1 : ℚ) ^ (∑ k ∈ S₂, (v k).val) :=
      hs1.trans hs2.symm
    have hdisj1 : Disjoint (S₁ ∩ J) (S₁ \ J) :=
      Finset.disjoint_left.mpr (fun k hk1 hk2 => (Finset.mem_sdiff.mp hk2).2 (Finset.mem_inter.mp hk1).2)
    have hdisj2 : Disjoint (S₂ ∩ J) (S₂ \ J) :=
      Finset.disjoint_left.mpr (fun k hk1 hk2 => (Finset.mem_sdiff.mp hk2).2 (Finset.mem_inter.mp hk1).2)
    have hunion1 : (S₁ ∩ J) ∪ (S₁ \ J) = S₁ := by ext k; simp
    have hunion2 : (S₂ ∩ J) ∪ (S₂ \ J) = S₂ := by ext k; simp
    have hsplit1 : ∑ k ∈ S₁, (v k).val = (∑ k ∈ S₁ ∩ J, (v k).val) + (∑ k ∈ S₁ \ J, (v k).val) := by
      rw [← Finset.sum_union hdisj1, hunion1]
    have hsplit2 : ∑ k ∈ S₂, (v k).val = (∑ k ∈ S₂ ∩ J, (v k).val) + (∑ k ∈ S₂ \ J, (v k).val) := by
      rw [← Finset.sum_union hdisj2, hunion2]
    rw [hsplit1, hsplit2, hinter,
        sum_sdiff_eq_ite S₁ J i hiJ v hvi hv0,
        sum_sdiff_eq_ite S₂ J i hiJ v hvi hv0,
        pow_add, pow_add] at heq
    have hne : (-1 : ℚ) ^ (∑ k ∈ S₂ ∩ J, (v k).val) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcancel := mul_left_cancel₀ hne heq
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [h1, h2] at hcancel ⊢ <;> norm_num at hcancel

lemma choose_two_le_sq (m : ℕ) : m.choose 2 ≤ m ^ 2 := by
  rw [Nat.choose_two_right]
  calc
    m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ _
    _ ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
    _ = m ^ 2 := by ring

lemma choose_three_le_cube (m : ℕ) : m.choose 3 ≤ m ^ 3 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h2 : k.choose 2 ≤ k ^ 2 := choose_two_le_sq k
    nlinarith

lemma card_powerset_le_three_le {α : Type*} [DecidableEq α] (J : Finset α) :
    (J.powerset.filter (fun T => T.card ≤ 3)).card ≤ (J.card + 1) ^ 3 := by
  have hsub :
      J.powerset.filter (fun T => T.card ≤ 3) ⊆
      (Finset.range 4).biUnion (fun k => J.powersetCard k) := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpow, hTcard⟩
    refine Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hTcard), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hTpow, rfl⟩
  have hle1 :
      (J.powerset.filter (fun T => T.card ≤ 3)).card ≤
      ∑ k ∈ Finset.range 4, (J.powersetCard k).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum :
      ∑ k ∈ Finset.range 4, (J.powersetCard k).card =
      J.card.choose 0 + J.card.choose 1 + J.card.choose 2 + J.card.choose 3 := by
    simp [Finset.sum_range_succ, Finset.card_powersetCard]
  rw [hsum, Nat.choose_zero_right, Nat.choose_one_right] at hle1
  have h2 := choose_two_le_sq J.card
  have h3 := choose_three_le_cube J.card
  nlinarith

lemma abs_fourier_le {n : ℕ} (g : (Fin n → ZMod 2) → ℚ) (S : Finset (Fin n)) :
    |fourier g S| ≤ ∑ x : Fin n → ZMod 2, |g x| := by
  unfold fourier
  calc
    |∑ x : Fin n → ZMod 2, g x * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val)|
      ≤ ∑ x : Fin n → ZMod 2, |g x * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin n → ZMod 2, |g x| := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]

/-- Exact hub statement for row `e2b61c4445e6`. -/
theorem hub_e2b61c4445e6 :
    ∀ (n : ℕ) (g : (Fin n → ZMod 2) → ℚ) (J : Finset (Fin n)),
    (∀ i ∉ J, ∃ v : Fin n → ZMod 2, v i = 1 ∧ (∀ k ∉ J, k ≠ i → v k = 0) ∧
      ∃ a : ℚ, ∀ x, g (x + v) = a * g x) →
    ∀ A : Finset (Finset (Fin n)), (∀ S ∈ A, S.card = 3) →
    (∑ S ∈ A, |∑ x, g x * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val)|) ≤
      ((J.card : ℚ) + 1)^3 * ∑ x, |g x| := by
  intro n g J hinv A hA
  classical
  let A₀ := A.filter (fun S => fourier g S ≠ 0)
  have hsum_eq :
      (∑ S ∈ A, |∑ x, g x * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val)|) =
      ∑ S ∈ A₀, |fourier g S| := by
    change (∑ S ∈ A, |fourier g S|) = ∑ S ∈ A₀, |fourier g S|
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun S hSA hSnot => ?_)
    have h0 : fourier g S = 0 := by
      by_contra hne
      exact hSnot (Finset.mem_filter.mpr ⟨hSA, hne⟩)
    simp [h0]
  rw [hsum_eq]
  have hcard_le : A₀.card ≤ (J.card + 1) ^ 3 := by
    have hinj : Set.InjOn (fun S : Finset (Fin n) => S ∩ J) (A₀ : Set (Finset (Fin n))) := by
      intro S₁ h1 S₂ h2 hinter
      exact eq_of_inter_eq_of_fourier_ne_zero g J hinv
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hinter
    have hmaps : Set.MapsTo (fun S : Finset (Fin n) => S ∩ J) (A₀ : Set (Finset (Fin n)))
        ((J.powerset.filter (fun T => T.card ≤ 3)) : Set (Finset (Fin n))) := by
      intro S hS
      have hSA : S ∈ A := (Finset.mem_filter.mp hS).1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩)
      calc
        (S ∩ J).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        _ = 3 := hA S hSA
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (card_powerset_le_three_le J)
  have hsum_le : ∑ S ∈ A₀, |fourier g S| ≤ (A₀.card : ℚ) * ∑ x, |g x| := by
    calc
      ∑ S ∈ A₀, |fourier g S| ≤ ∑ _S ∈ A₀, ∑ x, |g x| :=
        Finset.sum_le_sum (fun S _ => abs_fourier_le g S)
      _ = (A₀.card : ℚ) * ∑ x, |g x| := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hnonneg : (0 : ℚ) ≤ ∑ x, |g x| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcard_q : (A₀.card : ℚ) ≤ ((J.card : ℚ) + 1) ^ 3 := by
    exact_mod_cast hcard_le
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard_q hnonneg)

/-- Break test: dropping shift invariance breaks the bound on `n = 4`, `J = ∅`, `g = δ_0`. -/
theorem break_without_shift_invariance :
    let g : (Fin 4 → ZMod 2) → ℚ := fun x => if x = 0 then 1 else 0
    let J : Finset (Fin 4) := ∅
    let A : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 3
    (∀ S ∈ A, S.card = 3) ∧
    ((J.card : ℚ) + 1) ^ 3 * (∑ x, |g x|) <
      ∑ S ∈ A, |∑ x, g x * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val)| := by
  dsimp only
  refine ⟨fun S hS => (Finset.mem_powersetCard.mp hS).2, ?_⟩
  have hsumg : (∑ x : Fin 4 → ZMod 2, |(if x = 0 then (1 : ℚ) else 0)|) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 4 → ZMod 2)]
    · norm_num
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm : ∀ S : Finset (Fin 4),
      |∑ x : Fin 4 → ZMod 2, (if x = 0 then (1 : ℚ) else 0) * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val)| = 1 := by
    intro S
    rw [Finset.sum_eq_single (0 : Fin 4 → ZMod 2)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsumg]
  have hcard : (Finset.univ.powersetCard 3 : Finset (Finset (Fin 4))).card = 4 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hA_sum :
      (∑ S ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 4))),
        |∑ x : Fin 4 → ZMod 2, (if x = 0 then (1 : ℚ) else 0) * (-1 : ℚ) ^ (∑ i ∈ S, (x i).val)|) = 4 := by
    rw [Finset.sum_congr rfl (fun S _ => hterm S), Finset.sum_const, hcard]
    norm_num
  rw [hA_sum]
  norm_num

#print axioms hub_e2b61c4445e6
#print axioms break_without_shift_invariance

end KBL.ChltLevel3FourierSupport

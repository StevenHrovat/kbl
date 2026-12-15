import Mathlib

/-! Pre-solve for pnp row 367bd44d6f04 (lead-minted, owner lead-equal, parent 33de4cda2c4d; pnp desk,
council run-0425-1215, pnp/2026-12-15-0426, Celestia executor, no worker ask). Created with AI assistance.
English: if `a` lives on sets of size at most 3, `f S * g S = 2^|S|` for every `S` (with `f` the subset sums of `a`),
and the signed upper sums `mom R` of `g` vanish for every `|R| ≤ 2`, then `a {i} ≡ trip {i} (mod 3)`.
Route (all mod 3, Mathlib only): (1) `unit_step`: `f g = 2^k` forces `(-1)^k g ≡ f`, so `mom R ≡ Σ_{S ⊇ R} f S`;
(2) `swap_sum` + `card_supsets` (`Finset.card_Icc_finset`): `Σ_{S ⊇ R} f S = Σ_T a T · 2^(n-|R ∪ T|)`;
(3) `2 ≡ -1`: hence `G R := Σ_T a T (-1)^|R ∪ T| ≡ 0` for `|R| ≤ 2`; (4) `pow_insert`, `inner`, `sum_sigma`:
summing `G {j} + G {i,j}` over all `j` and adding `G ∅`, `G {i}` gives `Σ_{T ∋ i} a T (-1)^|T| (|T| - 2) ≡ 0`,
which is `a {i} - trip {i}` because `a` vanishes above size 3. Break attempt: the linear core was checked first by
rank over GF(3) for n = 3..7 (target in the span of the |R| ≤ 2 conditions); dropping the `f g = 2^|S|` link
removes step (1), and the mom conditions alone (on `g`) say nothing about `a`. -/

open Finset

namespace Row367

lemma unit_step (x y : ZMod 3) (k : ℕ) (h : x * y = 2 ^ k) : (-1) ^ k * y = x := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2] at h
  rcases neg_one_pow_eq_or (ZMod 3) k with hk | hk <;> rw [hk] at h ⊢ <;> revert x y <;> decide

lemma card_supsets {n : ℕ} (V : Finset (Fin n)) :
    ((univ : Finset (Fin n)).powerset.filter (fun S => V ⊆ S)).card = 2 ^ (n - V.card) := by
  have : (univ : Finset (Fin n)).powerset.filter (fun S => V ⊆ S) = Finset.Icc V univ := by
    ext S; simp [Finset.mem_Icc, Finset.le_iff_subset]
  rw [this, Finset.card_Icc_finset (Finset.subset_univ V), Finset.card_univ, Fintype.card_fin]

lemma swap_sum {n : ℕ} (a : Finset (Fin n) → ℤ) (R : Finset (Fin n)) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => R ⊆ S), ∑ T ∈ S.powerset, (a T : ZMod 3)
      = ∑ T ∈ (univ : Finset (Fin n)).powerset, (a T : ZMod 3) * 2 ^ (n - (R ∪ T).card) := by
  have h : ∀ S T, S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => R ⊆ S) ∧ T ∈ S.powerset ↔
      S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => R ∪ T ⊆ S) ∧
        T ∈ (univ : Finset (Fin n)).powerset := by
    intro S T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.union_subset_iff]
    tauto
  rw [Finset.sum_comm' h]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finset.sum_const, card_supsets, nsmul_eq_mul]
  push_cast; ring

lemma two_pow_sub {n : ℕ} (k : ℕ) (hk : k ≤ n) : (2 : ZMod 3) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2, Nat.add_sub_cancel_left, pow_add]
  rcases neg_one_pow_eq_or (ZMod 3) k with h | h <;>
    rcases neg_one_pow_eq_or (ZMod 3) m with h' | h' <;> rw [h, h'] <;> decide

lemma G_zero {n : ℕ} (a g : Finset (Fin n) → ℤ)
    (hfg : ∀ S : Finset (Fin n), (∑ T ∈ S.powerset, a T) * g S = 2 ^ S.card)
    (R : Finset (Fin n))
    (hm : ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => R ⊆ S), (-1:ℤ) ^ S.card * g S = 0) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset, (a T : ZMod 3) * (-1) ^ (R ∪ T).card = 0 := by
  have hm' := congrArg (fun z : ℤ => (z : ZMod 3)) hm
  push_cast at hm'
  have h1 : ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => R ⊆ S),
      ∑ T ∈ S.powerset, (a T : ZMod 3) = 0 := by
    refine (Finset.sum_congr rfl (fun S _ => ?_)).trans hm'
    have hS := congrArg (fun z : ℤ => (z : ZMod 3)) (hfg S)
    push_cast at hS
    exact (unit_step _ _ _ hS).symm
  rw [swap_sum] at h1
  have h2 : ∑ T ∈ (univ : Finset (Fin n)).powerset, (a T : ZMod 3) * 2 ^ (n - (R ∪ T).card)
      = (-1) ^ n * ∑ T ∈ (univ : Finset (Fin n)).powerset, (a T : ZMod 3) * (-1) ^ (R ∪ T).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    have hk : (R ∪ T).card ≤ n := by simpa using Finset.card_le_univ (R ∪ T)
    rw [two_pow_sub _ hk]; ring
  rw [h2] at h1
  rcases neg_one_pow_eq_or (ZMod 3) n with h | h <;> rw [h] at h1
  · simpa using h1
  · simpa using h1

lemma pow_insert {n : ℕ} (j : Fin n) (T : Finset (Fin n)) :
    (-1 : ZMod 3) ^ (insert j T).card = (if j ∈ T then 1 else -1) * (-1) ^ T.card := by
  rw [Finset.card_insert_eq_ite]
  by_cases h : j ∈ T
  · rw [if_pos h, if_pos h, one_mul]
  · rw [if_neg h, if_neg h, pow_succ]; ring

lemma sum_sigma {n : ℕ} (T : Finset (Fin n)) :
    ∑ j : Fin n, (if j ∈ T then (1 : ZMod 3) else -1) = 2 * (T.card : ZMod 3) - n := by
  have : ∀ j : Fin n, (if j ∈ T then (1 : ZMod 3) else -1) = 2 * (if j ∈ T then 1 else 0) - 1 := by
    intro j; split_ifs <;> ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [Finset.filter_mem_eq_inter]

lemma inner {n : ℕ} (i : Fin n) (T : Finset (Fin n)) :
    ∑ j : Fin n, (if j ∈ T then (1 : ZMod 3) else -1) * (1 + if i ∈ insert j T then 1 else -1)
      = if i ∈ T then 2 * (2 * (T.card : ZMod 3) - n) else -2 := by
  by_cases hi : i ∈ T
  · have : ∀ j : Fin n, (if j ∈ T then (1 : ZMod 3) else -1) * (1 + if i ∈ insert j T then 1 else -1)
        = 2 * (if j ∈ T then (1 : ZMod 3) else -1) := by
      intro j; rw [if_pos (Finset.mem_insert_of_mem hi)]; ring
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.mul_sum, sum_sigma, if_pos hi]
  · rw [if_neg hi, Finset.sum_eq_single i]
    · rw [if_neg hi, if_pos (Finset.mem_insert_self i T)]; norm_num
    · intro j _ hj
      have : i ∉ insert j T := by simp [Finset.mem_insert, hi, Ne.symm hj]
      rw [if_neg this]; ring
    · intro h; exact absurd (Finset.mem_univ i) h

theorem main (n : ℕ) (a g : Finset (Fin n) → ℤ)
    (ha : ∀ S : Finset (Fin n), 3 < S.card → a S = 0)
    (hfg : ∀ S : Finset (Fin n), (∑ T ∈ S.powerset, a T) * g S = 2 ^ S.card)
    (hmom : ∀ R : Finset (Fin n), R.card ≤ 2 →
      ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => R ⊆ S), (-1:ℤ) ^ S.card * g S = 0)
    (i : Fin n) :
    (3:ℤ) ∣ a {i} - ∑ T ∈ ((univ : Finset (Fin n)).powersetCard 3).filter (fun T => {i} ⊆ T), a T := by
  have G : ∀ R : Finset (Fin n), R.card ≤ 2 →
      ∑ T ∈ (univ : Finset (Fin n)).powerset, (a T : ZMod 3) * (-1) ^ (R ∪ T).card = 0 :=
    fun R hR => G_zero a g hfg R (hmom R hR)
  have F0 : ∑ T ∈ (univ : Finset (Fin n)).powerset, (a T : ZMod 3) * (-1) ^ T.card = 0 := by
    simpa using G ∅ (by simp)
  have F1 : ∑ T ∈ (univ : Finset (Fin n)).powerset,
      (a T : ZMod 3) * (-1) ^ T.card * (if i ∈ T then 1 else -1) = 0 := by
    refine (Finset.sum_congr rfl (fun T _ => ?_)).trans (G {i} (by simp))
    rw [← Finset.insert_eq, pow_insert]; ring
  have Y : ∀ j : Fin n, ∑ T ∈ (univ : Finset (Fin n)).powerset, (a T : ZMod 3) * (-1) ^ T.card *
      ((if j ∈ T then (1 : ZMod 3) else -1) * (1 + if i ∈ insert j T then 1 else -1)) = 0 := by
    intro j
    have h1 := G {j} (by simp)
    have h2 := G (insert i {j}) Finset.card_le_two
    calc _ = ∑ T ∈ (univ : Finset (Fin n)).powerset, ((a T : ZMod 3) * (-1) ^ ({j} ∪ T).card
              + (a T : ZMod 3) * (-1) ^ (insert i {j} ∪ T).card) := by
            refine Finset.sum_congr rfl (fun T _ => ?_)
            rw [Finset.insert_union, ← Finset.insert_eq]
            simp only [pow_insert]
            ring
      _ = 0 := by rw [Finset.sum_add_distrib, h1, h2, add_zero]
  have K : ∑ T ∈ (univ : Finset (Fin n)).powerset, (a T : ZMod 3) * (-1) ^ T.card *
      (if i ∈ T then 2 * (2 * (T.card : ZMod 3) - n) else -2) = 0 := by
    have hY : ∑ j : Fin n, ∑ T ∈ (univ : Finset (Fin n)).powerset, (a T : ZMod 3) * (-1) ^ T.card *
        ((if j ∈ T then (1 : ZMod 3) else -1) * (1 + if i ∈ insert j T then 1 else -1)) = 0 :=
      Finset.sum_eq_zero (fun j _ => Y j)
    rw [Finset.sum_comm] at hY
    refine (Finset.sum_congr rfl (fun T _ => ?_)).trans hY
    rw [← Finset.mul_sum, inner]
  have Z : ∑ T ∈ (univ : Finset (Fin n)).powerset,
      (if i ∈ T then (a T : ZMod 3) * (-1) ^ T.card * ((T.card : ZMod 3) - 2) else 0) = 0 := by
    have e : ∀ T ∈ (univ : Finset (Fin n)).powerset,
        (if i ∈ T then (a T : ZMod 3) * (-1) ^ T.card * ((T.card : ZMod 3) - 2) else 0)
        = (a T : ZMod 3) * (-1) ^ T.card * (if i ∈ T then 2 * (2 * (T.card : ZMod 3) - n) else -2)
          + 2 * ((a T : ZMod 3) * (-1) ^ T.card)
          + 2 * (2 * (n : ZMod 3) - 4) * ((a T : ZMod 3) * (-1) ^ T.card
              + (a T : ZMod 3) * (-1) ^ T.card * (if i ∈ T then 1 else -1)) := by
      intro T _
      generalize (a T : ZMod 3) * (-1) ^ T.card = W
      generalize (T.card : ZMod 3) = c
      generalize (n : ZMod 3) = m
      split_ifs <;> revert W c m <;> decide
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_add_distrib, K, F0, F1]
    ring
  have hset : ((univ : Finset (Fin n)).powerset).filter (fun T => T.card = 3 ∧ i ∈ T)
      = ((univ : Finset (Fin n)).powersetCard 3).filter (fun T => {i} ⊆ T) := by
    ext T; simp [Finset.mem_powersetCard]
  have link : ((a {i} - ∑ T ∈ ((univ : Finset (Fin n)).powersetCard 3).filter (fun T => {i} ⊆ T), a T
      : ℤ) : ZMod 3)
      = ∑ T ∈ (univ : Finset (Fin n)).powerset,
        (if i ∈ T then (a T : ZMod 3) * (-1) ^ T.card * ((T.card : ZMod 3) - 2) else 0) := by
    have e : ∀ T ∈ (univ : Finset (Fin n)).powerset,
        (if i ∈ T then (a T : ZMod 3) * (-1) ^ T.card * ((T.card : ZMod 3) - 2) else 0)
        = (if T = {i} then (a T : ZMod 3) else 0)
          - (if T.card = 3 ∧ i ∈ T then (a T : ZMod 3) else 0) := by
      intro T _
      by_cases hi : i ∈ T
      · have hc : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ 3 < T.card := by
          have := Finset.card_pos.mpr ⟨i, hi⟩; omega
        rcases hc with hc | hc | hc | hc
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
          have hx : x = i := (Finset.mem_singleton.mp hi).symm
          subst hx
          rw [if_pos hi, if_pos rfl, if_neg (fun h => absurd h.1 (by simp)), Finset.card_singleton]
          norm_num
        · have h1 : T ≠ {i} := by intro h; rw [h] at hc; simp at hc
          rw [if_pos hi, if_neg h1, if_neg (fun h => absurd h.1 (by omega)), hc]; norm_num
        · have h1 : T ≠ {i} := by intro h; rw [h] at hc; simp at hc
          rw [if_pos hi, if_neg h1, if_pos ⟨hc, hi⟩, hc]; norm_num
        · rw [ha T hc]; simp
      · have h1 : T ≠ {i} := by rintro rfl; simp at hi
        rw [if_neg hi, if_neg h1, if_neg (fun h => hi h.2)]; simp
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      if_pos (by simp), ← Finset.sum_filter, hset]
    push_cast; ring
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (link.trans Z)
  simpa using h3

end Row367

theorem t_367bd44d6f04 :
  ∀ (n : ℕ) (a g : Finset (Fin n) → ℤ),
  let U := (Finset.univ : Finset (Fin n))
  let f := fun S : Finset (Fin n) => ∑ T ∈ S.powerset, a T
  let mom := fun R : Finset (Fin n) => ∑ S ∈ U.powerset.filter (fun S => R ⊆ S), (-1:ℤ)^S.card * g S
  let sig := fun R : Finset (Fin n) => ∑ T ∈ U.powerset, (-1:ℤ)^(T \ R).card * a T
  let trip := fun R : Finset (Fin n) => ∑ T ∈ (U.powersetCard 3).filter (fun T => R ⊆ T), a T
  (∀ S : Finset (Fin n), 3 < S.card → a S = 0) →
  (∀ S, f S * g S = 2^S.card) → (∀ R, R.card ≤ 2 → mom R = 0) →
  ∀ i : Fin n, (3:ℤ) ∣ a {i} - trip {i}
 := by
  intro n a g U f mom sig trip ha hfg hmom i
  exact Row367.main n a g ha hfg hmom i

#print axioms t_367bd44d6f04

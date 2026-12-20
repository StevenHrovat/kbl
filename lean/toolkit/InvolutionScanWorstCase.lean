import Mathlib

/-!
# InvolutionScanWorstCase (brick 2lh, pnp/2026-12-20-1716)

DMP / PDL frame:
- COUNT: the 2*k endpoints of a fixed-point-free involution f on Finset.range (2*k),
  partitioned into the k smaller endpoints S₁ = image x (range k) and k larger endpoints
  S₂ = image (f ∘ x) (range k), carrying exact sum 2*k*(2*k-1)/2.
- WHY-LINKS:
  1. (x strictly increasing on range k, why: induction, i ≤ x i) — phase yes (1.0)
  2. (S₁ and S₂ disjoint & union = range (2*k), why: f is an involution with f v ≠ v,
      so every v < 2*k satisfies either v < f v or f v < v = f (f v)) — phase yes (1.0)
  3. (∑ (f (x i) - (x i + 1)) + ∑ x i + k = ∑ f (x i), why: x i + 1 ≤ f (x i) avoids Nat underflow) — phase yes (1.0)
  4. (equality 2*k*k ↔ ∑ x i = ∑ i ↔ ∀ i < k, x i = i, why: Finset.sum_eq_sum_iff_of_le) — phase yes (1.0)
- TICKS: hx_inj -> hfx_inj -> hdisj -> hunion -> hsum_union -> hsum_sub -> hsum_iff -> nlinarith.
- BREAK: sharpness witnesses below:
  - translation_involution_achieves_worst_case: for every k, f v = if v < k then v + k else v - k
    and x i = i satisfy all hypotheses and attain exact scan cost + k*(k+1) = 2*k*k.
  - strict_slack_when_non_prefix: for k = 2, f = (0 1)(2 3) with x = ![0, 2] has x 1 = 2 ≠ 1
    and strictly smaller LHS (0 + 6 = 6 < 8 = 2*2*2).

Matches OpenGoat pnp 60p row aa3ea5914193 (C22 perfect matching scan cost characterization).
-/

namespace InvolutionScanWorstCase

/-- Exact characterization of worst-case scan cost for a fixed-point-free involution
on `Finset.range (2 * k)` (OpenGoat pnp row `aa3ea5914193`, exact statement). -/
theorem worst_scan_iff_prefix_endpoints :
  ∀ (k : ℕ) (f x : ℕ → ℕ), (∀ v, v+1 ≤ 2*k → f v+1 ≤ 2*k ∧ f (f v) = v ∧ f v ≠ v) → (∀ i j, i+1 ≤ j → j+1 ≤ k → x i+1 ≤ x j) → (∀ v, (v+1 ≤ 2*k ∧ v+1 ≤ f v) ↔ ∃ i, i+1 ≤ k ∧ x i = v) → ((∑ i ∈ Finset.range k, (f (x i) - (x i+1))) + k*(k+1) = 2*k*k ↔ ∀ i, i+1 ≤ k → x i = i) := by
  intro k f x hf hx hbij
  have hxi : ∀ i, i < k → x i + 1 ≤ 2 * k ∧ x i + 1 ≤ f (x i) := by
    intro i hi
    exact (hbij (x i)).2 ⟨i, by omega, rfl⟩
  have hx_inj : Set.InjOn x (Finset.range k) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := hx i j (by omega) (by omega)
      omega
    · rfl
    · have := hx j i (by omega) (by omega)
      omega
  have hfx_inj : Set.InjOn (fun i => f (x i)) (Finset.range k) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hi' := (hxi i hi).1
    have hj' := (hxi j hj).1
    have h1 := (hf (x i) hi').2.1
    have h2 := (hf (x j) hj').2.1
    have heq : x i = x j := by
      calc x i = f (f (x i)) := h1.symm
        _ = f (f (x j)) := by dsimp only at hij; rw [hij]
        _ = x j := h2
    exact hx_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) heq
  let S₁ := (Finset.range k).image x
  let S₂ := (Finset.range k).image (fun i => f (x i))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨j, hj, hji⟩
    rw [Finset.mem_range] at hi hj
    have h1 := (hxi i hi).2
    have h2 := hxi j hj
    have h3 := (hf (x j) h2.1).2.1
    rw [← hji] at h1
    rw [h3] at h1
    omega
  have hunion : S₁ ∪ S₂ = Finset.range (2 * k) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, S₁, S₂]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · have := (hxi i hi).1; omega
      · have h1 := (hxi i hi).1
        have h2 := (hf (x i) h1).1
        omega
    · intro hv
      have hfv := hf v (by omega)
      by_cases hlt : v < f v
      · left
        rcases (hbij v).1 ⟨by omega, by omega⟩ with ⟨i, hi, hix⟩
        exact ⟨i, by omega, hix⟩
      · right
        have hgt : f v < v := by omega
        rcases (hbij (f v)).1 ⟨hfv.1, by rw [hfv.2.1]; omega⟩ with ⟨i, hi, hix⟩
        exact ⟨i, by omega, by rw [hix, hfv.2.1]⟩
  have hsum_union : (∑ i ∈ Finset.range k, x i) + (∑ i ∈ Finset.range k, f (x i)) =
      ∑ v ∈ Finset.range (2 * k), v := by
    have h1 : ∑ v ∈ S₁ ∪ S₂, v = (∑ v ∈ S₁, v) + (∑ v ∈ S₂, v) := Finset.sum_union hdisj
    rw [hunion] at h1
    rw [Finset.sum_image (by intro a ha b hb hab; exact hx_inj ha hb hab)] at h1
    rw [Finset.sum_image (by intro a ha b hb hab; exact hfx_inj ha hb hab)] at h1
    omega
  have hsum_sub : (∑ i ∈ Finset.range k, (f (x i) - (x i + 1))) +
      ((∑ i ∈ Finset.range k, x i) + k) = ∑ i ∈ Finset.range k, f (x i) := by
    have h1 : (∑ i ∈ Finset.range k, (f (x i) - (x i + 1))) +
        (∑ i ∈ Finset.range k, (x i + 1)) = ∑ i ∈ Finset.range k, f (x i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      exact Nat.sub_add_cancel (hxi i hi).2
    have h2 : ∑ i ∈ Finset.range k, (x i + 1) = (∑ i ∈ Finset.range k, x i) + k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have h2k : (∑ v ∈ Finset.range (2 * k), v) * 2 = (2 * k) * (2 * k - 1) :=
    Finset.sum_range_id_mul_two (2 * k)
  have hk : (∑ i ∈ Finset.range k, i) * 2 = k * (k - 1) :=
    Finset.sum_range_id_mul_two k
  have hge : ∀ i ∈ Finset.range k, i ≤ x i := by
    intro i hi
    rw [Finset.mem_range] at hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi' : i < k := by omega
      have hprev := ih hi'
      have hstep := hx i (i + 1) (by omega) (by omega)
      omega
  have hsum_iff : ∑ i ∈ Finset.range k, i = ∑ i ∈ Finset.range k, x i ↔
      ∀ i, i + 1 ≤ k → x i = i := by
    rw [Finset.sum_eq_sum_iff_of_le hge]
    constructor
    · intro h i hi
      exact (h i (Finset.mem_range.mpr (by omega))).symm
    · intro h i hi
      rw [Finset.mem_range] at hi
      exact (h i (by omega)).symm
  rw [← hsum_iff]
  rcases k with _ | k
  · simp
  · have h2k' : (∑ v ∈ Finset.range (2 * (k + 1)), v) * 2 = 2 * (k + 1) * (2 * k + 1) := by
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this] at h2k; exact h2k
    have hk' : (∑ i ∈ Finset.range (k + 1), i) * 2 = (k + 1) * k := by
      have : k + 1 - 1 = k := by omega
      rw [this] at hk; exact hk
    constructor <;> intro h <;> nlinarith

/-- Sharpness witness (translation involution): for every `k`, pairing `v ↔ v + k`
achieves the worst-case scan bound `2 * k * k`. -/
theorem translation_involution_achieves_worst_case (k : ℕ) :
    let f : ℕ → ℕ := fun v => if v < k then v + k else v - k
    let x : ℕ → ℕ := fun i => i
    (∑ i ∈ Finset.range k, (f (x i) - (x i + 1))) + k * (k + 1) = 2 * k * k := by
  intro f x
  refine (worst_scan_iff_prefix_endpoints k f x ?_ ?_ ?_).2 (fun _ _ => rfl)
  · intro v hv
    dsimp only [f]
    split_ifs <;> omega
  · intro i j hij _
    dsimp only [x]
    omega
  · intro v
    dsimp only [f, x]
    constructor
    · intro ⟨hv1, hv2⟩
      by_cases hvk : v < k
      · exact ⟨v, by omega, rfl⟩
      · simp only [hvk, ↓reduceIte] at hv2
        omega
    · rintro ⟨i, hi, rfl⟩
      have hik : i < k := by omega
      simp only [hik, ite_true]
      omega

/-- Break test (strict slack when smaller endpoints are not a prefix): for `k = 2`,
the adjacent pairing `(0 1)(2 3)` has `x 1 = 2 ≠ 1` and fails the `2 * k * k` equality. -/
theorem adjacent_pairing_strict_slack :
    let f : ℕ → ℕ := fun v => if v % 2 = 0 then v + 1 else v - 1
    let x : ℕ → ℕ := fun i => 2 * i
    (∑ i ∈ Finset.range 2, (f (x i) - (x i + 1))) + 2 * (2 + 1) ≠ 2 * 2 * 2 := by
  decide

end InvolutionScanWorstCase

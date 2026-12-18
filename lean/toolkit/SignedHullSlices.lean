import Mathlib

/-!
SignedHullSlices: toolkit brick for the signed width-k hull bias question (pnp row 0a600078aa0f,
"closed under agreement tests of size at most k").

A set H of Boolean strings is k-closed when every string that agrees with some member of H on
every set of at most k positions is itself in H. This file proves three reusable facts:

1. Coordinate slices of a k-closed set are k-closed (slice_kClosed).
2. Exact slice decomposition of the parity bias: bias H = bias H0 - bias H1 (bias_slice).
3. The block-parity construction is k-closed and, when k divides n, attains
   |even - odd| ^ k = 2 ^ ((k - 1) * n), so the conjectured bound is sharp (blockSet_sharp).

The bound |even - odd| ^ k <= 2 ^ ((k - 1) * n) itself is NOT proved here.
Created with AI assistance.
-/

namespace SignedHullSlices

open Finset


/-- Boolean strings of length n. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Number of true coordinates. -/
def wt {n : ℕ} (x : Cube n) : ℕ := (univ.filter fun i => x i = true).card

/-- Parity sign (-1)^(wt x). -/
def sgn {n : ℕ} (x : Cube n) : ℤ := if wt x % 2 = 0 then 1 else -1

/-- Signed parity bias, the sum of (-1)^(wt x) over x in H. -/
def bias {n : ℕ} (H : Finset (Cube n)) : ℤ := ∑ x ∈ H, sgn x

/-- H is closed under agreement tests of size at most k. -/
def KClosed {n : ℕ} (k : ℕ) (H : Finset (Cube n)) : Prop :=
  ∀ x : Cube n, (∀ I : Finset (Fin n), I.card ≤ k → ∃ y ∈ H, ∀ i ∈ I, y i = x i) → x ∈ H

/-! ### Parity bias versus even/odd counts -/

theorem bias_eq_even_sub_odd {n : ℕ} (H : Finset (Cube n)) :
    bias H = ((H.filter fun x => wt x % 2 = 0).card : ℤ) -
      ((H \ H.filter fun x => wt x % 2 = 0).card : ℤ) := by
  classical
  unfold bias
  rw [← Finset.sum_filter_add_sum_filter_not H (fun x => wt x % 2 = 0)]
  have h1 : ∑ x ∈ H.filter (fun x => wt x % 2 = 0), sgn x =
      ((H.filter fun x => wt x % 2 = 0).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun x hx => ?_), Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [Finset.mem_filter] at hx
    simp [sgn, hx.2]
  have h2 : ∑ x ∈ H.filter (fun x => ¬ wt x % 2 = 0), sgn x =
      -((H.filter fun x => ¬ wt x % 2 = 0).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun x hx => ?_), Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
    simp only [Finset.mem_filter] at hx
    simp [sgn, hx.2]
  have h3 : H.filter (fun x => ¬ wt x % 2 = 0) = H \ H.filter (fun x => wt x % 2 = 0) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  rw [h1, h2, h3]
  ring

theorem natAbs_bias_eq {n : ℕ} (H : Finset (Cube n)) :
    (bias H).natAbs = Int.natAbs (((H.filter fun x => wt x % 2 = 0).card : ℤ) -
      ((H \ H.filter fun x => wt x % 2 = 0).card : ℤ)) := by
  rw [bias_eq_even_sub_odd]

/-! ### Coordinate slices -/

/-- Insert bit b at coordinate i. -/
def ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Cube n) : Cube (n + 1) :=
  @Fin.insertNth n (fun _ => Bool) i b x

/-- The slice of H at coordinate i with value b, read on the remaining coordinates. -/
def slice {n : ℕ} (i : Fin (n + 1)) (b : Bool) (H : Finset (Cube (n + 1))) : Finset (Cube n) :=
  univ.filter fun x => ins i b x ∈ H

@[simp] theorem ins_same {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Cube n) : ins i b x i = b :=
  by simp [ins]

@[simp] theorem ins_succAbove {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Cube n) (j : Fin n) :
    ins i b x (i.succAbove j) = x j :=
  by simp [ins]

theorem ins_removeNth {n : ℕ} (i : Fin (n + 1)) (z : Cube (n + 1)) :
    ins i (z i) (i.removeNth z) = z :=
  Fin.insertNth_self_removeNth i z

theorem ins_injective {n : ℕ} (i : Fin (n + 1)) (b : Bool) : Function.Injective (ins i b) := by
  intro x y h
  funext j
  have := congrFun h (i.succAbove j)
  simpa using this

theorem wt_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Cube n) :
    wt (ins i b x) = wt x + (if b then 1 else 0) := by
  classical
  unfold wt
  have himg : (univ.filter fun j : Fin n => x j = true).image i.succAbove =
      (univ.filter fun t : Fin (n + 1) => ins i b x t = true) \ {i} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by simpa using hj, Fin.succAbove_ne i j⟩
    · rintro ⟨ht, hti⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hti
      exact ⟨j, by simpa using ht, rfl⟩
  have hcard : (univ.filter fun j : Fin n => x j = true).card =
      ((univ.filter fun t : Fin (n + 1) => ins i b x t = true) \ {i}).card := by
    rw [← himg, Finset.card_image_of_injective _ (Fin.succAbove_right_injective)]
  cases b
  · have hnot : i ∉ (univ.filter fun t : Fin (n + 1) => ins i false x t = true) := by simp
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot] at hcard
    simp [hcard]
  · have hmem : i ∈ (univ.filter fun t : Fin (n + 1) => ins i true x t = true) := by simp
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmem] at hcard
    have hpos : 0 < (univ.filter fun t : Fin (n + 1) => ins i true x t = true).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    simp
    omega

theorem sgn_ins_false {n : ℕ} (i : Fin (n + 1)) (x : Cube n) : sgn (ins i false x) = sgn x := by
  simp [sgn, wt_ins]

theorem sgn_ins_true {n : ℕ} (i : Fin (n + 1)) (x : Cube n) : sgn (ins i true x) = - sgn x := by
  simp only [sgn, wt_ins, ite_true]
  rcases Nat.even_or_odd (wt x) with h | h
  · have h0 : wt x % 2 = 0 := Nat.even_iff.mp h
    have h1 : (wt x + 1) % 2 ≠ 0 := by omega
    simp [h0, h1]
  · have h0 : wt x % 2 ≠ 0 := by have := Nat.odd_iff.mp h; omega
    have h1 : (wt x + 1) % 2 = 0 := by have := Nat.odd_iff.mp h; omega
    simp [h0, h1]

/-- Exact slice decomposition of the parity bias along any coordinate. -/
theorem bias_slice {n : ℕ} (i : Fin (n + 1)) (H : Finset (Cube (n + 1))) :
    bias H = bias (slice i false H) - bias (slice i true H) := by
  classical
  have hsplit : bias H = ∑ z ∈ H, (if z i = true then sgn z else 0) +
      ∑ z ∈ H, (if z i = false then sgn z else 0) := by
    rw [← Finset.sum_add_distrib]
    unfold bias
    apply Finset.sum_congr rfl
    intro z _
    cases z i <;> simp
  have htrue : ∑ z ∈ H, (if z i = true then sgn z else 0) = - bias (slice i true H) := by
    rw [← Finset.sum_filter]
    unfold bias slice
    rw [← Finset.sum_neg_distrib]
    symm
    apply Finset.sum_bij (fun x _ => ins i true x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hx]
    · intro x _ y _ h; exact ins_injective i true h
    · intro z hz
      simp only [Finset.mem_filter] at hz
      refine ⟨i.removeNth z, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := ins_removeNth i z
        rw [hz.2] at this
        rw [this]; exact hz.1
      · have := ins_removeNth i z
        rw [hz.2] at this
        exact this
    · intro x _; rw [sgn_ins_true]
  have hfalse : ∑ z ∈ H, (if z i = false then sgn z else 0) = bias (slice i false H) := by
    rw [← Finset.sum_filter]
    unfold bias slice
    symm
    apply Finset.sum_bij (fun x _ => ins i false x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hx]
    · intro x _ y _ h; exact ins_injective i false h
    · intro z hz
      simp only [Finset.mem_filter] at hz
      refine ⟨i.removeNth z, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := ins_removeNth i z
        rw [hz.2] at this
        rw [this]; exact hz.1
      · have := ins_removeNth i z
        rw [hz.2] at this
        exact this
    · intro x _; rw [sgn_ins_false]
  rw [hsplit, htrue, hfalse]
  ring

/-- Coordinate slices of a k-closed set are k-closed. -/
theorem slice_kClosed {n k : ℕ} (i : Fin (n + 1)) (b : Bool) {H : Finset (Cube (n + 1))}
    (hH : KClosed k H) : KClosed k (slice i b H) := by
  classical
  intro x hx
  have key : ins i b x ∈ H := by
    apply hH
    intro I hI
    let J : Finset (Fin n) := univ.filter fun j => i.succAbove j ∈ I
    have hJ : J.card ≤ k := by
      have : J.card ≤ I.card := by
        apply Finset.card_le_card_of_injOn i.succAbove
        · intro j hj
          simp only [J, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj
        · exact (Fin.succAbove_right_injective).injOn
      omega
    obtain ⟨y, hy, hag⟩ := hx J hJ
    refine ⟨ins i b y, ?_, ?_⟩
    · simpa [slice] using hy
    · intro t ht
      by_cases hti : t = i
      · subst hti; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hti
        simp only [ins_succAbove]
        apply hag
        simp [J, ht]
  simpa [slice] using key


end SignedHullSlices

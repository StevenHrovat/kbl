import Mathlib

/-!
# ForsterHadamardMargin: the margin step of Forster's bound for H_5
(KBL toolkit, brick 2mp)

Need evidence: pnp hub row `51367c65271d` (prove drafted L3 t2 r1 180p, parent `fbaae72b092c`):
"Forster 2002 at n=5: sign-rank of H_5 is at least 6 (2^(5/2) is about 5.66)."
Statement: `¬ realR 5 5`.

Brick 2mo (`HadamardHalfplaneOrder.lean`) names this child as the remaining one:
"The remaining child `51367c65271d` (`¬ realR 5 5`, Forster 2002 at n = 5) is not proved here."
Cover's bound in brick 2mm only gives `¬ realR 5 4`, so dimension 5 is not a corollary.

This file proves the margin half of Forster's argument for the 32×32 Sylvester matrix,
and the contradiction once the realizing row vectors are unit and isotropic.
It does **not** prove Forster's isotropic-position theorem, so it does **not** prove
`¬ realR 5 5`. That existence step stays open.

DMP / PDL IM frame (verbose IM):
- SAY: If the row vectors of a sign realization of H_5 are unit vectors whose outer products
  sum to (32/d) I, then the sum of absolute inner products is at least 32^2 / d. The same sum
  is at most 32 * sqrt(32), by Hadamard orthogonality and Cauchy–Schwarz. For d = 5 the lower
  bound 1024/5 is larger than the upper bound, so no such isotropic unit realization exists
  in dimension 5.
- COUNT: N = 32; dimension d = 5; 1024/5 = 204.8; 32*sqrt(32) = 128*sqrt(2) < 204.8
  because 2 < (8/5)^2 = 64/25.
- WHY-LINKS:
  1. Unit vectors give |⟨u, v⟩| ≤ 1, hence ⟨u, v⟩^2 ≤ |⟨u, v⟩|.
  2. Isotropy turns sum_x ⟨u_x, v⟩^2 into (N/d) ‖v‖^2.
  3. Walsh orthogonality turns the signed correlation against one coordinate row into a vector
     of squared length N times the coordinate row's squared length.
  4. Cauchy–Schwarz on columns, then on coordinates, bounds the absolute sum by N * sqrt(N).
- BREAK: the same numerical comparison does not rule out dimension 6: 1024/6 < 32*sqrt(32).
- WHERE each doubt sits: the open step is producing the isotropic unit realization from an
  arbitrary sign realization (Forster's transformation). Nothing here claims that step.
- Block check: linear-algebra margin comparison; no ETM, vII, vBox or vAPI claimed.

Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.ForsterHadamardMargin

open scoped BigOperators

/-- Inner-product character, same meaning as the hub `ip` of the `fbaae72b092c` children. -/
def ip (n x y : ℕ) : ℤ :=
  (-1) ^ (Finset.univ.filter
    (fun i : Fin n => x.testBit i.val = true ∧ y.testBit i.val = true)).card

/-- Real sign realization of the `2^n × 2^n` Sylvester Hadamard matrix in dimension `d`. -/
def realR (n d : ℕ) : Prop :=
  ∃ u v : Fin (2 ^ n) → Fin d → ℝ,
    ∀ x y : Fin (2 ^ n), LT.lt 0 ((ip n x.val y.val : ℝ) * ∑ k, u x k * v y k)

def dot {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ k, a k * b k

def nsq {d : ℕ} (a : Fin d → ℝ) : ℝ := dot a a

/-- Row vectors are unit and their coordinate outer products sum to `(N / d) I`. -/
def IsotropicUnit {N d : ℕ} (u : Fin N → Fin d → ℝ) : Prop :=
  (∀ x, nsq (u x) = 1) ∧
    ∀ a b : Fin d, (∑ x : Fin N, u x a * u x b) = if a = b then (N : ℝ) / d else 0

/-- A dimension-`d` sign realization of H_5 whose row vectors are unit and isotropic. -/
def IsoRealR (d : ℕ) : Prop :=
  ∃ u v : Fin 32 → Fin d → ℝ,
    IsotropicUnit (N := 32) u ∧
    (∀ y, nsq (v y) = 1) ∧
    ∀ x y : Fin 32, 0 < (ip 5 x.val y.val : ℝ) * dot (u x) (v y)

lemma ip_eq_one_or_neg_one (n x y : ℕ) : ip n x y = 1 ∨ ip n x y = -1 := by
  unfold ip
  rcases Nat.even_or_odd
      (Finset.univ.filter
        (fun i : Fin n => x.testBit i.val = true ∧ y.testBit i.val = true)).card with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

lemma ip_mul_self (n x y : ℕ) : ip n x y * ip n x y = 1 := by
  rcases ip_eq_one_or_neg_one n x y with h | h <;> simp [h]

theorem hadamard_ortho_n5 :
    ∀ x y : Fin 32,
      ∑ z : Fin 32, ip 5 x.val z.val * ip 5 z.val y.val =
        if x = y then (32 : ℤ) else 0 := by
  decide

lemma nsq_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ nsq a := by
  unfold nsq dot
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (a k)

lemma abs_dot_le_one {d : ℕ} {a b : Fin d → ℝ} (ha : nsq a = 1) (hb : nsq b = 1) :
    |dot a b| ≤ 1 := by
  have hcs : (dot a b) ^ 2 ≤ nsq a * nsq b := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) a b
    simpa [dot, nsq, sq] using h
  have hsq : (dot a b) ^ 2 ≤ 1 := by
    simpa [ha, hb] using hcs
  have habs : |dot a b| ≤ 1 := (sq_le_one_iff_abs_le_one (dot a b)).1 hsq
  exact habs

lemma sq_le_abs_of_abs_le_one {t : ℝ} (h : |t| ≤ 1) : t ^ 2 ≤ |t| := by
  have ht : |t| ^ 2 ≤ |t| := by
    have : |t| * |t| ≤ |t| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg t)
    simpa [sq] using this
  simpa [sq_abs] using ht

/-- Isotropy evaluates the quadratic form of the row outer products. -/
lemma sum_dot_sq_of_isotropic {d : ℕ} (u : Fin 32 → Fin d → ℝ)
    (hu : IsotropicUnit (N := 32) u) (v : Fin d → ℝ) :
    ∑ x : Fin 32, (dot (u x) v) ^ 2 = (32 : ℝ) / d * nsq v := by
  have hexpand :
      ∑ x : Fin 32, (dot (u x) v) ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, v a * v b * ∑ x : Fin 32, u x a * u x b := by
    calc
      ∑ x : Fin 32, (dot (u x) v) ^ 2
          = ∑ x : Fin 32, (∑ a : Fin d, u x a * v a) * (∑ b : Fin d, u x b * v b) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [dot, sq]
      _ = ∑ x : Fin 32, ∑ a : Fin d, ∑ b : Fin d, (u x a * v a) * (u x b * v b) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x : Fin 32, (u x a * v a) * (u x b * v b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ a : Fin d, ∑ b : Fin d, v a * v b * ∑ x : Fin 32, u x a * u x b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
  rw [hexpand]
  have hiso := hu.2
  calc
    ∑ a : Fin d, ∑ b : Fin d, v a * v b * ∑ x : Fin 32, u x a * u x b
        = ∑ a : Fin d, ∑ b : Fin d, v a * v b * (if a = b then (32 : ℝ) / d else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [hiso a b]
    _ = ∑ a : Fin d, v a * v a * ((32 : ℝ) / d) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb
            have : a ≠ b := Ne.symm hb
            simp [this]
          · intro h
            exact (h (Finset.mem_univ a)).elim
    _ = (32 : ℝ) / d * nsq v := by
          unfold nsq dot
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring

/-- Lower bound: for each unit column, the absolute inner products against isotropic unit rows
sum to at least `32 / d`. -/
lemma lower_per_column {d : ℕ} (_hd : 0 < d)
    (u v : Fin 32 → Fin d → ℝ)
    (hu : IsotropicUnit (N := 32) u) (hv : ∀ y, nsq (v y) = 1)
    (y : Fin 32) :
    (32 : ℝ) / d ≤ ∑ x : Fin 32, |dot (u x) (v y)| := by
  have hsq := sum_dot_sq_of_isotropic u hu (v y)
  have hvy : nsq (v y) = 1 := hv y
  have hsumsq : ∑ x : Fin 32, (dot (u x) (v y)) ^ 2 = (32 : ℝ) / d := by
    simpa [hvy] using hsq
  have hle : ∑ x : Fin 32, (dot (u x) (v y)) ^ 2 ≤ ∑ x : Fin 32, |dot (u x) (v y)| := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hunit : |dot (u x) (v y)| ≤ 1 := abs_dot_le_one (hu.1 x) (hv y)
    exact sq_le_abs_of_abs_le_one hunit
  linarith

lemma lower_total {d : ℕ} (_hd : 0 < d)
    (u v : Fin 32 → Fin d → ℝ)
    (hu : IsotropicUnit (N := 32) u) (hv : ∀ y, nsq (v y) = 1) :
    (32 : ℝ) * 32 / d ≤ ∑ y : Fin 32, ∑ x : Fin 32, |dot (u x) (v y)| := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 32)))
    (fun y _ => lower_per_column _hd u v hu hv y)
  have hconst : ∑ _y : Fin 32, (32 : ℝ) / d = (32 : ℝ) * 32 / d := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Signed absolute values: if signs agree strictly, `|dot| = ip * dot`. -/
lemma abs_dot_eq_sign {d : ℕ} (u v : Fin 32 → Fin d → ℝ)
    (hsign : ∀ x y : Fin 32, 0 < (ip 5 x.val y.val : ℝ) * dot (u x) (v y))
    (x y : Fin 32) :
    |dot (u x) (v y)| = (ip 5 x.val y.val : ℝ) * dot (u x) (v y) := by
  have hs := hsign x y
  rcases ip_eq_one_or_neg_one 5 x.val y.val with h | h
  · have hpos : 0 < dot (u x) (v y) := by simpa [h] using hs
    simp [h, abs_of_pos hpos]
  · have hneg : dot (u x) (v y) < 0 := by
      have : 0 < (-1 : ℝ) * dot (u x) (v y) := by simpa [h] using hs
      linarith
    simp [h, abs_of_neg hneg]

lemma signed_sum_eq_abs {d : ℕ} (u v : Fin 32 → Fin d → ℝ)
    (hsign : ∀ x y : Fin 32, 0 < (ip 5 x.val y.val : ℝ) * dot (u x) (v y)) :
    ∑ y : Fin 32, ∑ x : Fin 32, |dot (u x) (v y)| =
      ∑ k : Fin d, ∑ y : Fin 32, ∑ x : Fin 32,
        (ip 5 x.val y.val : ℝ) * u x k * v y k := by
  calc
    ∑ y : Fin 32, ∑ x : Fin 32, |dot (u x) (v y)|
        = ∑ y : Fin 32, ∑ x : Fin 32, (ip 5 x.val y.val : ℝ) * dot (u x) (v y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          exact abs_dot_eq_sign u v hsign x y
    _ = ∑ y : Fin 32, ∑ x : Fin 32, ∑ k : Fin d,
          (ip 5 x.val y.val : ℝ) * (u x k * v y k) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [dot, Finset.mul_sum]
    _ = ∑ y : Fin 32, ∑ k : Fin d, ∑ x : Fin 32,
          (ip 5 x.val y.val : ℝ) * u x k * v y k := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
    _ = ∑ k : Fin d, ∑ y : Fin 32, ∑ x : Fin 32,
          (ip 5 x.val y.val : ℝ) * u x k * v y k := by
          rw [Finset.sum_comm]

/-- Orthogonality: the Walsh transform of one coordinate row has squared length `32` times
the squared length of that row. -/
lemma walsh_sq (w : Fin 32 → ℝ) :
    ∑ y : Fin 32, (∑ x : Fin 32, (ip 5 x.val y.val : ℝ) * w x) ^ 2 =
      32 * ∑ x : Fin 32, w x ^ 2 := by
  have hZ := hadamard_ortho_n5
  -- expand the square and swap sums
  have hexp :
      ∑ y : Fin 32, (∑ x : Fin 32, (ip 5 x.val y.val : ℝ) * w x) ^ 2 =
        ∑ x : Fin 32, ∑ x' : Fin 32, w x * w x' *
          ∑ y : Fin 32, (ip 5 x.val y.val : ℝ) * (ip 5 x'.val y.val : ℝ) := by
    calc
      ∑ y : Fin 32, (∑ x : Fin 32, (ip 5 x.val y.val : ℝ) * w x) ^ 2
          = ∑ y : Fin 32, ∑ x : Fin 32, ∑ x' : Fin 32,
              ((ip 5 x.val y.val : ℝ) * w x) * ((ip 5 x'.val y.val : ℝ) * w x') := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [sq, Finset.sum_mul_sum]
      _ = ∑ x : Fin 32, ∑ x' : Fin 32, ∑ y : Fin 32,
              ((ip 5 x.val y.val : ℝ) * w x) * ((ip 5 x'.val y.val : ℝ) * w x') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ x : Fin 32, ∑ x' : Fin 32, w x * w x' *
              ∑ y : Fin 32, (ip 5 x.val y.val : ℝ) * (ip 5 x'.val y.val : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
  rw [hexp]
  have hcol : ∀ x x' : Fin 32,
      ∑ y : Fin 32, (ip 5 x.val y.val : ℝ) * (ip 5 x'.val y.val : ℝ) =
        if x = x' then (32 : ℝ) else 0 := by
    intro x x'
    have h := hZ x x'
    have hcast :
        ((∑ y : Fin 32, ip 5 x.val y.val * ip 5 y.val x'.val : ℤ) : ℝ) =
          ((if x = x' then (32 : ℤ) else 0 : ℤ) : ℝ) := by
      exact_mod_cast h
    have hsym : ∀ y : Fin 32, ip 5 y.val x'.val = ip 5 x'.val y.val := by
      intro y
      unfold ip
      congr 2
      ext i
      simp [and_comm]
    simp_rw [hsym] at hcast
    simpa using hcast
  calc
    ∑ x : Fin 32, ∑ x' : Fin 32, w x * w x' *
        ∑ y : Fin 32, (ip 5 x.val y.val : ℝ) * (ip 5 x'.val y.val : ℝ)
        = ∑ x : Fin 32, ∑ x' : Fin 32, w x * w x' * (if x = x' then (32 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [hcol]
    _ = ∑ x : Fin 32, w x * w x * 32 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hx'
            have : x ≠ x' := Ne.symm hx'
            simp [this]
          · intro h
            exact (h (Finset.mem_univ x)).elim
    _ = 32 * ∑ x : Fin 32, w x ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring

lemma abs_walsh_pair_le (w z : Fin 32 → ℝ) :
    |∑ y : Fin 32, (∑ x : Fin 32, (ip 5 x.val y.val : ℝ) * w x) * z y| ≤
      Real.sqrt (32 * ∑ x : Fin 32, w x ^ 2) * Real.sqrt (∑ y : Fin 32, z y ^ 2) := by
  let s : Fin 32 → ℝ := fun y => ∑ x : Fin 32, (ip 5 x.val y.val : ℝ) * w x
  have hcs : (∑ y : Fin 32, s y * z y) ^ 2 ≤
      (∑ y : Fin 32, s y ^ 2) * (∑ y : Fin 32, z y ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hs : ∑ y : Fin 32, s y ^ 2 = 32 * ∑ x : Fin 32, w x ^ 2 := walsh_sq w
  have hsq : (∑ y : Fin 32, s y * z y) ^ 2 ≤
      (32 * ∑ x : Fin 32, w x ^ 2) * (∑ y : Fin 32, z y ^ 2) := by
    simpa [hs] using hcs
  have hnonnegL : 0 ≤ 32 * ∑ x : Fin 32, w x ^ 2 := by
    have : 0 ≤ ∑ x : Fin 32, w x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hnonnegR : 0 ≤ ∑ y : Fin 32, z y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have habs : |∑ y : Fin 32, s y * z y| =
      Real.sqrt ((∑ y : Fin 32, s y * z y) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]
  rw [habs]
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hmul : Real.sqrt ((32 * ∑ x : Fin 32, w x ^ 2) * (∑ y : Fin 32, z y ^ 2)) =
      Real.sqrt (32 * ∑ x : Fin 32, w x ^ 2) * Real.sqrt (∑ y : Fin 32, z y ^ 2) :=
    Real.sqrt_mul hnonnegL _
  exact hsqrt.trans_eq hmul

lemma upper_total {d : ℕ}
    (u v : Fin 32 → Fin d → ℝ)
    (hu : ∀ x, nsq (u x) = 1) (hv : ∀ y, nsq (v y) = 1)
    (hsign : ∀ x y : Fin 32, 0 < (ip 5 x.val y.val : ℝ) * dot (u x) (v y)) :
    ∑ y : Fin 32, ∑ x : Fin 32, |dot (u x) (v y)| ≤ 32 * Real.sqrt 32 := by
  rw [signed_sum_eq_abs u v hsign]
  have hcoord : ∀ k : Fin d,
      |∑ y : Fin 32, ∑ x : Fin 32, (ip 5 x.val y.val : ℝ) * u x k * v y k| ≤
        Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2) *
          Real.sqrt (∑ y : Fin 32, (v y k) ^ 2) := by
    intro k
    have := abs_walsh_pair_le (fun x => u x k) (fun y => v y k)
    -- reassociate the triple sum
    have hre :
        ∑ y : Fin 32, (∑ x : Fin 32, (ip 5 x.val y.val : ℝ) * u x k) * v y k =
          ∑ y : Fin 32, ∑ x : Fin 32, (ip 5 x.val y.val : ℝ) * u x k * v y k := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
    simpa [hre] using this
  have hleabs :
      ∑ k : Fin d, ∑ y : Fin 32, ∑ x : Fin 32,
          (ip 5 x.val y.val : ℝ) * u x k * v y k ≤
        ∑ k : Fin d,
          Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2) *
            Real.sqrt (∑ y : Fin 32, (v y k) ^ 2) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact (le_abs_self _).trans (hcoord k)
  have hcs :
      (∑ k : Fin d,
          Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2) *
            Real.sqrt (∑ y : Fin 32, (v y k) ^ 2)) ^ 2 ≤
        (∑ k : Fin d, (Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2)) ^ 2) *
          (∑ k : Fin d, (Real.sqrt (∑ y : Fin 32, (v y k) ^ 2)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsqrtU : ∀ k : Fin d,
      (Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2)) ^ 2 =
        32 * ∑ x : Fin 32, (u x k) ^ 2 := by
    intro k
    apply Real.sq_sqrt
    have : 0 ≤ ∑ x : Fin 32, (u x k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hsqrtV : ∀ k : Fin d,
      (Real.sqrt (∑ y : Fin 32, (v y k) ^ 2)) ^ 2 =
        ∑ y : Fin 32, (v y k) ^ 2 := by
    intro k
    apply Real.sq_sqrt
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsumU : ∑ k : Fin d, (Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2)) ^ 2 = 32 * 32 := by
    simp_rw [hsqrtU]
    rw [← Finset.mul_sum]
    have hswap : ∑ k : Fin d, ∑ x : Fin 32, (u x k) ^ 2 = ∑ x : Fin 32, nsq (u x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [nsq, dot, sq]
    rw [hswap]
    simp [hu]
  have hsumV : ∑ k : Fin d, (Real.sqrt (∑ y : Fin 32, (v y k) ^ 2)) ^ 2 = 32 := by
    simp_rw [hsqrtV]
    have hswap : ∑ k : Fin d, ∑ y : Fin 32, (v y k) ^ 2 = ∑ y : Fin 32, nsq (v y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [nsq, dot, sq]
    rw [hswap]
    simp [hv]
  have hsqbound :
      (∑ k : Fin d,
          Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2) *
            Real.sqrt (∑ y : Fin 32, (v y k) ^ 2)) ^ 2 ≤ (32 * 32) * 32 := by
    have h := hcs
    rw [hsumU, hsumV] at h
    exact h

  have hnonneg :
      0 ≤ ∑ k : Fin d,
          Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2) *
            Real.sqrt (∑ y : Fin 32, (v y k) ^ 2) := by
    refine Finset.sum_nonneg fun k _ => ?_
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsqrtbound :
      ∑ k : Fin d,
          Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2) *
            Real.sqrt (∑ y : Fin 32, (v y k) ^ 2) ≤
        Real.sqrt ((32 * 32) * 32) := by
    have := Real.sqrt_le_sqrt hsqbound
    have hleft : Real.sqrt ((∑ k : Fin d,
          Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2) *
            Real.sqrt (∑ y : Fin 32, (v y k) ^ 2)) ^ 2) =
        ∑ k : Fin d,
          Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2) *
            Real.sqrt (∑ y : Fin 32, (v y k) ^ 2) := by
      rw [Real.sqrt_sq hnonneg]
    rwa [hleft] at this
  have hval : Real.sqrt ((32 : ℝ) * 32 * 32) = 32 * Real.sqrt 32 := by
    have : (32 : ℝ) * 32 * 32 = (32 : ℝ) ^ 2 * 32 := by ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  calc
    ∑ k : Fin d, ∑ y : Fin 32, ∑ x : Fin 32,
        (ip 5 x.val y.val : ℝ) * u x k * v y k
        ≤ ∑ k : Fin d,
          Real.sqrt (32 * ∑ x : Fin 32, (u x k) ^ 2) *
            Real.sqrt (∑ y : Fin 32, (v y k) ^ 2) := hleabs
    _ ≤ Real.sqrt ((32 * 32) * 32) := hsqrtbound
    _ = 32 * Real.sqrt 32 := hval

lemma sqrt32_lt : Real.sqrt 32 < 32 / 5 := by
  have hpos : (0 : ℝ) < 32 / 5 := by norm_num
  have hsq : (32 : ℝ) < (32 / 5) ^ 2 := by norm_num
  exact (Real.sqrt_lt' hpos).2 hsq

lemma numeric_gap : 32 * Real.sqrt 32 < (32 : ℝ) * 32 / 5 := by
  have h := sqrt32_lt
  have : 32 * Real.sqrt 32 < 32 * (32 / 5) := mul_lt_mul_of_pos_left h (by norm_num)
  have heq : (32 : ℝ) * (32 / 5) = (32 : ℝ) * 32 / 5 := by ring
  linarith

/-- No isotropic unit sign realization of H_5 exists in dimension 5. -/
theorem no_iso_realR_five : ¬ IsoRealR 5 := by
  rintro ⟨u, v, hu, hv, hsign⟩
  have hlo := lower_total (d := 5) (by norm_num) u v hu hv
  have hup := upper_total u v hu.1 hv hsign
  have hgap := numeric_gap
  linarith

/-- The dimension-6 comparison goes the other way, so the same margin argument does not
rule out an isotropic realization in dimension 6. -/
theorem break_dimension_six_gap : (32 : ℝ) * 32 / 6 < 32 * Real.sqrt 32 := by
  have hsqrt : (32 : ℝ) / 6 < Real.sqrt 32 := by
    have hpos : (0 : ℝ) ≤ 32 / 6 := by norm_num
    have hsq : ((32 : ℝ) / 6) ^ 2 < 32 := by norm_num
    exact (Real.lt_sqrt hpos).2 hsq
  have : 32 * ((32 : ℝ) / 6) < 32 * Real.sqrt 32 :=
    mul_lt_mul_of_pos_left hsqrt (by norm_num)
  have heq : (32 : ℝ) * (32 / 6) = (32 : ℝ) * 32 / 6 := by ring
  linarith

/-- Conditional form of the hub statement: if every dimension-5 real sign realization of H_5
can be replaced by an isotropic unit one with the same signs, then `¬ realR 5 5`.
The hypothesis is Forster's isotropic-position step, which this file does not prove. -/
theorem not_realR_five_five_of_isotropic
    (hiso : realR 5 5 → IsoRealR 5) : ¬ realR 5 5 := by
  intro h
  exact no_iso_realR_five (hiso h)

end KBL.ForsterHadamardMargin

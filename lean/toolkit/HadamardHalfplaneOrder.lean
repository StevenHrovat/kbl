import Mathlib

/-!
# HadamardHalfplaneOrder: the 4×4 Sylvester Hadamard matrix has no real sign realization in dimension 2
(KBL toolkit, brick 2mo)

Need evidence: pnp hub row `220534b678ec` (prove drafted L2 t0 r1 60p, parent `fbaae72b092c`):
"The 4x4 Hadamard matrix has no real sign realization in dimension 2 (homogeneous half-planes:
each row positive set is a prefix or suffix of one column order, only two size-2 sets)."
Statement: `¬ realR 2 2`.

Companion to bricks `2mm` (`CoverHalfspaceSignRank.lean`, lower bounds `¬ realR (d+1) d`) and
`2mn` (`SignRankKronecker.lean`, upper bounds `realZ 2 3`). Cover's bound only gives
`¬ realR 3 2`, so `¬ realR 2 2` is a strictly smaller matrix in the same dimension and is not
a corollary of `2mm`. The remaining child `51367c65271d` (`¬ realR 5 5`, Forster 2002 at n = 5)
is not proved here.

DMP / PDL IM frame (verbose IM):
- SAY: Row 0 of `H_2` is all +1, so every column vector of a dimension-2 sign realization has
  positive inner product with row 0. Project each column `v j` onto the affine line orthogonal
  to the direction of row 0 by the single real coordinate
  `t j = cross (u 0) (v j) / ⟨u 0, v j⟩`. Every other row `i` then reads, on that line, as an
  affine function: `⟨u i, v j⟩ / ⟨u 0, v j⟩ = a_i + b_i * t j`. An affine function changes sign
  at most once, so for each row the positive columns and the negative columns are separated on
  the line, in the direction given by the sign of `b_i`. Rows 1 and 2 of `H_2` force separations
  that contradict each other in all four sign cases of `(b_1, b_2)`.
- COUNT:
  - Matrix `H_2`: row 0 = (+,+,+,+); row 1 positive columns {0,2}, negative {1,3};
    row 2 positive columns {0,1}, negative {2,3}.
  - Four sign cases of `(b_1, b_2)`, each closed by one pair of strict inequalities on the `t j`.
  - Block check: planar projection onto one affine line; no ETM, vII, vBox, or vAPI claimed.
- WHY-LINKS:
  1. [phase 0, 1.0] Strict sign agreement with row 0 forces `⟨u 0, v j⟩ > 0` for every column,
     and hence `‖u 0‖² > 0`.
  2. [phase 0, 1.0] The identity
     `‖u 0‖² * ⟨u i, v j⟩ = ⟨u 0, u i⟩ * ⟨u 0, v j⟩ + cross (u 0) (u i) * cross (u 0) (v j)`
     gives `⟨u i, v j⟩ = (a_i + b_i * t j) * ⟨u 0, v j⟩`.
  3. [phase 0, 1.0] Since `⟨u 0, v j⟩ > 0`, the sign of `⟨u i, v j⟩` is the sign of
     `a_i + b_i * t j`.
  4. [phase 0, 1.0] A positive column `p` and a negative column `q` of row `i` give
     `b_i * (t p - t q) > 0`, so `b_i ≠ 0` and the order of `t p` and `t q` is fixed by
     the sign of `b_i`.
  5. [phase 0, 1.0] Row 1 (positive 0, 2; negative 1, 3) and row 2 (positive 0, 1; negative 2, 3)
     give contradictory orders of `t 1, t 2` or of `t 0, t 3` in each of the four sign cases.
- TICKS: `ip`, `realR`, `dot`, `cross`, `nrm`, `affine_coord`, `dot_eq_affine`,
  `sep_of_signs`, `no_alternating_three_by_four`, `not_realR_two_two`, `hub_220534b678ec`,
  `break_realR_two_three`.
- BREAK: dimension 3 does realize `H_2` (`realR 2 3`, explicit integer witness of brick `2mn`),
  so the dimension 2 in the row is sharp.
- Source: classical sign-rank lower bound for the 4×4 Sylvester Hadamard matrix (sign-rank 3).
  Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.HadamardHalfplaneOrder

/-- Inner-product character, same shape as the hub `ip` of the `fbaae72b092c` children. -/
def ip (n x y : ℕ) : ℤ :=
  (-1) ^ (Finset.univ.filter
    (fun i : Fin n => x.testBit i.val = true ∧ y.testBit i.val = true)).card

/-- Real sign realization of the `2^n × 2^n` Sylvester Hadamard matrix in dimension `d`. -/
def realR (n d : ℕ) : Prop :=
  ∃ u v : Fin (2 ^ n) → Fin d → ℝ,
    ∀ x y : Fin (2 ^ n), LT.lt 0 ((ip n x.val y.val : ℝ) * ∑ k, u x k * v y k)

def dot (a b : Fin 2 → ℝ) : ℝ := ∑ k, a k * b k

def cross (a b : Fin 2 → ℝ) : ℝ := a 0 * b 1 - a 1 * b 0

/-- Squared Euclidean norm in `ℝ²`. -/
def nrm (a : Fin 2 → ℝ) : ℝ := a 0 * a 0 + a 1 * a 1

/-- Affine-line coordinate of the column `c`, measured from the direction of the row `u0`. -/
noncomputable def affine_coord (u0 c : Fin 2 → ℝ) : ℝ := cross u0 c / dot u0 c

lemma dot_eq (a b : Fin 2 → ℝ) : dot a b = a 0 * b 0 + a 1 * b 1 := by
  simp [dot, Fin.sum_univ_two]

lemma nrm_pos_of_dot_pos (a c : Fin 2 → ℝ) (h : 0 < dot a c) : 0 < nrm a := by
  by_contra hle
  push Not at hle
  have h0 : a 0 = 0 := by
    have := mul_self_nonneg (a 0); have := mul_self_nonneg (a 1)
    have : a 0 * a 0 = 0 := by simp only [nrm] at hle; linarith
    exact mul_self_eq_zero.mp this
  have h1 : a 1 = 0 := by
    have := mul_self_nonneg (a 0); have := mul_self_nonneg (a 1)
    have : a 1 * a 1 = 0 := by simp only [nrm] at hle; linarith
    exact mul_self_eq_zero.mp this
  rw [dot_eq, h0, h1] at h
  simp at h

/-- The planar identity behind the affine reading of every row. -/
lemma dot_identity (u0 ui c : Fin 2 → ℝ) :
    nrm u0 * dot ui c = dot u0 ui * dot u0 c + cross u0 ui * cross u0 c := by
  simp [nrm, dot, cross, Fin.sum_univ_two]
  ring

/-- Every row `ui` reads column `c` as the affine function `a_i + b_i * t c` of the
affine-line coordinate `t c`, scaled by the positive number `⟨u0, c⟩`. -/
lemma dot_eq_affine (u0 ui c : Fin 2 → ℝ) (hn : 0 < nrm u0) (hd : 0 < dot u0 c) :
    dot ui c = (dot u0 ui / nrm u0 + cross u0 ui / nrm u0 * affine_coord u0 c) * dot u0 c := by
  have hn0 : nrm u0 ≠ 0 := hn.ne'
  have hd0 : dot u0 c ≠ 0 := hd.ne'
  have hid := dot_identity u0 ui c
  simp only [affine_coord]
  field_simp
  linear_combination hid

/-- If row `ui` is positive on column `p` and negative on column `q`, then
`b_i * (t p - t q) > 0`. -/
lemma sep_of_signs (u0 ui p q : Fin 2 → ℝ) (hn : 0 < nrm u0)
    (hp : 0 < dot u0 p) (hq : 0 < dot u0 q)
    (hpos : 0 < dot ui p) (hneg : dot ui q < 0) :
    0 < cross u0 ui / nrm u0 * (affine_coord u0 p - affine_coord u0 q) := by
  have ep := dot_eq_affine u0 ui p hn hp
  have eq := dot_eq_affine u0 ui q hn hq
  set a := dot u0 ui / nrm u0
  set b := cross u0 ui / nrm u0
  have h1 : 0 < a + b * affine_coord u0 p := by
    by_contra hle
    push Not at hle
    have : (a + b * affine_coord u0 p) * dot u0 p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hp.le
    linarith
  have h2 : a + b * affine_coord u0 q < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ (a + b * affine_coord u0 q) * dot u0 q := mul_nonneg hge hq.le
    linarith
  nlinarith

lemma ip_table :
    ip 2 0 0 = 1 ∧ ip 2 0 1 = 1 ∧ ip 2 0 2 = 1 ∧ ip 2 0 3 = 1 ∧
    ip 2 1 0 = 1 ∧ ip 2 1 1 = -1 ∧ ip 2 1 2 = 1 ∧ ip 2 1 3 = -1 ∧
    ip 2 2 0 = 1 ∧ ip 2 2 1 = 1 ∧ ip 2 2 2 = -1 ∧ ip 2 2 3 = -1 ∧
    ip 2 3 0 = 1 ∧ ip 2 3 1 = -1 ∧ ip 2 3 2 = -1 ∧ ip 2 3 3 = 1 := by
  decide

/-- General lemma: no 3×4 sign pattern whose row 0 is all positive, whose row 1 has signs
`+ − + −` and whose row 2 has signs `+ + − −` is realized by vectors in `ℝ²`. -/
theorem no_alternating_three_by_four
    (u : Fin 3 → Fin 2 → ℝ) (v : Fin 4 → Fin 2 → ℝ)
    (h0 : ∀ j : Fin 4, 0 < dot (u 0) (v j))
    (h10 : 0 < dot (u 1) (v 0)) (h11 : dot (u 1) (v 1) < 0)
    (h12 : 0 < dot (u 1) (v 2)) (h13 : dot (u 1) (v 3) < 0)
    (h20 : 0 < dot (u 2) (v 0)) (h21 : 0 < dot (u 2) (v 1))
    (h22 : dot (u 2) (v 2) < 0) (h23 : dot (u 2) (v 3) < 0) :
    False := by
  have hn : 0 < nrm (u 0) := nrm_pos_of_dot_pos (u 0) (v 0) (h0 0)
  -- Row 1 separations: positive {0, 2}, negative {1, 3}.
  have r1a := sep_of_signs (u 0) (u 1) (v 2) (v 1) hn (h0 2) (h0 1) h12 h11
  have r1b := sep_of_signs (u 0) (u 1) (v 0) (v 3) hn (h0 0) (h0 3) h10 h13
  -- Row 2 separations: positive {0, 1}, negative {2, 3}.
  have r2a := sep_of_signs (u 0) (u 2) (v 1) (v 2) hn (h0 1) (h0 2) h21 h22
  have r2b := sep_of_signs (u 0) (u 2) (v 0) (v 3) hn (h0 0) (h0 3) h20 h23
  set b1 := cross (u 0) (u 1) / nrm (u 0)
  set b2 := cross (u 0) (u 2) / nrm (u 0)
  set s : Fin 4 → ℝ := fun j => affine_coord (u 0) (v j)
  have hb1 : b1 ≠ 0 := by
    intro h; rw [h] at r1a; simp at r1a
  have hb2 : b2 ≠ 0 := by
    intro h; rw [h] at r2a; simp at r2a
  -- Each separation says `b_i * (s p - s q) > 0`; `nlinarith` reads the products.
  rcases lt_or_gt_of_ne hb1 with hb1n | hb1p <;> rcases lt_or_gt_of_ne hb2 with hb2n | hb2p
  · -- b1 < 0, b2 < 0: s 2 < s 1 and s 1 < s 2
    nlinarith [mul_pos (neg_pos.mpr hb1n) (neg_pos.mpr hb2n)]
  · -- b1 < 0, b2 > 0: s 0 < s 3 and s 3 < s 0
    nlinarith [mul_pos (neg_pos.mpr hb1n) hb2p]
  · -- b1 > 0, b2 < 0: s 0 > s 3 and s 3 > s 0
    nlinarith [mul_pos hb1p (neg_pos.mpr hb2n)]
  · -- b1 > 0, b2 > 0: s 2 > s 1 and s 1 > s 2
    nlinarith [mul_pos hb1p hb2p]

/-- The 4×4 Sylvester Hadamard matrix has no real sign realization in dimension 2. -/
theorem not_realR_two_two : ¬ realR 2 2 := by
  rintro ⟨u, v, huv⟩
  have hdot : ∀ x y : Fin 4, 0 < (ip 2 x.val y.val : ℝ) * dot (u x) (v y) := by
    intro x y
    simpa [dot] using huv x y
  have ht := ip_table
  have hpos : ∀ x y : Fin 4, ip 2 x.val y.val = 1 → 0 < dot (u x) (v y) := by
    intro x y h
    have := hdot x y
    rw [h] at this
    simpa using this
  have hneg : ∀ x y : Fin 4, ip 2 x.val y.val = -1 → dot (u x) (v y) < 0 := by
    intro x y h
    have := hdot x y
    rw [h] at this
    simp at this
    linarith
  refine no_alternating_three_by_four (fun i => u (Fin.castLE (by norm_num) i)) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    apply hpos 0 j
    fin_cases j <;> simp_all
  · exact hpos 1 0 (by simp_all)
  · exact hneg 1 1 (by simp_all)
  · exact hpos 1 2 (by simp_all)
  · exact hneg 1 3 (by simp_all)
  · exact hpos 2 0 (by simp_all)
  · exact hpos 2 1 (by simp_all)
  · exact hneg 2 2 (by simp_all)
  · exact hneg 2 3 (by simp_all)

/-- Exact hub statement of row `220534b678ec`: `¬ realR 2 2`. -/
theorem hub_220534b678ec :
    let _ip : ℕ → ℕ → ℕ → ℤ := fun n x y =>
      (-1) ^ (Finset.univ.filter (fun i : Fin n => x.testBit i.val = true ∧ y.testBit i.val = true)).card
    let _realZ : ℕ → ℕ → Prop := fun n d =>
      ∃ u v : Fin (2 ^ n) → Fin d → ℤ, ∀ x y : Fin (2 ^ n), LT.lt 0 (_ip n x.val y.val * ∑ k, u x k * v y k)
    let _realR : ℕ → ℕ → Prop := fun n d =>
      ∃ u v : Fin (2 ^ n) → Fin d → ℝ, ∀ x y : Fin (2 ^ n), LT.lt 0 ((_ip n x.val y.val : ℝ) * ∑ k, u x k * v y k)
    ¬ _realR 2 2 :=
  not_realR_two_two

/-- Explicit 3D integer witness for `H_2` (4×4): row vectors (as in brick `2mn`). -/
def uH2 : Fin 4 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![ 1,  0,  0]
  | ⟨1, _⟩ => ![ 0,  1,  0]
  | ⟨2, _⟩ => ![ 0,  0,  1]
  | ⟨3, _⟩ => ![-3, -1,  1]

/-- Explicit 3D integer witness for `H_2` (4×4): column vectors (as in brick `2mn`). -/
def vH2 : Fin 4 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![1,  1,  5]
  | ⟨1, _⟩ => ![1, -1,  1]
  | ⟨2, _⟩ => ![1,  1, -1]
  | ⟨3, _⟩ => ![1, -5, -1]

/-- Break / sharpness test: dimension 3 does realize `H_2` (`realR 2 3`), so the dimension 2
of row `220534b678ec` is sharp. -/
theorem break_realR_two_three : realR 2 3 := by
  refine ⟨fun x k => (uH2 x k : ℝ), fun y k => (vH2 y k : ℝ), ?_⟩
  intro x y
  have h : (0 : ℤ) < ip 2 x.val y.val * ∑ k, uH2 x k * vH2 y k := by
    revert x y
    decide
  have h' : ((0 : ℤ) : ℝ) < ((ip 2 x.val y.val * ∑ k, uH2 x k * vH2 y k : ℤ) : ℝ) :=
    Int.cast_lt.mpr h
  simpa using h'

end KBL.HadamardHalfplaneOrder

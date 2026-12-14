import Mathlib

/-! LayoutCast: the matrix-reader layout rows of the pnp hub, stated over any commutative ring, and the
cast bridge "an exclusion over ℚ or ℝ settles the row over ℤ". Read from pnp row 6d3aebe42a5b (90p,
Layout 39, "Can opposite width-three integer readers pass every list through length two with at most one
blank and every blank-free triple, for all colours? ... Prove exclusion or give a common fit"), statement
`¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M), fit A ![1,1,1] ![1,1,1] ∧ fit B ![1,1,1] ![0,0,0] ∧ ∀ w, …`
with `M := I → I → ℤ`. Need line (kbl lean/toolkit README 2cd, open step): "a single-colour exclusion on
layout 14 ... (2cd rank search shows the bare pattern is not enough)"; and README 2cb / 2cd: every numeric
look of this family so far ran over the REALS. This file says what such a real (or rational) exclusion
is worth for the integer row. Council pnp/2026-12-14-1114, run-1112-1214, Celestia executor, no worker ask.
Created with AI assistance.

English: `fit`, `run` and the score are built from sums and products only, so an injective ring map
(ℤ → ℚ, ℤ → ℝ) carries an integer common fit to a common fit over the bigger ring, with every score
mapped by the same map; injectivity keeps "score ≠ 0" exactly. Hence: no common fit over ℝ (or ℚ), even
for ONE colour test alone, already proves the integer row. The converse (a rational fit gives an integer
fit by clearing denominators) was the open step of README 2cf; it is proved at the end of this file
(`good_int_of_rat`, `good_int_iff_rat`; council pnp/2026-12-14-1215, run-1213-1214, Celestia executor, no
worker ask), so for this family a RATIONAL common fit settles the "give a common fit" side as well.

DMP frame. COUNT: one ring map, three carried objects (fit, run, score), one injectivity use.
WHY-LINKS: `fit_map` (sums, products, `if` are carried by any ring map), `run_map` (induction on the word,
the fold step is a sum of products), `score_map`, `good_map` (injective: `f s ≠ 0 ↔ s ≠ 0`),
`good_col` (all colours ⇒ one colour), `not_good_int_of_real_col`, the row bridge `row_6d3aebe42a5b_of`.
TICKS: the lemmas above. BREAK: without injectivity the `≠ 0` half fails (`cast_zmod2_kills`: ℤ → ZMod 2
sends the nonzero score value 2 to 0), so a fit found mod 2 says nothing either way. -/

namespace LayoutCast

open BigOperators

abbrev I := Fin 3
abbrev L := Option (Fin 3) × Bool

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The row's `fit`, over any commutative ring (byte for byte the hub's shape with `ℤ` replaced by `R`). -/
def fit (A : L → I → I → R) (r p : Fin 3 → ℕ) : Prop :=
  ∃ u v : I → R, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c, ∃ (a b : Fin 2 → I → R) (h : Fin 2 → R), ∀ i j,
      A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
      A (some c,true) i j = A (some c,false) i j +
        (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

/-- The row's `run`, over any commutative ring. -/
def run (A : L → I → I → R) (x : I → R) (w : List L) : I → R :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

/-- The row's score of colour `c` on word `w`. -/
def score (A B : L → I → I → R) (x y : I → R) (C : Fin 3 → I → I → R) (w : List L) (c : Fin 3) : R :=
  ∑ i, ∑ j, C c i j * run A x w i * run B y w.reverse j

/-- A common fit over `R` for the layout `(rA, pA, rB, pB)` on the tested words `W`. -/
def Good (R : Type*) [CommRing R] (rA pA rB pB : Fin 3 → ℕ) (W : List L → Prop) : Prop :=
  ∃ (A B : L → I → I → R) (x y : I → R) (C : Fin 3 → I → I → R),
    fit A rA pA ∧ fit B rB pB ∧
    ∀ w, W w → ∀ c : Fin 3, (score A B x y C w c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

/-- The same, for ONE colour test `c0` only. -/
def GoodCol (R : Type*) [CommRing R] (rA pA rB pB : Fin 3 → ℕ) (W : List L → Prop) (c0 : Fin 3) : Prop :=
  ∃ (A B : L → I → I → R) (x y : I → R) (C : Fin 3 → I → I → R),
    fit A rA pA ∧ fit B rB pB ∧
    ∀ w, W w → (score A B x y C w c0 ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c0)

theorem fit_map (f : R →+* S) {A : L → I → I → R} {r p : Fin 3 → ℕ} (hA : fit A r p) :
    fit (fun e i j => f (A e i j)) r p := by
  obtain ⟨u, v, h1, h2⟩ := hA
  refine ⟨fun i => f (u i), fun i => f (v i), fun i j => ?_, fun c => ?_⟩
  · beta_reduce
    rw [h1 i j, map_add, map_mul]
  · obtain ⟨a, b, hh, h3⟩ := h2 c
    refine ⟨fun k i => f (a k i), fun k i => f (b k i), fun k => f (hh k), fun i j => ⟨?_, ?_⟩⟩
    · beta_reduce
      rw [(h3 i j).1]
      simp only [Fin.sum_univ_two, map_add]
      split_ifs <;> simp
    · beta_reduce
      rw [(h3 i j).2]
      simp only [Fin.sum_univ_two, map_add, map_mul]
      split_ifs <;> simp

theorem run_map (f : R →+* S) (A : L → I → I → R) (x : I → R) (w : List L) :
    run (fun e i j => f (A e i j)) (fun i => f (x i)) w = fun i => f (run A x w i) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    change run (fun e i j => f (A e i j)) (fun i => ∑ j, f (A e i j) * f (x j)) w
      = fun i => f (run A (fun i => ∑ j, A e i j * x j) w i)
    have hx : (fun i => ∑ j, f (A e i j) * f (x j)) = fun i => f (∑ j, A e i j * x j) := by
      funext i; simp [map_sum, map_mul]
    rw [hx]
    exact ih _

theorem score_map (f : R →+* S) (A B : L → I → I → R) (x y : I → R) (C : Fin 3 → I → I → R)
    (w : List L) (c : Fin 3) :
    score (fun e i j => f (A e i j)) (fun e i j => f (B e i j)) (fun i => f (x i)) (fun i => f (y i))
      (fun c i j => f (C c i j)) w c = f (score A B x y C w c) := by
  unfold score
  rw [run_map, run_map]
  simp [map_sum, map_mul]

/-- An injective ring map carries a common fit to a common fit. -/
theorem good_map (f : R →+* S) (hf : Function.Injective f) {rA pA rB pB : Fin 3 → ℕ}
    {W : List L → Prop} : Good R rA pA rB pB W → Good S rA pA rB pB W := by
  rintro ⟨A, B, x, y, C, hA, hB, hw⟩
  refine ⟨fun e i j => f (A e i j), fun e i j => f (B e i j), fun i => f (x i), fun i => f (y i),
    fun c i j => f (C c i j), fit_map f hA, fit_map f hB, fun w hW c => ?_⟩
  rw [score_map, map_ne_zero_iff f hf]
  exact hw w hW c

theorem good_col {rA pA rB pB : Fin 3 → ℕ} {W : List L → Prop} (c0 : Fin 3) :
    Good R rA pA rB pB W → GoodCol R rA pA rB pB W c0 := by
  rintro ⟨A, B, x, y, C, hA, hB, hw⟩
  exact ⟨A, B, x, y, C, hA, hB, fun w hW => hw w hW c0⟩

/-- No common fit over ℚ ⇒ none over ℤ. -/
theorem not_good_int_of_rat {rA pA rB pB : Fin 3 → ℕ} {W : List L → Prop}
    (h : ¬ Good ℚ rA pA rB pB W) : ¬ Good ℤ rA pA rB pB W :=
  fun g => h (good_map (Int.castRingHom ℚ) Int.cast_injective g)

/-- No common fit over ℝ ⇒ none over ℤ. -/
theorem not_good_int_of_real {rA pA rB pB : Fin 3 → ℕ} {W : List L → Prop}
    (h : ¬ Good ℝ rA pA rB pB W) : ¬ Good ℤ rA pA rB pB W :=
  fun g => h (good_map (Int.castRingHom ℝ) Int.cast_injective g)

/-- The 2cd open step's shape: ONE colour test excluded over ℝ already settles the integer row. -/
theorem not_good_int_of_real_col {rA pA rB pB : Fin 3 → ℕ} {W : List L → Prop} (c0 : Fin 3)
    (h : ¬ GoodCol ℝ rA pA rB pB W c0) : ¬ Good ℤ rA pA rB pB W :=
  not_good_int_of_real (fun g => h (good_col c0 g))

/-- The tested words of the "blank-free triple" family (rows 6d3aebe42a5b, 9c2412d7d1b4, …). -/
def Wbf (w : List L) : Prop :=
  (w.filter fun e => e.1.isNone).length ≤ 1 ∧ (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none))

/-- Bridge: the exact statement of pnp row 6d3aebe42a5b follows from `¬ Good ℤ` for its layout. -/
theorem row_6d3aebe42a5b_of (h : ¬ Good ℤ ![1,1,1] ![1,1,1] ![1,1,1] ![0,0,0] Wbf) :
  let I := Fin 3
  let V := I → ℤ
  let M := I → I → ℤ
  let L := Option (Fin 3) × Bool
  let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
    ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
      A (some c,true) i j = A (some c,false) i j +
        (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
  ¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M),
    fit A ![1,1,1] ![1,1,1] ∧
    fit B ![1,1,1] ![0,0,0] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : Fin 3,
      ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro I V M L fit run hex
  obtain ⟨A, B, x, y, C, hA, hB, hw⟩ := hex
  exact h ⟨A, B, x, y, C, hA, hB, fun w hW c => hw w hW.1 hW.2 c⟩

/-- The same row from ONE colour test excluded over the reals. -/
theorem row_6d3aebe42a5b_of_real_col (c0 : Fin 3)
    (h : ¬ GoodCol ℝ ![1,1,1] ![1,1,1] ![1,1,1] ![0,0,0] Wbf c0) :
    ¬ Good ℤ ![1,1,1] ![1,1,1] ![1,1,1] ![0,0,0] Wbf :=
  not_good_int_of_real_col c0 h

/-- BREAK: injectivity is needed; ℤ → ZMod 2 kills the nonzero value 2. -/
theorem cast_zmod2_kills : (2 : ℤ) ≠ 0 ∧ (Int.castRingHom (ZMod 2)) 2 = 0 := by
  refine ⟨by norm_num, ?_⟩
  simp
  decide

/-! ### The converse (README 2cf open step): a rational common fit gives an integer common fit.
English: clear denominators by one positive integer `D` per object, then scale: `A ↦ D⁴·A`, `u, v ↦ D²·u, D²·v`,
`a_k ↦ D³·a_k, b_k ↦ D·b_k` for `k < p c` and `a_k ↦ D·a_k, b_k ↦ D³·b_k` otherwise, `h ↦ D·h`. Every fit equation is
the old one times `D⁴` (each `h_k` sits in only ONE factor of the third equation, since its two ranges `p c ≤ k`
and `k < p c` are disjoint, so `h_k` can absorb one `D`); `run` scales by `D⁴^|w|·D`, the score by a nonzero
constant, so `score ≠ 0` is unchanged. -/

/-- One positive integer clears the denominators of finitely many rationals. -/
theorem exists_den {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * f i = z := by
  refine ⟨∏ i, (f i).den, Finset.prod_pos (fun i _ => (f i).den_pos), fun i => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
  refine ⟨m * (f i).num, ?_⟩
  rw [hm]; push_cast
  rw [mul_comm ((f i).den : ℚ) _, mul_assoc, Rat.den_mul_eq_num]

theorem int_dvd {q : ℚ} {d D : ℕ} (h : ∃ z : ℤ, (d : ℚ) * q = z) (hd : d ∣ D) (n : ℕ) :
    ∃ z : ℤ, (D : ℚ) ^ (n + 1) * q = z := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨m, rfl⟩ := hd
  refine ⟨(d * m : ℕ) ^ n * m * z, ?_⟩
  push_cast; rw [← hz]; ring

/-- The integer that a rational equals (0 if none). -/
def zl (q : ℚ) : ℤ := q.num

theorem zl_spec {q : ℚ} (h : ∃ z : ℤ, q = z) : ((zl q : ℤ) : ℚ) = q := by
  obtain ⟨z, rfl⟩ := h; simp [zl]

theorem int_of {q : ℚ} {d D : ℕ} (h : ∃ z : ℤ, (d : ℚ) * q = z) (hd : d ∣ D) (n : ℕ) :
    ((zl ((D : ℚ) ^ (n + 1) * q) : ℤ) : ℚ) = (D : ℚ) ^ (n + 1) * q := by
  obtain ⟨z, hz⟩ := int_dvd h hd n
  exact zl_spec ⟨z, hz⟩

/-- A rational fit, scaled by `D⁴`, is an integer fit. -/
theorem fit_int {A : L → I → I → ℚ} {r p : Fin 3 → ℕ} (hA : fit A r p) :
    ∃ (D : ℕ) (A' : L → I → I → ℤ), 0 < D ∧ (∀ e i j, (A' e i j : ℚ) = (D : ℚ) ^ 4 * A e i j) ∧ fit A' r p := by
  obtain ⟨u, v, h1, h2⟩ := hA
  choose a b hh h3 using h2
  obtain ⟨d1, p1, q1⟩ := exists_den (fun t : L × I × I => A t.1 t.2.1 t.2.2)
  obtain ⟨d2, p2, q2⟩ := exists_den u
  obtain ⟨d3, p3, q3⟩ := exists_den v
  obtain ⟨d4, p4, q4⟩ := exists_den (fun t : Fin 3 × Fin 2 × I => a t.1 t.2.1 t.2.2)
  obtain ⟨d5, p5, q5⟩ := exists_den (fun t : Fin 3 × Fin 2 × I => b t.1 t.2.1 t.2.2)
  obtain ⟨d6, p6, q6⟩ := exists_den (fun t : Fin 3 × Fin 2 => hh t.1 t.2)
  set D := d1 * d2 * d3 * d4 * d5 * d6 with hD
  have hD0 : 0 < D := by positivity
  have k1 : d1 ∣ D := ⟨d2 * d3 * d4 * d5 * d6, by rw [hD]; ring⟩
  have k2 : d2 ∣ D := ⟨d1 * d3 * d4 * d5 * d6, by rw [hD]; ring⟩
  have k3 : d3 ∣ D := ⟨d1 * d2 * d4 * d5 * d6, by rw [hD]; ring⟩
  have k4 : d4 ∣ D := ⟨d1 * d2 * d3 * d5 * d6, by rw [hD]; ring⟩
  have k5 : d5 ∣ D := ⟨d1 * d2 * d3 * d4 * d6, by rw [hD]; ring⟩
  have k6 : d6 ∣ D := ⟨d1 * d2 * d3 * d4 * d5, by rw [hD]; ring⟩
  have eA : ∀ e i j, ((zl ((D : ℚ) ^ (3 + 1) * A e i j) : ℤ) : ℚ) = (D : ℚ) ^ (3 + 1) * A e i j :=
    fun e i j => int_of (q1 (e, i, j)) k1 3
  have eu : ∀ i, ((zl ((D : ℚ) ^ (1 + 1) * u i) : ℤ) : ℚ) = (D : ℚ) ^ (1 + 1) * u i :=
    fun i => int_of (q2 i) k2 1
  have ev : ∀ i, ((zl ((D : ℚ) ^ (1 + 1) * v i) : ℤ) : ℚ) = (D : ℚ) ^ (1 + 1) * v i :=
    fun i => int_of (q3 i) k3 1
  have ea : ∀ n c k i, ((zl ((D : ℚ) ^ (n + 1) * a c k i) : ℤ) : ℚ) = (D : ℚ) ^ (n + 1) * a c k i :=
    fun n c k i => int_of (q4 (c, k, i)) k4 n
  have eb : ∀ n c k i, ((zl ((D : ℚ) ^ (n + 1) * b c k i) : ℤ) : ℚ) = (D : ℚ) ^ (n + 1) * b c k i :=
    fun n c k i => int_of (q5 (c, k, i)) k5 n
  have eh : ∀ c k, ((zl ((D : ℚ) ^ (0 + 1) * hh c k) : ℤ) : ℚ) = (D : ℚ) ^ (0 + 1) * hh c k :=
    fun c k => int_of (q6 (c, k)) k6 0
  refine ⟨D, fun e i j => zl ((D : ℚ) ^ (3 + 1) * A e i j), hD0, fun e i j => eA e i j, ?_⟩
  refine ⟨fun i => zl ((D : ℚ) ^ (1 + 1) * u i), fun i => zl ((D : ℚ) ^ (1 + 1) * v i),
    fun i j => ?_, fun c => ?_⟩
  · apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_add, Int.cast_mul, eA, eu, ev]
    rw [h1 i j]; ring
  · refine ⟨fun k i => zl ((D : ℚ) ^ ((if k.val < p c then 2 else 0) + 1) * a c k i),
      fun k i => zl ((D : ℚ) ^ ((if k.val < p c then 0 else 2) + 1) * b c k i),
      fun k => zl ((D : ℚ) ^ (0 + 1) * hh c k), fun i j => ⟨?_, ?_⟩⟩
    · apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ite, Int.cast_zero, eA, ea, eb,
        Fin.sum_univ_two]
      rw [(h3 c i j).1]
      simp only [Fin.sum_univ_two]
      split_ifs <;> (try simp only [Fin.val_zero, Fin.val_one, Fin.isValue] at *) <;> first | ring1 | (exfalso; omega)
    · apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ite, Int.cast_zero, eA, ea, eb, eh, eu, ev,
        Fin.sum_univ_two]
      rw [(h3 c i j).2, (h3 c i j).1]
      simp only [Fin.sum_univ_two]
      split_ifs <;> (try simp only [Fin.val_zero, Fin.val_one, Fin.isValue] at *) <;> first | ring1 | (exfalso; omega)

theorem run_scale (A : L → I → I → ℚ) (x : I → ℚ) (lam mu : ℚ) (w : List L) :
    run (fun e i j => lam * A e i j) (fun i => mu * x i) w = fun i => lam ^ w.length * mu * run A x w i := by
  induction w generalizing x mu with
  | nil => funext i; simp [run]
  | cons e w ih =>
    change run (fun e i j => lam * A e i j) (fun i => ∑ j, lam * A e i j * (mu * x j)) w
      = fun i => lam ^ (w.length + 1) * mu * run A (fun i => ∑ j, A e i j * x j) w i
    have hx : (fun i => ∑ j, lam * A e i j * (mu * x j)) = fun i => (lam * mu) * ∑ j, A e i j * x j := by
      funext i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hx, ih]; funext i; ring

/-- **The converse of `not_good_int_of_rat`**: a rational common fit gives an integer one. -/
theorem good_int_of_rat {rA pA rB pB : Fin 3 → ℕ} {W : List L → Prop}
    (g : Good ℚ rA pA rB pB W) : Good ℤ rA pA rB pB W := by
  obtain ⟨A, B, x, y, C, hA, hB, hw⟩ := g
  obtain ⟨DA, A', hDA, eA, fA⟩ := fit_int hA
  obtain ⟨DB, B', hDB, eB, fB⟩ := fit_int hB
  obtain ⟨dx, px, qx⟩ := exists_den x
  obtain ⟨dy, py, qy⟩ := exists_den y
  obtain ⟨dC, pC, qC⟩ := exists_den (fun t : Fin 3 × I × I => C t.1 t.2.1 t.2.2)
  have ex : ∀ i, ((zl ((dx : ℚ) ^ (0 + 1) * x i) : ℤ) : ℚ) = (dx : ℚ) ^ (0 + 1) * x i :=
    fun i => int_of (qx i) dvd_rfl 0
  have ey : ∀ i, ((zl ((dy : ℚ) ^ (0 + 1) * y i) : ℤ) : ℚ) = (dy : ℚ) ^ (0 + 1) * y i :=
    fun i => int_of (qy i) dvd_rfl 0
  have eC : ∀ c i j, ((zl ((dC : ℚ) ^ (0 + 1) * C c i j) : ℤ) : ℚ) = (dC : ℚ) ^ (0 + 1) * C c i j :=
    fun c i j => int_of (qC (c, i, j)) dvd_rfl 0
  refine ⟨A', B', fun i => zl ((dx : ℚ) ^ (0 + 1) * x i), fun i => zl ((dy : ℚ) ^ (0 + 1) * y i),
    fun c i j => zl ((dC : ℚ) ^ (0 + 1) * C c i j), fA, fB, fun w hW c => ?_⟩
  rw [← hw w hW c]
  have key : ((score A' B' (fun i => zl ((dx : ℚ) ^ (0 + 1) * x i)) (fun i => zl ((dy : ℚ) ^ (0 + 1) * y i))
      (fun c i j => zl ((dC : ℚ) ^ (0 + 1) * C c i j)) w c : ℤ) : ℚ)
      = ((dC : ℚ) ^ (0 + 1) * (((DA : ℚ) ^ 4) ^ w.length * (dx : ℚ) ^ (0 + 1)) *
          (((DB : ℚ) ^ 4) ^ w.reverse.length * (dy : ℚ) ^ (0 + 1))) * score A B x y C w c := by
    have hs := score_map (Int.castRingHom ℚ) A' B' (fun i => zl ((dx : ℚ) ^ (0 + 1) * x i))
      (fun i => zl ((dy : ℚ) ^ (0 + 1) * y i)) (fun c i j => zl ((dC : ℚ) ^ (0 + 1) * C c i j)) w c
    simp only [Int.coe_castRingHom] at hs
    rw [← hs]
    simp only [eA, eB, ex, ey, eC]
    unfold score
    rw [run_scale, run_scale]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hne : ((dC : ℚ) ^ (0 + 1) * (((DA : ℚ) ^ 4) ^ w.length * (dx : ℚ) ^ (0 + 1)) *
          (((DB : ℚ) ^ 4) ^ w.reverse.length * (dy : ℚ) ^ (0 + 1))) ≠ 0 := by
    have : (0:ℚ) < DA := by exact_mod_cast hDA
    have : (0:ℚ) < DB := by exact_mod_cast hDB
    have : (0:ℚ) < dx := by exact_mod_cast px
    have : (0:ℚ) < dy := by exact_mod_cast py
    have : (0:ℚ) < dC := by exact_mod_cast pC
    positivity
  constructor
  · intro h0 h1; apply h0; apply Int.cast_injective (α := ℚ); rw [key, h1]; simp
  · intro h0 h1; apply h0
    have := congrArg (fun z : ℤ => (z : ℚ)) h1
    simp only [key, Int.cast_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hne

/-- So for this family "give a common fit" and "prove exclusion" can both be argued over ℚ. -/
theorem good_int_iff_rat {rA pA rB pB : Fin 3 → ℕ} {W : List L → Prop} :
    Good ℤ rA pA rB pB W ↔ Good ℚ rA pA rB pB W :=
  ⟨good_map (Int.castRingHom ℚ) Int.cast_injective, good_int_of_rat⟩

end LayoutCast

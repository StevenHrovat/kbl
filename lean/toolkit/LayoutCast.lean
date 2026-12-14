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
fit by clearing denominators) is NOT proved here; it is the open step for the "give a common fit" side.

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

end LayoutCast

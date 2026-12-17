import Mathlib

/-!
# PairFactor: row de6f1b129e77, every state of a pair system is one outer product (lean/toolkit/README 2fx)

Created with AI assistance (hunt/2026-12-17-0130, council run-0130-1217, Celestia).

Row de6f1b129e77 (parent 964c34c2548e) assumes pairSys T x: the start x is an outer product
u ⊗ v, and every gate T b e acts as A ⊗ B on outer products (tens false). The definitions below
copy the row's lets (outer, go, st, pairSys) word for word as defs. Theorem st_outer: for every word w,
st T x w is again an outer product a ⊗ b. This is step (1) of the split proposed in the row's recorded
dead end (states factor as outer products). A tool, not a proof of the row.
-/

namespace PairFactor

abbrev I := Fin 3
abbrev L := Option I × Bool
abbrev W := List L
abbrev V := Fin 9 → ℚ
abbrev R := Bool → L → V →ₗ[ℚ] V
abbrev E := I → ℚ
abbrev U := E →ₗ[ℚ] E
abbrev J := V →ₗ[ℚ] V

def idx : (I × I) ≃ Fin 9 := finProdFinEquiv
def outer (x y : E) (i : Fin 9) : ℚ := x (idx.symm i).1 * y (idx.symm i).2
def prodV (b : Bool) (x y : E) : V := if b then outer y x else outer x y
def tens (b : Bool) (K : J) (A B : U) : Prop := ∀ x y : E, K (prodV b x y) = prodV b (A x) (B y)
def go (T : R) (b : Bool) (u : V) (w : W) : Bool × V := w.foldl (fun z e ↦ (!z.1, T z.1 e z.2)) (b,u)
def st (T : R) (x : V) (w : W) : V := (go T false x w).2
def pairSys (T : R) (x : V) : Prop := (∃ u v, x = outer u v) ∧ ∀ b e, ∃ A B, tens false (T b e) A B

theorem go_outer (T : R) (hT : ∀ b e, ∃ A B, tens false (T b e) A B) :
    ∀ (w : W) (b : Bool) (u v : E), ∃ a c : E, (go T b (outer u v) w).2 = outer a c := by
  intro w
  induction w with
  | nil => intro b u v; exact ⟨u, v, rfl⟩
  | cons e w ih =>
    intro b u v
    obtain ⟨A, B, hAB⟩ := hT b e
    have h1 : T b e (outer u v) = outer (A u) (B v) := by
      have := hAB u v
      simpa [prodV] using this
    have h2 : go T b (outer u v) (e :: w) = go T (!b) (T b e (outer u v)) w := by
      simp [go, List.foldl_cons]
    rw [h2, h1]
    exact ih (!b) (A u) (B v)

theorem st_outer (T : R) (x : V) (h : pairSys T x) (w : W) : ∃ a c : E, st T x w = outer a c := by
  obtain ⟨⟨u, v, rfl⟩, hT⟩ := h
  exact go_outer T hT w false u v

end PairFactor

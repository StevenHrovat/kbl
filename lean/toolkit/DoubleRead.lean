import Mathlib

/-!
# DoubleRead: the stable-branch rows read the word twice (lean/toolkit/README 2fs)

Created with AI assistance (hunt/2026-12-16-2302, council run-2302-1216, Celestia).

The rows 4557de073393, a4cc14ff9825, df64bfe00549 and 80d14b8931f7 define
`F i w = C i (w.foldl A x) (w.reverse.foldl B y)`: the A side reads w forwards and the B side
reads it backwards. This file proves that the B side, seen through the covector `C i (A_w x)`,
is again a forward read of w, by the dual maps `c ↦ c ∘ B a`. So `F i w` is a forward read of w on V,
then the map `C i`, then a second forward read of the same w on the dual of W: a doubled word
`w · w`. This is a tool and a reading aid, not a proof of any row.
-/

namespace DoubleRead

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {L : Type*}

/-- Forward read of a word on covectors of W: first letter innermost, as in the rows. -/
def dualRead (B : L → W →ₗ[K] W) (c : W →ₗ[K] K) (w : List L) : W →ₗ[K] K :=
  w.foldl (fun c a => c ∘ₗ B a) c

/-- A backward read of w on W, tested by a covector, is a forward read of w on covectors. -/
theorem rev_read (B : L → W →ₗ[K] W) :
    ∀ (w : List L) (c : W →ₗ[K] K) (y : W),
      c (w.reverse.foldl (fun t a => B a t) y) = dualRead B c w y
  | [], _, _ => rfl
  | a :: w, c, y => by
    rw [List.reverse_cons, List.foldl_append]
    have ih := rev_read B w (c ∘ₗ B a) y
    simp only [List.foldl_cons, List.foldl_nil, dualRead] at ih ⊢
    rw [← ih, LinearMap.comp_apply]

/-- The rows' F, read twice: forward on V, then `C`, then forward again on the dual of W. -/
theorem F_double (A : L → V →ₗ[K] V) (B : L → W →ₗ[K] W) (C : V →ₗ[K] W →ₗ[K] K)
    (x : V) (y : W) (w : List L) :
    C (w.foldl (fun t a => A a t) x) (w.reverse.foldl (fun t a => B a t) y) =
      dualRead B (C (w.foldl (fun t a => A a t) x)) w y :=
  rev_read B w _ y

/-- The same identity at the rows' own types (m, n, `I = Fin 3`, `L = I × Bool`). -/
theorem row_F_double (m n : ℕ) (K : Type) [Field K]
    (A : Fin 3 × Bool → Module.End K (Fin m → K)) (B : Fin 3 × Bool → Module.End K (Fin n → K))
    (x : Fin m → K) (y : Fin n → K) (C : Fin 3 → (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (i : Fin 3) (w : List (Fin 3 × Bool)) :
    C i (w.foldl (fun t a => A a t) x) (w.reverse.foldl (fun t a => B a t) y) =
      dualRead B (C i (w.foldl (fun t a => A a t) x)) w y :=
  F_double A B (C i) x y w

/-- Break test: with commuting B letters (the rows' hypothesis 4 holds only for the `true`
letters), the dual read is the plain forward composition read backwards, so order matters only
through the non-commuting (`false`) letters. Stated for a two-letter word. -/
theorem two_letter (B : L → W →ₗ[K] W) (c : W →ₗ[K] K) (a b : L) (y : W) :
    dualRead B c [a, b] y = c (B a (B b y)) := rfl

end DoubleRead

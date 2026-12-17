import Mathlib

/-!
# StableRankOne: the rank-one clause of row 3131a1c17480 splits `R i w ≠ 0` into two one-sided tests

Created with AI assistance (pnp/2026-12-17-0626, council run-0626-1217, Celestia).
A tool, not a proof of the row. Read from the row's own clauses (og show, 06:3x CET 2026-12-17):
* `(∀ (s s' : V) (t t' : W), C i s (Q t) * C i s' (Q t') = C i s (Q t') * C i s' (Q t))` (rank-one clause),
* `(∀ i : I, F i (d z ++ (i,false) :: d z) ≠ 0)` (base word), and
* `R := fun i w => F i (d z ++ (i,false) :: w)`.
Over plain functions (the row's `A a`, `B a` coerced to functions; `c s t := C i s (Q t)`).
-/

namespace StableRankOne

/-- Rank-one nonvanishing split: if `c` satisfies the 2×2 minor identity and is nonzero at a
base pair `(s0, t0)`, then `c s t ≠ 0` iff both one-sided values are nonzero. -/
theorem rank_one_ne_zero_iff {K S T : Type*} [Field K] (c : S → T → K)
    (h : ∀ s s' t t', c s t * c s' t' = c s t' * c s' t)
    (s0 : S) (t0 : T) (h0 : c s0 t0 ≠ 0) (s : S) (t : T) :
    c s t ≠ 0 ↔ (c s t0 ≠ 0 ∧ c s0 t ≠ 0) := by
  have e := h s s0 t t0
  constructor
  · intro hst
    have : c s t * c s0 t0 ≠ 0 := mul_ne_zero hst h0
    rw [e] at this
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  · rintro ⟨h1, h2⟩
    have : c s t0 * c s0 t ≠ 0 := mul_ne_zero h1 h2
    rw [← e] at this
    exact left_ne_zero_of_mul this

/-- V side of `F i (p ++ a :: w)`: run `p`, then `a`, then `w`. -/
theorem foldl_left {L V : Type*} (A : L → V → V) (p w : List L) (a : L) (x : V) :
    (p ++ a :: w).foldl (fun t b => A b t) x
      = w.foldl (fun t b => A b t) (A a (p.foldl (fun t b => A b t) x)) := by
  simp [List.foldl_append]

/-- W side of `F i (p ++ a :: w)`: the reversed word ends with `p.reverse`, so the W argument
is always the `p`-run (the row's `Q` when `p = d z`) applied to something. -/
theorem foldl_right {L W : Type*} (B : L → W → W) (p w : List L) (a : L) (y : W) :
    (p ++ a :: w).reverse.foldl (fun t b => B b t) y
      = p.reverse.foldl (fun t b => B b t) (B a (w.reverse.foldl (fun t b => B b t) y)) := by
  simp [List.reverse_append, List.foldl_append]

/-- Row-level form. With `P`, `Q` the `p`-runs on the two sides and `c i s t := C i s (Q t)`
rank one (the row's clause) and the base word `p ++ a :: p` nonzero (the row's base clause),
`R w := F (p ++ a :: w)` is nonzero iff a V-side test and a W-side test both hold, each a
one-sided linear run: `C (w-run (A a (P x))) (Q t0) ≠ 0` and `C s0 (Q (B a (w-reverse-run y))) ≠ 0`,
with base pair `s0 := P (A a (P x))`, `t0 := B a (Q' y)` (here `Q'` is the plain `p`-reverse run). -/
theorem split_R {K L V W : Type*} [Field K] (A : L → V → V) (B : L → W → W) (C : V → W → K)
    (x : V) (y : W) (p : List L) (a : L)
    (hrank : ∀ (s s' : V) (t t' : W),
      C s (p.reverse.foldl (fun u b => B b u) t) * C s' (p.reverse.foldl (fun u b => B b u) t')
        = C s (p.reverse.foldl (fun u b => B b u) t') * C s' (p.reverse.foldl (fun u b => B b u) t))
    (hbase : C ((p ++ a :: p).foldl (fun t b => A b t) x)
               ((p ++ a :: p).reverse.foldl (fun t b => B b t) y) ≠ 0)
    (w : List L) :
    C ((p ++ a :: w).foldl (fun t b => A b t) x) ((p ++ a :: w).reverse.foldl (fun t b => B b t) y) ≠ 0
      ↔ (C (w.foldl (fun t b => A b t) (A a (p.foldl (fun t b => A b t) x)))
            (p.reverse.foldl (fun u b => B b u) (B a (p.reverse.foldl (fun t b => B b t) y))) ≠ 0
         ∧ C (p.foldl (fun t b => A b t) (A a (p.foldl (fun t b => A b t) x)))
            (p.reverse.foldl (fun u b => B b u) (B a (w.reverse.foldl (fun t b => B b t) y))) ≠ 0) := by
  set Q := fun t : W => p.reverse.foldl (fun u b => B b u) t
  let c : V → W → K := fun s t => C s (Q t)
  have hc : ∀ s s' t t', c s t * c s' t' = c s t' * c s' t := fun s s' t t' => hrank s s' t t'
  rw [foldl_left, foldl_right] at hbase ⊢
  exact rank_one_ne_zero_iff c hc _ _ hbase _ _

end StableRankOne

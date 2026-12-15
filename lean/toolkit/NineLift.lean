import Mathlib

/-! Pre-solve for pnp row f07596b9c3f5 (lead-minted, owner lead-equal, parent 627edd6d8708; pnp desk,
council run-0530-1215, pnp/2026-12-15-0532, Celestia executor, no worker ask). Created with AI assistance.
English: in `ZMod 27`, if `3u = 3v + 9r` then `9(n u + s u^2) = 9(n v + s v^2)`: a multiple-of-nine change of the
first factor cannot change its weighted contribution.
Route (Mathlib only): (1) `nine_eq`: multiply the hypothesis by 3; `27 = 0` in `ZMod 27`, so `9u = 9v`;
(2) the difference `9(nu + su^2) - 9(nv + sv^2) = (9u - 9v)(n + s(u + v))` by `ring`, which is `0` by (1).
Brick: the accepted rest aac221a3c8e0 is the `r = 0` case; this file re-proves the general case on its own (no OG
import). Break attempt: with `3` in place of `9` in the conclusion it fails (`n = 1, s = 0, u = 3, v = 0, r = 1`:
`3u = 9 = 3v + 9r`, but `3u = 9 ≠ 0 = 3v`), so the factor 9 is the step that carries it. -/

namespace Row0759

lemma nine_eq (u v r : ZMod 27) (h : 3*u = 3*v+9*r) : 9*u = 9*v := by
  have h27 : (27 : ZMod 27) = 0 := by decide
  have : 9*u = 9*v + 27*r := by
    calc 9*u = 3*(3*u) := by ring
      _ = 3*(3*v+9*r) := by rw [h]
      _ = 9*v + 27*r := by ring
  rw [this, h27, zero_mul, add_zero]

lemma main (n s u v r : ZMod 27) (h : 3*u = 3*v+9*r) :
    9*(n*u+s*u^2) = 9*(n*v+s*v^2) := by
  have h9 := nine_eq u v r h
  have key : 9*(n*u+s*u^2) - 9*(n*v+s*v^2) = (9*u - 9*v)*(n + s*(u+v)) := by ring
  rw [h9, sub_self, zero_mul] at key
  exact sub_eq_zero.mp key

end Row0759

theorem t_f07596b9c3f5 :
  let R := ZMod 27
  ∀ n s u v r : R, 3*u = 3*v+9*r → 9*(n*u+s*u^2) = 9*(n*v+s*v^2)
 := by
  intro R n s u v r h
  exact Row0759.main n s u v r h

#print axioms t_f07596b9c3f5

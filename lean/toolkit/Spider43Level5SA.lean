import Mathlib

/-!
DMP / PDL IM frame (hunt/2026-12-19-2229, Celestia):
- COUNT: 1 theorem matching task 1fdd2d081eec verbatim; 194 (d2, color-partition) orbit
  representatives, 167 marginal-consistency equations with exact integer multipliers,
  6 nonnegative slack orbits (y = [120, 168, 302, 56, 604, 56]), and normalization on
  the central star (0, 1, 4, 7, 10) of Spider(4,3).
- WHY-LINKS: Every S_3- and d2-invariant, proper, marginally consistent Level-5
  Sherali-Adams pseudo-distribution mu on Spider(4,3) assigns one nonnegative integer
  val(k) to each orbit k < 194. The 167 marginal-consistency equations give L_i - R_i = 0,
  normalization gives sum_{idx < 243} termVal = D, and the exact integer Farkas combination
  cancels all 194 orbit coefficients leaving 0 = D + sum y_j * val(k_j) >= D > 0.
- TICKS: Finite certificate checked by decide (d2 table, orbit invariance, properness,
  distinctness, and exact integer cancellation), plus a compact soundness proof.
- BREAK FIRST: Every boolean check is proved sound with respect to the exact Lean
  propositions in the statement; no native_decide, no sorry, standard axioms only.
-/

namespace Spider43SA

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private def adjDirN (a b : Nat) : Bool :=
  (a == 0 && (b == 1 || b == 4 || b == 7 || b == 10)) ||
  (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 4 && b == 5) || (a == 5 && b == 6) ||
  (a == 7 && b == 8) || (a == 8 && b == 9) ||
  (a == 10 && b == 11) || (a == 11 && b == 12)

private def adjN (u v : Fin 13) : Bool := adjDirN u.val v.val || adjDirN v.val u.val

private def d2N (u v : Fin 13) : Nat :=
  if u.val == v.val then 0
  else if adjN u v then 1
  else if (List.finRange 13).any (fun w => adjN u w && adjN w v) then 2
  else 3

private def decode5N (idx : Fin 243) (i : Fin 5) : Fin 3 :=
  ⟨(idx.val / 3 ^ i.val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩

private def d2Fast (u v : Fin 13) : Nat :=
  match u.val with
  | 0 => match v.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 1 | 8 => 2 | 9 => 3 | 10 => 1 | 11 => 2 | 12 => 3 | _ => 3
  | 1 => match v.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 2 | 8 => 3 | 9 => 3 | 10 => 2 | 11 => 3 | 12 => 3 | _ => 3
  | 2 => match v.val with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3 | _ => 3
  | 3 => match v.val with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3 | _ => 3
  | 4 => match v.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 3 | 9 => 3 | 10 => 2 | 11 => 3 | 12 => 3 | _ => 3
  | 5 => match v.val with | 0 => 2 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 1 | 5 => 0 | 6 => 1 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3 | _ => 3
  | 6 => match v.val with | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 1 | 6 => 0 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3 | _ => 3
  | 7 => match v.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 0 | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 3 | _ => 3
  | 8 => match v.val with | 0 => 2 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 1 | 8 => 0 | 9 => 1 | 10 => 3 | 11 => 3 | 12 => 3 | _ => 3
  | 9 => match v.val with | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 2 | 8 => 1 | 9 => 0 | 10 => 3 | 11 => 3 | 12 => 3 | _ => 3
  | 10 => match v.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 2 | 8 => 3 | 9 => 3 | 10 => 0 | 11 => 1 | 12 => 2 | _ => 3
  | 11 => match v.val with | 0 => 2 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 1 | 11 => 0 | 12 => 1 | _ => 3
  | 12 => match v.val with | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 2 | 11 => 1 | 12 => 0 | _ => 3
  | _ => 3

private theorem d2N_eq_d2Fast : ∀ u v : Fin 13, d2N u v = d2Fast u v := by decide

private structure T5 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat

private structure T4 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat

private inductive TermCert where
  | zero
  | orb (k : Nat) (pi : T5)

private structure Rep where
  vs : T5
  cs : T5

private structure EqCert where
  mult : Int
  vs4 : T4
  cs4 : T4
  w1 : Nat
  w2 : Nat
  c10 : TermCert
  c11 : TermCert
  c12 : TermCert
  c20 : TermCert
  c21 : TermCert
  c22 : TermCert

private def get5 (t : T5) (i : Fin 5) : Nat :=
  match i.val with
  | 0 => t.a0 | 1 => t.a1 | 2 => t.a2 | 3 => t.a3 | _ => t.a4

private def get4 (t : T4) (i : Fin 5) (last : Nat) : Nat :=
  match i.val with
  | 0 => t.a0 | 1 => t.a1 | 2 => t.a2 | 3 => t.a3 | _ => last

private def toV5 (t : T5) (i : Fin 5) : Fin 13 := ⟨get5 t i % 13, Nat.mod_lt _ (by decide)⟩
private def toC5 (t : T5) (i : Fin 5) : Fin 3 := ⟨get5 t i % 3, Nat.mod_lt _ (by decide)⟩
private def toP5 (t : T5) (i : Fin 5) : Fin 5 := ⟨get5 t i % 5, Nat.mod_lt _ (by decide)⟩

private def toV4w (t : T4) (w : Nat) (i : Fin 5) : Fin 13 := ⟨get4 t i w % 13, Nat.mod_lt _ (by decide)⟩
private def toC4w (t : T4) (cw : Fin 3) (i : Fin 5) : Fin 3 :=
  if i.val == 4 then cw else ⟨get4 t i 0 % 3, Nat.mod_lt _ (by decide)⟩

private def repsArr : Array Rep := #[
  ⟨⟨0,1,2,3,4⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨0,1,2,3,4⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,0,1,0⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,1,2,3,6⟩, ⟨0,1,0,1,0⟩⟩,
  ⟨⟨0,1,2,3,4⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,0,2,0⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨0,1,2,3,6⟩, ⟨0,1,0,2,0⟩⟩,
  ⟨⟨0,1,2,3,6⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨0,1,2,3,6⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨0,1,2,3,4⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨0,1,2,3,4⟩, ⟨0,1,2,0,2⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,2,0,0⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,2,0,2⟩⟩,
  ⟨⟨0,1,2,3,6⟩, ⟨0,1,2,0,0⟩⟩,
  ⟨⟨0,1,2,3,6⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨0,1,2,3,4⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,2,1,0⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨0,1,2,3,5⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,1,2,4,7⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨0,1,2,4,7⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,1,2,4,7⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,0,2,0⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨0,1,2,4,7⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨0,1,2,4,7⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,1,2,4,7⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,2,2,0⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,2,2,1⟩⟩,
  ⟨⟨0,1,2,4,8⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,0,0,1⟩⟩,
  ⟨⟨0,1,2,5,6⟩, ⟨0,1,0,1,0⟩⟩,
  ⟨⟨0,1,2,5,6⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,1,2,5,8⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨0,1,2,5,8⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,0,1,0⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,1,2,5,6⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨0,1,2,5,8⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,0,2,0⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨0,1,2,5,8⟩, ⟨0,1,2,0,2⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,2,0,0⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨0,1,2,5,6⟩, ⟨0,1,2,1,0⟩⟩,
  ⟨⟨0,1,2,5,6⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,1,2,5,8⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨0,1,2,5,8⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,2,1,0⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,1,2,5,6⟩, ⟨0,1,2,2,1⟩⟩,
  ⟨⟨0,1,2,5,8⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,2,2,0⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,2,2,1⟩⟩,
  ⟨⟨0,1,2,5,9⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨0,1,2,6,9⟩, ⟨0,1,0,0,0⟩⟩,
  ⟨⟨0,1,2,6,9⟩, ⟨0,1,0,0,1⟩⟩,
  ⟨⟨0,1,2,6,9⟩, ⟨0,1,2,0,0⟩⟩,
  ⟨⟨0,1,2,6,9⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨0,1,3,4,7⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,1,3,4,7⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨0,1,3,4,7⟩, ⟨0,1,1,1,2⟩⟩,
  ⟨⟨0,1,3,4,8⟩, ⟨0,1,1,1,0⟩⟩,
  ⟨⟨0,1,3,4,7⟩, ⟨0,1,1,2,2⟩⟩,
  ⟨⟨0,1,3,4,8⟩, ⟨0,1,1,2,0⟩⟩,
  ⟨⟨0,1,3,4,8⟩, ⟨0,1,1,2,1⟩⟩,
  ⟨⟨0,1,3,4,8⟩, ⟨0,1,1,2,2⟩⟩,
  ⟨⟨0,1,3,4,7⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,1,3,4,7⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨0,1,3,4,8⟩, ⟨0,1,2,2,0⟩⟩,
  ⟨⟨0,1,3,4,8⟩, ⟨0,1,2,2,1⟩⟩,
  ⟨⟨0,1,3,4,8⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,0,0,1⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,0,0,2⟩⟩,
  ⟨⟨0,1,3,5,8⟩, ⟨0,1,0,0,0⟩⟩,
  ⟨⟨0,1,3,5,8⟩, ⟨0,1,0,0,1⟩⟩,
  ⟨⟨0,1,3,5,8⟩, ⟨0,1,0,0,2⟩⟩,
  ⟨⟨0,1,3,5,9⟩, ⟨0,1,0,0,0⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,0,1,0⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,0,2,0⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,1,0,1⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,1,0,2⟩⟩,
  ⟨⟨0,1,3,5,8⟩, ⟨0,1,1,1,1⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,1,2,0⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,1,2,1⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,2,0,2⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,2,1,0⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,2,2,0⟩⟩,
  ⟨⟨0,1,3,5,6⟩, ⟨0,1,2,2,1⟩⟩,
  ⟨⟨0,1,3,5,8⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨0,1,3,5,9⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨0,1,3,6,9⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨0,1,3,6,9⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨0,1,4,7,10⟩, ⟨0,1,1,1,1⟩⟩,
  ⟨⟨0,1,4,7,10⟩, ⟨0,1,1,1,2⟩⟩,
  ⟨⟨0,1,4,7,11⟩, ⟨0,1,1,1,1⟩⟩,
  ⟨⟨0,1,4,7,11⟩, ⟨0,1,1,1,2⟩⟩,
  ⟨⟨0,1,4,7,10⟩, ⟨0,1,1,2,2⟩⟩,
  ⟨⟨0,1,4,7,11⟩, ⟨0,1,1,2,0⟩⟩,
  ⟨⟨0,1,4,7,11⟩, ⟨0,1,1,2,1⟩⟩,
  ⟨⟨0,1,4,7,11⟩, ⟨0,1,1,2,2⟩⟩,
  ⟨⟨0,1,4,8,11⟩, ⟨0,1,1,2,2⟩⟩,
  ⟨⟨0,1,4,8,9⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,1,4,8,11⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨0,1,5,6,8⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨0,1,5,6,9⟩, ⟨0,1,1,0,0⟩⟩,
  ⟨⟨0,1,5,6,9⟩, ⟨0,1,1,2,0⟩⟩,
  ⟨⟨0,1,5,6,9⟩, ⟨0,1,1,2,1⟩⟩,
  ⟨⟨0,1,5,6,8⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨0,1,5,6,9⟩, ⟨0,1,2,1,0⟩⟩,
  ⟨⟨0,2,3,5,6⟩, ⟨0,0,1,1,2⟩⟩,
  ⟨⟨0,2,3,5,8⟩, ⟨0,0,1,1,1⟩⟩,
  ⟨⟨0,2,3,5,8⟩, ⟨0,0,1,1,2⟩⟩,
  ⟨⟨0,2,3,5,6⟩, ⟨0,0,1,2,1⟩⟩,
  ⟨⟨0,2,3,5,8⟩, ⟨0,0,1,2,2⟩⟩,
  ⟨⟨0,2,3,5,6⟩, ⟨0,1,0,1,0⟩⟩,
  ⟨⟨0,2,3,5,6⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,2,3,5,8⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨0,2,3,5,8⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨0,2,3,5,6⟩, ⟨0,1,0,2,0⟩⟩,
  ⟨⟨0,2,3,5,6⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨0,2,3,5,8⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨0,2,3,5,6⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,2,3,5,8⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨0,2,3,5,8⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨0,2,3,5,6⟩, ⟨0,1,2,2,1⟩⟩,
  ⟨⟨0,2,3,5,8⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨1,2,3,4,7⟩, ⟨0,1,0,0,1⟩⟩,
  ⟨⟨1,2,3,4,7⟩, ⟨0,1,0,0,2⟩⟩,
  ⟨⟨1,2,3,4,7⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨1,2,3,4,7⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨1,2,3,4,7⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨1,2,3,4,7⟩, ⟨0,1,2,0,2⟩⟩,
  ⟨⟨1,2,3,4,7⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨1,2,3,4,7⟩, ⟨0,1,2,2,2⟩⟩,
  ⟨⟨1,2,3,5,6⟩, ⟨0,1,0,0,1⟩⟩,
  ⟨⟨1,2,3,5,6⟩, ⟨0,1,0,1,2⟩⟩,
  ⟨⟨1,2,3,5,6⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨1,2,4,5,7⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨1,2,4,5,7⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨1,2,4,5,7⟩, ⟨0,1,1,0,0⟩⟩,
  ⟨⟨1,2,4,5,7⟩, ⟨0,1,1,0,2⟩⟩,
  ⟨⟨1,2,4,5,7⟩, ⟨0,1,1,2,0⟩⟩,
  ⟨⟨1,2,4,5,7⟩, ⟨0,1,1,2,1⟩⟩,
  ⟨⟨1,2,4,5,7⟩, ⟨0,1,1,2,2⟩⟩,
  ⟨⟨1,2,4,5,7⟩, ⟨0,1,2,1,0⟩⟩,
  ⟨⟨1,2,4,5,7⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,0,0,1⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,0,0,2⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,1,0,0⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,1,1,0⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,1,1,2⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,1,2,2⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,2,0,0⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,2,1,1⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,2,2,0⟩⟩,
  ⟨⟨1,2,4,6,7⟩, ⟨0,1,2,2,1⟩⟩,
  ⟨⟨1,2,4,7,10⟩, ⟨0,1,0,0,1⟩⟩,
  ⟨⟨1,2,4,7,10⟩, ⟨0,1,0,0,2⟩⟩,
  ⟨⟨1,2,4,7,10⟩, ⟨0,1,0,1,1⟩⟩,
  ⟨⟨1,2,4,7,10⟩, ⟨0,1,0,2,2⟩⟩,
  ⟨⟨1,2,4,7,10⟩, ⟨0,1,1,1,1⟩⟩,
  ⟨⟨1,2,4,7,10⟩, ⟨0,1,1,1,2⟩⟩,
  ⟨⟨1,2,4,7,10⟩, ⟨0,1,1,2,2⟩⟩,
  ⟨⟨1,2,4,8,9⟩, ⟨0,1,1,0,1⟩⟩,
  ⟨⟨1,2,4,8,9⟩, ⟨0,1,1,0,2⟩⟩,
  ⟨⟨1,2,4,8,9⟩, ⟨0,1,1,1,2⟩⟩,
  ⟨⟨1,2,4,8,9⟩, ⟨0,1,2,0,1⟩⟩,
  ⟨⟨1,2,4,8,9⟩, ⟨0,1,2,0,2⟩⟩,
  ⟨⟨1,2,4,8,9⟩, ⟨0,1,2,1,2⟩⟩,
  ⟨⟨1,2,5,6,8⟩, ⟨0,1,0,2,1⟩⟩,
  ⟨⟨1,4,7,11,12⟩, ⟨0,0,1,0,1⟩⟩,
  ⟨⟨1,4,7,11,12⟩, ⟨0,0,1,0,2⟩⟩,
  ⟨⟨1,4,7,11,12⟩, ⟨0,0,1,1,2⟩⟩,
  ⟨⟨1,4,7,11,12⟩, ⟨0,1,2,0,1⟩⟩
]

private def normArr : Array TermCert := #[
  TermCert.zero,
  TermCert.orb 110 ⟨0,1,2,3,4⟩,
  TermCert.orb 110 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,4,1,2,3⟩,
  TermCert.zero,
  TermCert.orb 111 ⟨0,4,1,2,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,4,2,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,4,2,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,4,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,2,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,4,2⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,4,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,2,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,4,2⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,4,2⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,2,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,4,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,4,2,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,4,1,2,3⟩,
  TermCert.orb 110 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.orb 110 ⟨0,1,2,3,4⟩,
  TermCert.orb 111 ⟨0,4,1,2,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,4,2,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,4,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,2,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,4,2⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,4,2⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,2,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,4,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,4,2⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,3,2,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,2,4,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,4,2,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 114 ⟨0,1,2,3,4⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,1,4,2,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 111 ⟨0,4,1,2,3⟩,
  TermCert.zero,
  TermCert.orb 111 ⟨0,4,1,2,3⟩,
  TermCert.zero,
  TermCert.zero,
  TermCert.orb 110 ⟨0,1,2,3,4⟩,
  TermCert.orb 110 ⟨0,1,2,3,4⟩,
  TermCert.zero
]

private def slacksList : List (Nat × Nat) := [
  (0, 120),
  (24, 168),
  (107, 302),
  (113, 56),
  (118, 604),
  (180, 56)
]

private def isInj5 (f : Fin 5 → Fin 13) : Bool :=
  (List.finRange 5).all fun i => (List.finRange 5).all fun j => !(f i == f j) || (i == j)

private def isInjP5 (f : Fin 5 → Fin 5) : Bool :=
  (List.finRange 5).all fun i => (List.finRange 5).all fun j => !(f i == f j) || (i == j)

private def hasBadEdge (vs : Fin 5 → Fin 13) (cs : Fin 5 → Fin 3) : Bool :=
  (List.finRange 5).any fun i => (List.finRange 5).any fun j => adjN (vs i) (vs j) && (cs i == cs j)

private def checkMatch (vs : Fin 5 → Fin 13) (cs : Fin 5 → Fin 3) (k : Nat) (piT : T5) : Bool :=
  if h : k < repsArr.size then
    let rep := repsArr[k]
    let rvs := toV5 rep.vs
    let rcs := toC5 rep.cs
    let pi := toP5 piT
    isInj5 vs && isInj5 rvs && isInjP5 pi &&
    (List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      (d2Fast (vs i) (vs j) == d2Fast (rvs (pi i)) (rvs (pi j))) &&
      ((cs i == cs j) == (rcs (pi i) == rcs (pi j)))
  else false

private def checkTerm (vs : Fin 5 → Fin 13) (cs : Fin 5 → Fin 3) (tc : TermCert) : Bool :=
  match tc with
  | .zero => hasBadEdge vs cs
  | .orb k piT => checkMatch vs cs k piT

private def checkEq (e : EqCert) : Bool :=
  let vs := toV4w e.vs4 0
  let w1f : Fin 13 := ⟨e.w1 % 13, Nat.mod_lt _ (by decide)⟩
  let w2f : Fin 13 := ⟨e.w2 % 13, Nat.mod_lt _ (by decide)⟩
  let inj4 := (List.finRange 5).all fun i => (List.finRange 5).all fun j =>
    !(i.val < 4 && j.val < 4) || !(vs i == vs j) || (i == j)
  let fresh := (List.finRange 5).all fun i =>
    !(i.val < 4) || (w1f != vs i && w2f != vs i)
  inj4 && fresh &&
  checkTerm (toV4w e.vs4 e.w1) (toC4w e.cs4 ⟨0, by decide⟩) e.c10 &&
  checkTerm (toV4w e.vs4 e.w1) (toC4w e.cs4 ⟨1, by decide⟩) e.c11 &&
  checkTerm (toV4w e.vs4 e.w1) (toC4w e.cs4 ⟨2, by decide⟩) e.c12 &&
  checkTerm (toV4w e.vs4 e.w2) (toC4w e.cs4 ⟨0, by decide⟩) e.c20 &&
  checkTerm (toV4w e.vs4 e.w2) (toC4w e.cs4 ⟨1, by decide⟩) e.c21 &&
  checkTerm (toV4w e.vs4 e.w2) (toC4w e.cs4 ⟨2, by decide⟩) e.c22

private def eqsChunk0 : List EqCert := [
  ⟨-174, ⟨0,1,2,4⟩, ⟨0,1,0,1⟩, 3, 7, TermCert.zero, TermCert.orb 0 ⟨0,1,2,4,3⟩, TermCert.orb 1 ⟨2,1,0,3,4⟩, TermCert.zero, TermCert.orb 24 ⟨0,1,2,3,4⟩, TermCert.orb 25 ⟨0,1,2,3,4⟩⟩,
  ⟨-62, ⟨0,1,2,4⟩, ⟨0,1,2,1⟩, 3, 7, TermCert.orb 13 ⟨0,1,2,4,3⟩, TermCert.orb 20 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.zero, TermCert.orb 32 ⟨0,1,2,3,4⟩, TermCert.orb 33 ⟨0,1,2,3,4⟩⟩,
  ⟨-294, ⟨0,1,2,5⟩, ⟨0,1,0,0⟩, 3, 4, TermCert.zero, TermCert.orb 2 ⟨0,1,2,4,3⟩, TermCert.orb 7 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 0 ⟨1,0,4,3,2⟩, TermCert.orb 20 ⟨1,0,4,3,2⟩⟩,
  ⟨-1142, ⟨0,1,2,5⟩, ⟨0,1,0,1⟩, 3, 4, TermCert.zero, TermCert.orb 3 ⟨0,1,2,4,3⟩, TermCert.orb 8 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.zero, TermCert.orb 13 ⟨1,0,4,3,2⟩⟩,
  ⟨-174, ⟨0,1,2,5⟩, ⟨0,1,0,2⟩, 3, 4, TermCert.zero, TermCert.orb 4 ⟨0,1,2,4,3⟩, TermCert.orb 9 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 1 ⟨1,2,3,4,0⟩, TermCert.zero⟩,
  ⟨-1482, ⟨0,1,2,5⟩, ⟨0,1,2,1⟩, 3, 4, TermCert.orb 16 ⟨0,1,2,4,3⟩, TermCert.orb 22 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 14 ⟨1,0,4,3,2⟩⟩,
  ⟨-876, ⟨0,1,2,5⟩, ⟨0,1,2,2⟩, 3, 4, TermCert.orb 17 ⟨0,1,2,4,3⟩, TermCert.orb 23 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.zero, TermCert.orb 6 ⟨1,0,4,3,2⟩, TermCert.zero⟩,
  ⟨294, ⟨0,1,2,6⟩, ⟨0,1,0,0⟩, 3, 4, TermCert.zero, TermCert.orb 5 ⟨0,1,2,4,3⟩, TermCert.orb 10 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 3 ⟨1,2,3,4,0⟩, TermCert.orb 22 ⟨1,2,3,4,0⟩⟩,
  ⟨-634, ⟨0,1,2,6⟩, ⟨0,1,0,1⟩, 3, 4, TermCert.zero, TermCert.orb 5 ⟨3,2,1,4,0⟩, TermCert.orb 11 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 2 ⟨1,2,3,4,0⟩, TermCert.orb 23 ⟨1,2,3,4,0⟩⟩,
  ⟨-770, ⟨0,1,3,4⟩, ⟨0,1,0,2⟩, 2, 7, TermCert.zero, TermCert.zero, TermCert.orb 14 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 72 ⟨0,1,2,4,3⟩, TermCert.orb 73 ⟨0,1,2,3,4⟩⟩,
  ⟨-876, ⟨0,1,3,4⟩, ⟨0,1,2,2⟩, 2, 7, TermCert.orb 6 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 80 ⟨0,1,2,4,3⟩, TermCert.orb 81 ⟨0,1,2,3,4⟩⟩,
  ⟨-1436, ⟨0,1,3,5⟩, ⟨0,1,0,0⟩, 2, 4, TermCert.zero, TermCert.zero, TermCert.orb 15 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 3 ⟨1,0,4,3,2⟩, TermCert.orb 22 ⟨1,0,4,3,2⟩⟩,
  ⟨1134, ⟨0,1,3,5⟩, ⟨0,1,0,0⟩, 2, 6, TermCert.zero, TermCert.zero, TermCert.orb 15 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 85 ⟨0,1,2,3,4⟩, TermCert.orb 86 ⟨0,1,2,3,4⟩⟩,
  ⟨302, ⟨0,1,3,5⟩, ⟨0,1,0,0⟩, 2, 8, TermCert.zero, TermCert.zero, TermCert.orb 15 ⟨0,1,3,4,2⟩, TermCert.orb 87 ⟨0,1,2,3,4⟩, TermCert.orb 88 ⟨0,1,2,3,4⟩, TermCert.orb 89 ⟨0,1,2,3,4⟩⟩,
  ⟨742, ⟨0,1,3,5⟩, ⟨0,1,0,1⟩, 2, 6, TermCert.zero, TermCert.zero, TermCert.orb 16 ⟨0,1,3,4,2⟩, TermCert.orb 91 ⟨0,1,2,3,4⟩, TermCert.zero, TermCert.orb 92 ⟨0,1,2,3,4⟩⟩,
  ⟨-1036, ⟨0,1,3,5⟩, ⟨0,1,0,2⟩, 2, 4, TermCert.zero, TermCert.zero, TermCert.orb 17 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 8 ⟨1,0,4,3,2⟩, TermCert.zero⟩,
  ⟨742, ⟨0,1,3,5⟩, ⟨0,1,0,2⟩, 2, 6, TermCert.zero, TermCert.zero, TermCert.orb 17 ⟨0,1,3,4,2⟩, TermCert.orb 93 ⟨0,1,2,3,4⟩, TermCert.orb 94 ⟨0,1,2,3,4⟩, TermCert.zero⟩,
  ⟨68, ⟨0,1,3,5⟩, ⟨0,1,1,0⟩, 2, 6, TermCert.orb 2 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 21 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 95 ⟨0,1,2,3,4⟩, TermCert.orb 96 ⟨0,1,2,3,4⟩⟩,
  ⟨-272, ⟨0,1,3,5⟩, ⟨0,1,1,0⟩, 2, 7, TermCert.orb 2 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 21 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 75 ⟨0,1,2,4,3⟩, TermCert.orb 77 ⟨0,1,2,4,3⟩⟩,
  ⟨174, ⟨0,1,3,5⟩, ⟨0,1,1,2⟩, 2, 4, TermCert.orb 4 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 23 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 7 ⟨1,0,4,3,2⟩, TermCert.zero⟩,
  ⟨174, ⟨0,1,3,5⟩, ⟨0,1,2,0⟩, 2, 6, TermCert.orb 7 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 100 ⟨0,1,2,3,4⟩, TermCert.orb 101 ⟨0,1,2,3,4⟩⟩,
  ⟨106, ⟨0,1,3,5⟩, ⟨0,1,2,1⟩, 2, 6, TermCert.orb 8 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 102 ⟨0,1,2,3,4⟩, TermCert.zero, TermCert.orb 103 ⟨0,1,2,3,4⟩⟩,
  ⟨174, ⟨0,1,3,5⟩, ⟨0,1,2,2⟩, 2, 6, TermCert.orb 9 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 104 ⟨0,1,2,3,4⟩, TermCert.orb 105 ⟨0,1,2,3,4⟩, TermCert.zero⟩,
  ⟨-742, ⟨0,1,3,6⟩, ⟨0,1,0,0⟩, 2, 5, TermCert.zero, TermCert.zero, TermCert.orb 18 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 91 ⟨0,1,2,4,3⟩, TermCert.orb 93 ⟨0,1,2,4,3⟩⟩,
  ⟨2048, ⟨0,1,3,6⟩, ⟨0,1,0,0⟩, 2, 7, TermCert.zero, TermCert.zero, TermCert.orb 18 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 46 ⟨1,0,3,4,2⟩, TermCert.orb 61 ⟨1,0,3,4,2⟩⟩,
  ⟨-1134, ⟨0,1,3,6⟩, ⟨0,1,0,1⟩, 2, 5, TermCert.zero, TermCert.zero, TermCert.orb 19 ⟨0,1,3,4,2⟩, TermCert.orb 85 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 94 ⟨0,1,2,4,3⟩⟩,
  ⟨1700, ⟨0,1,3,6⟩, ⟨0,1,0,1⟩, 2, 7, TermCert.zero, TermCert.zero, TermCert.orb 19 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 45 ⟨1,0,3,4,2⟩, TermCert.orb 60 ⟨1,0,3,4,2⟩⟩,
  ⟨-1134, ⟨0,1,3,6⟩, ⟨0,1,0,2⟩, 2, 5, TermCert.zero, TermCert.zero, TermCert.orb 19 ⟨3,2,0,4,1⟩, TermCert.orb 86 ⟨0,1,2,4,3⟩, TermCert.orb 92 ⟨0,1,2,4,3⟩, TermCert.zero⟩,
  ⟨432, ⟨0,1,3,6⟩, ⟨0,1,0,2⟩, 2, 7, TermCert.zero, TermCert.zero, TermCert.orb 19 ⟨3,2,0,4,1⟩, TermCert.zero, TermCert.orb 47 ⟨1,0,3,4,2⟩, TermCert.orb 62 ⟨1,0,3,4,2⟩⟩,
  ⟨408, ⟨0,1,3,6⟩, ⟨0,1,1,0⟩, 2, 7, TermCert.orb 5 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 12 ⟨3,2,0,4,1⟩, TermCert.zero, TermCert.orb 40 ⟨1,0,3,4,2⟩, TermCert.orb 55 ⟨1,0,3,4,2⟩⟩
]

private theorem hCheckeqsChunk0 : eqsChunk0.all checkEq = true := by decide

private def eqsChunk1 : List EqCert := [
  ⟨-68, ⟨0,1,3,6⟩, ⟨0,1,1,1⟩, 2, 5, TermCert.orb 5 ⟨3,2,0,4,1⟩, TermCert.zero, TermCert.orb 10 ⟨3,2,0,4,1⟩, TermCert.orb 95 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 99 ⟨0,1,2,4,3⟩⟩,
  ⟨-174, ⟨0,1,3,6⟩, ⟨0,1,2,0⟩, 2, 5, TermCert.orb 10 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 102 ⟨0,1,2,4,3⟩, TermCert.orb 104 ⟨0,1,2,4,3⟩⟩,
  ⟨-634, ⟨0,1,3,6⟩, ⟨0,1,2,0⟩, 2, 7, TermCert.orb 10 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 51 ⟨1,0,3,4,2⟩, TermCert.orb 66 ⟨1,0,3,4,2⟩⟩,
  ⟨-174, ⟨0,1,3,6⟩, ⟨0,1,2,1⟩, 2, 5, TermCert.orb 11 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 100 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 105 ⟨0,1,2,4,3⟩⟩,
  ⟨-498, ⟨0,1,3,6⟩, ⟨0,1,2,1⟩, 2, 7, TermCert.orb 11 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 50 ⟨1,0,3,4,2⟩, TermCert.orb 65 ⟨1,0,3,4,2⟩⟩,
  ⟨-174, ⟨0,1,3,6⟩, ⟨0,1,2,2⟩, 2, 5, TermCert.orb 12 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 101 ⟨0,1,2,4,3⟩, TermCert.orb 103 ⟨0,1,2,4,3⟩, TermCert.zero⟩,
  ⟨-196, ⟨0,1,3,6⟩, ⟨0,1,2,2⟩, 2, 7, TermCert.orb 12 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 52 ⟨1,0,3,4,2⟩, TermCert.orb 67 ⟨1,0,3,4,2⟩⟩,
  ⟨-6, ⟨0,1,4,7⟩, ⟨0,1,1,1⟩, 2, 10, TermCert.orb 24 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 32 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 110 ⟨0,1,2,3,4⟩, TermCert.orb 111 ⟨0,1,2,3,4⟩⟩,
  ⟨56, ⟨0,1,4,8⟩, ⟨0,1,1,1⟩, 2, 7, TermCert.orb 26 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 34 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 36 ⟨0,3,4,2,1⟩⟩,
  ⟨-56, ⟨0,1,4,8⟩, ⟨0,1,1,1⟩, 2, 10, TermCert.orb 26 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 34 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 112 ⟨0,1,2,4,3⟩, TermCert.orb 116 ⟨0,1,2,4,3⟩⟩,
  ⟨56, ⟨0,1,4,8⟩, ⟨0,1,1,2⟩, 2, 7, TermCert.orb 27 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 35 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 32 ⟨0,3,4,2,1⟩, TermCert.zero⟩,
  ⟨-56, ⟨0,1,4,8⟩, ⟨0,1,1,2⟩, 2, 10, TermCert.orb 27 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 35 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 113 ⟨0,1,2,4,3⟩, TermCert.orb 117 ⟨0,1,2,4,3⟩⟩,
  ⟨9, ⟨0,1,4,8⟩, ⟨0,1,2,0⟩, 2, 7, TermCert.orb 29 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 37 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 25 ⟨0,3,4,2,1⟩, TermCert.orb 25 ⟨0,4,3,2,1⟩⟩,
  ⟨10, ⟨0,1,4,8⟩, ⟨0,1,2,0⟩, 2, 10, TermCert.orb 29 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 37 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 115 ⟨0,1,3,4,2⟩, TermCert.orb 115 ⟨0,3,1,4,2⟩⟩,
  ⟨-19, ⟨0,1,4,8⟩, ⟨0,1,2,1⟩, 2, 7, TermCert.orb 30 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 38 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 33 ⟨0,4,3,2,1⟩⟩,
  ⟨-19, ⟨0,1,4,8⟩, ⟨0,1,2,2⟩, 2, 7, TermCert.orb 31 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 39 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 33 ⟨0,3,4,2,1⟩, TermCert.zero⟩,
  ⟨-136, ⟨0,1,5,6⟩, ⟨0,1,1,0⟩, 2, 4, TermCert.orb 41 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 56 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 14 ⟨0,4,2,3,1⟩⟩,
  ⟨1080, ⟨0,1,5,6⟩, ⟨0,1,1,2⟩, 2, 4, TermCert.orb 42 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 57 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 13 ⟨2,3,0,4,1⟩⟩,
  ⟨1080, ⟨0,1,5,6⟩, ⟨0,1,2,1⟩, 2, 4, TermCert.orb 48 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 63 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 20 ⟨0,4,2,3,1⟩, TermCert.zero⟩,
  ⟨-604, ⟨0,1,5,8⟩, ⟨0,1,1,1⟩, 2, 4, TermCert.orb 43 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 58 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 39 ⟨0,3,2,4,1⟩⟩,
  ⟨-1268, ⟨0,1,5,8⟩, ⟨0,1,1,2⟩, 2, 4, TermCert.orb 44 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 59 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.zero, TermCert.orb 38 ⟨0,3,2,4,1⟩⟩,
  ⟨-604, ⟨0,1,5,8⟩, ⟨0,1,2,2⟩, 2, 10, TermCert.orb 49 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 64 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 118 ⟨0,1,3,4,2⟩, TermCert.orb 120 ⟨0,2,3,4,1⟩⟩,
  ⟨272, ⟨0,1,5,9⟩, ⟨0,1,0,1⟩, 2, 7, TermCert.orb 40 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 55 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 75 ⟨0,3,4,2,1⟩, TermCert.orb 82 ⟨0,3,4,2,1⟩⟩,
  ⟨136, ⟨0,1,6,9⟩, ⟨0,1,0,1⟩, 2, 4, TermCert.orb 69 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 71 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 45 ⟨1,2,3,4,0⟩, TermCert.orb 62 ⟨1,2,3,4,0⟩⟩,
  ⟨-136, ⟨0,1,6,9⟩, ⟨0,1,0,1⟩, 2, 7, TermCert.orb 69 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 71 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 40 ⟨1,2,4,3,0⟩, TermCert.orb 66 ⟨1,2,4,3,0⟩⟩,
  ⟨876, ⟨0,2,3,5⟩, ⟨0,1,0,1⟩, 1, 6, TermCert.zero, TermCert.zero, TermCert.orb 17 ⟨0,2,3,4,1⟩, TermCert.orb 132 ⟨0,1,2,3,4⟩, TermCert.zero, TermCert.orb 133 ⟨0,1,2,3,4⟩⟩,
  ⟨-136, ⟨0,2,3,5⟩, ⟨0,1,0,2⟩, 1, 4, TermCert.zero, TermCert.zero, TermCert.orb 16 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 56 ⟨0,3,4,2,1⟩, TermCert.zero⟩,
  ⟨876, ⟨0,2,3,5⟩, ⟨0,1,0,2⟩, 1, 6, TermCert.zero, TermCert.zero, TermCert.orb 16 ⟨0,2,3,4,1⟩, TermCert.orb 136 ⟨0,1,2,3,4⟩, TermCert.orb 137 ⟨0,1,2,3,4⟩, TermCert.zero⟩,
  ⟨1080, ⟨0,2,3,5⟩, ⟨0,1,2,0⟩, 1, 4, TermCert.zero, TermCert.zero, TermCert.orb 21 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 42 ⟨0,3,4,2,1⟩, TermCert.orb 48 ⟨0,3,4,2,1⟩⟩,
  ⟨-876, ⟨0,2,3,5⟩, ⟨0,1,2,0⟩, 1, 6, TermCert.zero, TermCert.zero, TermCert.orb 21 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 127 ⟨0,3,4,1,2⟩, TermCert.orb 130 ⟨0,3,4,1,2⟩⟩
]

private theorem hCheckeqsChunk1 : eqsChunk1.all checkEq = true := by decide

private def eqsChunk2 : List EqCert := [
  ⟨1080, ⟨0,2,3,5⟩, ⟨0,1,2,1⟩, 1, 4, TermCert.zero, TermCert.zero, TermCert.orb 23 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.zero, TermCert.orb 63 ⟨0,3,4,2,1⟩⟩,
  ⟨-876, ⟨0,2,3,5⟩, ⟨0,1,2,1⟩, 1, 6, TermCert.zero, TermCert.zero, TermCert.orb 23 ⟨0,2,3,4,1⟩, TermCert.orb 133 ⟨0,3,4,1,2⟩, TermCert.zero, TermCert.orb 139 ⟨0,1,2,3,4⟩⟩,
  ⟨1216, ⟨0,2,3,5⟩, ⟨0,1,2,2⟩, 1, 4, TermCert.zero, TermCert.zero, TermCert.orb 22 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 57 ⟨0,3,4,2,1⟩, TermCert.zero⟩,
  ⟨-876, ⟨0,2,3,5⟩, ⟨0,1,2,2⟩, 1, 6, TermCert.zero, TermCert.zero, TermCert.orb 22 ⟨0,2,3,4,1⟩, TermCert.orb 137 ⟨0,3,4,1,2⟩, TermCert.orb 142 ⟨0,1,2,3,4⟩, TermCert.zero⟩,
  ⟨-876, ⟨0,2,3,6⟩, ⟨0,1,0,0⟩, 1, 5, TermCert.zero, TermCert.zero, TermCert.orb 18 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 132 ⟨0,1,2,4,3⟩, TermCert.orb 136 ⟨0,1,2,4,3⟩⟩,
  ⟨-430, ⟨0,2,3,6⟩, ⟨0,1,0,0⟩, 1, 7, TermCert.zero, TermCert.zero, TermCert.orb 18 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 122 ⟨0,2,3,4,1⟩, TermCert.orb 124 ⟨2,0,1,4,3⟩⟩,
  ⟨430, ⟨0,2,3,6⟩, ⟨0,1,0,1⟩, 1, 7, TermCert.zero, TermCert.zero, TermCert.orb 19 ⟨3,1,0,4,2⟩, TermCert.zero, TermCert.orb 122 ⟨2,0,1,4,3⟩, TermCert.orb 123 ⟨2,0,1,4,3⟩⟩,
  ⟨68, ⟨0,2,3,6⟩, ⟨0,1,0,2⟩, 1, 4, TermCert.zero, TermCert.zero, TermCert.orb 19 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 102 ⟨0,3,4,2,1⟩, TermCert.orb 98 ⟨0,3,4,2,1⟩⟩,
  ⟨392, ⟨0,2,3,6⟩, ⟨0,1,2,0⟩, 1, 4, TermCert.zero, TermCert.zero, TermCert.orb 12 ⟨3,1,0,4,2⟩, TermCert.zero, TermCert.orb 92 ⟨0,3,4,2,1⟩, TermCert.orb 94 ⟨0,3,4,2,1⟩⟩,
  ⟨-430, ⟨0,2,3,6⟩, ⟨0,1,2,0⟩, 1, 7, TermCert.zero, TermCert.zero, TermCert.orb 12 ⟨3,1,0,4,2⟩, TermCert.zero, TermCert.orb 123 ⟨0,2,3,4,1⟩, TermCert.orb 126 ⟨0,2,3,4,1⟩⟩,
  ⟨876, ⟨0,2,3,6⟩, ⟨0,1,2,1⟩, 1, 5, TermCert.zero, TermCert.zero, TermCert.orb 11 ⟨3,1,0,4,2⟩, TermCert.orb 127 ⟨0,3,4,2,1⟩, TermCert.zero, TermCert.orb 142 ⟨0,1,2,4,3⟩⟩,
  ⟨430, ⟨0,2,3,6⟩, ⟨0,1,2,1⟩, 1, 7, TermCert.zero, TermCert.zero, TermCert.orb 11 ⟨3,1,0,4,2⟩, TermCert.zero, TermCert.orb 124 ⟨0,2,3,4,1⟩, TermCert.orb 126 ⟨2,0,1,4,3⟩⟩,
  ⟨68, ⟨0,2,3,6⟩, ⟨0,1,2,2⟩, 1, 4, TermCert.zero, TermCert.zero, TermCert.orb 10 ⟨3,1,0,4,2⟩, TermCert.zero, TermCert.orb 103 ⟨0,3,4,2,1⟩, TermCert.orb 99 ⟨0,3,4,2,1⟩⟩,
  ⟨876, ⟨0,2,3,6⟩, ⟨0,1,2,2⟩, 1, 5, TermCert.zero, TermCert.zero, TermCert.orb 10 ⟨3,1,0,4,2⟩, TermCert.orb 130 ⟨0,3,4,2,1⟩, TermCert.orb 139 ⟨0,1,2,4,3⟩, TermCert.zero⟩,
  ⟨604, ⟨0,2,5,8⟩, ⟨0,0,1,1⟩, 1, 4, TermCert.zero, TermCert.orb 43 ⟨0,2,3,4,1⟩, TermCert.orb 49 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.zero, TermCert.orb 53 ⟨0,3,2,4,1⟩⟩,
  ⟨634, ⟨0,2,5,8⟩, ⟨0,0,1,2⟩, 1, 3, TermCert.zero, TermCert.orb 44 ⟨0,2,3,4,1⟩, TermCert.orb 44 ⟨0,2,4,3,1⟩, TermCert.zero, TermCert.orb 129 ⟨0,1,3,4,2⟩, TermCert.orb 129 ⟨0,1,4,3,2⟩⟩,
  ⟨604, ⟨0,2,5,8⟩, ⟨0,1,0,1⟩, 1, 6, TermCert.zero, TermCert.zero, TermCert.orb 53 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 128 ⟨0,3,1,4,2⟩, TermCert.orb 131 ⟨0,3,1,4,2⟩⟩,
  ⟨604, ⟨0,2,5,8⟩, ⟨0,1,1,1⟩, 1, 3, TermCert.zero, TermCert.zero, TermCert.orb 64 ⟨0,2,3,4,1⟩, TermCert.orb 134 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 140 ⟨0,1,3,4,2⟩⟩,
  ⟨1268, ⟨0,2,5,8⟩, ⟨0,1,1,2⟩, 1, 3, TermCert.zero, TermCert.zero, TermCert.orb 59 ⟨0,2,4,3,1⟩, TermCert.orb 135 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 141 ⟨0,1,3,4,2⟩⟩,
  ⟨-604, ⟨0,2,5,8⟩, ⟨0,1,1,2⟩, 1, 7, TermCert.zero, TermCert.zero, TermCert.orb 59 ⟨0,2,4,3,1⟩, TermCert.zero, TermCert.orb 58 ⟨0,3,4,2,1⟩, TermCert.zero⟩,
  ⟨604, ⟨0,2,5,8⟩, ⟨0,1,1,2⟩, 1, 9, TermCert.zero, TermCert.zero, TermCert.orb 59 ⟨0,2,4,3,1⟩, TermCert.orb 138 ⟨0,3,4,1,2⟩, TermCert.orb 143 ⟨0,3,4,1,2⟩, TermCert.zero⟩,
  ⟨272, ⟨0,2,5,9⟩, ⟨0,0,1,0⟩, 1, 4, TermCert.zero, TermCert.orb 45 ⟨0,2,3,4,1⟩, TermCert.orb 50 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.zero, TermCert.orb 54 ⟨0,3,2,4,1⟩⟩,
  ⟨-136, ⟨0,2,5,9⟩, ⟨0,0,1,2⟩, 1, 4, TermCert.zero, TermCert.orb 47 ⟨0,2,3,4,1⟩, TermCert.orb 51 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.zero, TermCert.orb 55 ⟨0,3,2,4,1⟩⟩,
  ⟨-302, ⟨0,2,5,9⟩, ⟨0,1,0,0⟩, 1, 7, TermCert.zero, TermCert.zero, TermCert.orb 54 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 88 ⟨0,4,3,2,1⟩, TermCert.orb 89 ⟨0,4,3,2,1⟩⟩,
  ⟨-604, ⟨0,2,5,9⟩, ⟨0,1,1,0⟩, 1, 8, TermCert.zero, TermCert.zero, TermCert.orb 65 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 134 ⟨0,3,4,2,1⟩, TermCert.orb 138 ⟨0,3,4,2,1⟩⟩,
  ⟨302, ⟨0,2,5,9⟩, ⟨0,1,1,1⟩, 1, 7, TermCert.zero, TermCert.zero, TermCert.orb 67 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 97 ⟨0,3,4,2,1⟩, TermCert.orb 106 ⟨0,3,4,2,1⟩⟩,
  ⟨-604, ⟨0,2,5,9⟩, ⟨0,1,1,1⟩, 1, 8, TermCert.zero, TermCert.zero, TermCert.orb 67 ⟨0,2,3,4,1⟩, TermCert.orb 128 ⟨0,3,4,2,1⟩, TermCert.zero, TermCert.orb 143 ⟨0,3,4,2,1⟩⟩,
  ⟨-604, ⟨0,2,5,9⟩, ⟨0,1,1,2⟩, 1, 8, TermCert.zero, TermCert.zero, TermCert.orb 66 ⟨0,2,3,4,1⟩, TermCert.orb 131 ⟨0,3,4,2,1⟩, TermCert.orb 140 ⟨0,3,4,2,1⟩, TermCert.zero⟩,
  ⟨-634, ⟨0,2,5,9⟩, ⟨0,1,2,0⟩, 1, 8, TermCert.zero, TermCert.zero, TermCert.orb 60 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 135 ⟨0,3,4,2,1⟩, TermCert.orb 135 ⟨0,4,3,2,1⟩⟩,
  ⟨770, ⟨0,2,5,9⟩, ⟨0,1,2,1⟩, 1, 4, TermCert.zero, TermCert.zero, TermCert.orb 62 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 61 ⟨0,3,2,4,1⟩, TermCert.zero⟩
]

private theorem hCheckeqsChunk2 : eqsChunk2.all checkEq = true := by decide

private def eqsChunk3 : List EqCert := [
  ⟨-1268, ⟨0,2,5,9⟩, ⟨0,1,2,1⟩, 1, 8, TermCert.zero, TermCert.zero, TermCert.orb 62 ⟨0,2,3,4,1⟩, TermCert.orb 129 ⟨0,3,4,2,1⟩, TermCert.zero, TermCert.orb 141 ⟨0,4,3,2,1⟩⟩,
  ⟨151, ⟨0,2,6,9⟩, ⟨0,0,0,0⟩, 1, 4, TermCert.zero, TermCert.orb 68 ⟨0,2,3,4,1⟩, TermCert.orb 68 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 90 ⟨0,3,2,4,1⟩, TermCert.orb 90 ⟨0,3,2,4,1⟩⟩,
  ⟨604, ⟨0,2,6,9⟩, ⟨0,1,0,0⟩, 1, 10, TermCert.zero, TermCert.zero, TermCert.orb 70 ⟨0,2,3,4,1⟩, TermCert.zero, TermCert.orb 108 ⟨1,2,3,4,0⟩, TermCert.orb 109 ⟨1,2,3,4,0⟩⟩,
  ⟨-302, ⟨0,2,6,9⟩, ⟨0,1,1,1⟩, 1, 4, TermCert.zero, TermCert.zero, TermCert.orb 70 ⟨2,0,3,4,1⟩, TermCert.zero, TermCert.orb 90 ⟨1,2,3,4,0⟩, TermCert.orb 107 ⟨0,3,2,4,1⟩⟩,
  ⟨-136, ⟨1,2,3,5⟩, ⟨0,1,0,1⟩, 0, 6, TermCert.zero, TermCert.orb 2 ⟨1,2,3,4,0⟩, TermCert.orb 23 ⟨1,2,3,4,0⟩, TermCert.orb 152 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 153 ⟨0,1,2,3,4⟩⟩,
  ⟨294, ⟨1,2,3,5⟩, ⟨0,1,2,1⟩, 0, 6, TermCert.zero, TermCert.orb 7 ⟨1,2,3,4,0⟩, TermCert.orb 17 ⟨1,2,3,4,0⟩, TermCert.orb 154 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 154 ⟨2,1,0,4,3⟩⟩,
  ⟨-362, ⟨1,2,3,6⟩, ⟨0,1,2,1⟩, 0, 5, TermCert.zero, TermCert.orb 10 ⟨1,2,3,4,0⟩, TermCert.orb 19 ⟨2,1,0,4,3⟩, TermCert.orb 154 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 154 ⟨2,1,0,4,3⟩⟩,
  ⟨-848, ⟨1,2,4,5⟩, ⟨0,1,1,0⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 14 ⟨0,4,2,3,1⟩, TermCert.orb 157 ⟨0,1,2,3,4⟩, TermCert.orb 157 ⟨2,3,0,1,4⟩, TermCert.orb 158 ⟨0,1,2,3,4⟩⟩,
  ⟨848, ⟨1,2,4,5⟩, ⟨0,1,2,1⟩, 0, 7, TermCert.zero, TermCert.orb 20 ⟨0,4,2,3,1⟩, TermCert.zero, TermCert.orb 162 ⟨0,1,2,3,4⟩, TermCert.orb 163 ⟨0,1,2,3,4⟩, TermCert.orb 162 ⟨2,3,0,1,4⟩⟩,
  ⟨770, ⟨1,2,4,7⟩, ⟨0,1,0,1⟩, 0, 3, TermCert.zero, TermCert.zero, TermCert.orb 33 ⟨1,2,3,4,0⟩, TermCert.orb 144 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 148 ⟨0,1,3,4,2⟩⟩,
  ⟨-1640, ⟨1,2,4,7⟩, ⟨0,1,0,1⟩, 0, 5, TermCert.zero, TermCert.zero, TermCert.orb 33 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 155 ⟨0,1,2,4,3⟩, TermCert.orb 156 ⟨0,1,2,4,3⟩⟩,
  ⟨770, ⟨1,2,4,7⟩, ⟨0,1,0,1⟩, 0, 8, TermCert.zero, TermCert.zero, TermCert.orb 33 ⟨1,2,3,4,0⟩, TermCert.orb 157 ⟨0,1,4,2,3⟩, TermCert.zero, TermCert.orb 159 ⟨0,1,4,2,3⟩⟩,
  ⟨770, ⟨1,2,4,7⟩, ⟨0,1,0,2⟩, 0, 3, TermCert.zero, TermCert.orb 25 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 145 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 149 ⟨0,1,3,4,2⟩⟩,
  ⟨-926, ⟨1,2,4,7⟩, ⟨0,1,0,2⟩, 0, 8, TermCert.zero, TermCert.orb 25 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 160 ⟨2,3,4,0,1⟩, TermCert.orb 162 ⟨0,1,4,2,3⟩, TermCert.zero⟩,
  ⟨770, ⟨1,2,4,7⟩, ⟨0,1,1,1⟩, 0, 3, TermCert.zero, TermCert.zero, TermCert.orb 36 ⟨1,2,3,4,0⟩, TermCert.orb 146 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 150 ⟨0,1,3,4,2⟩⟩,
  ⟨-714, ⟨1,2,4,7⟩, ⟨0,1,1,1⟩, 0, 5, TermCert.zero, TermCert.zero, TermCert.orb 36 ⟨1,2,3,4,0⟩, TermCert.orb 157 ⟨2,3,0,4,1⟩, TermCert.zero, TermCert.orb 160 ⟨0,1,2,4,3⟩⟩,
  ⟨848, ⟨1,2,4,7⟩, ⟨0,1,1,2⟩, 0, 5, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 158 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 161 ⟨0,1,2,4,3⟩⟩,
  ⟨-2488, ⟨1,2,4,7⟩, ⟨0,1,1,2⟩, 0, 8, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 161 ⟨2,3,4,0,1⟩, TermCert.orb 163 ⟨0,1,4,2,3⟩, TermCert.zero⟩,
  ⟨770, ⟨1,2,4,7⟩, ⟨0,1,2,2⟩, 0, 3, TermCert.zero, TermCert.orb 28 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 147 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 151 ⟨0,1,3,4,2⟩⟩,
  ⟨-770, ⟨1,2,4,7⟩, ⟨0,1,2,2⟩, 0, 5, TermCert.zero, TermCert.orb 28 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 159 ⟨2,3,0,4,1⟩, TermCert.orb 162 ⟨2,3,0,4,1⟩, TermCert.zero⟩,
  ⟨-2334, ⟨1,2,4,8⟩, ⟨0,1,1,0⟩, 0, 3, TermCert.zero, TermCert.zero, TermCert.orb 38 ⟨1,2,3,4,0⟩, TermCert.orb 45 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 60 ⟨0,1,3,4,2⟩⟩,
  ⟨1640, ⟨1,2,4,8⟩, ⟨0,1,1,0⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 38 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 157 ⟨2,3,4,1,0⟩, TermCert.orb 161 ⟨2,3,4,1,0⟩⟩,
  ⟨-555, ⟨1,2,4,8⟩, ⟨0,1,1,0⟩, 0, 9, TermCert.zero, TermCert.zero, TermCert.orb 38 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 183 ⟨0,1,2,3,4⟩, TermCert.orb 184 ⟨0,1,2,3,4⟩⟩,
  ⟨-2818, ⟨1,2,4,8⟩, ⟨0,1,1,1⟩, 0, 3, TermCert.zero, TermCert.zero, TermCert.orb 39 ⟨1,2,3,4,0⟩, TermCert.orb 46 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 61 ⟨0,1,3,4,2⟩⟩,
  ⟨1640, ⟨1,2,4,8⟩, ⟨0,1,1,1⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 39 ⟨1,2,3,4,0⟩, TermCert.orb 155 ⟨0,1,4,3,2⟩, TermCert.zero, TermCert.orb 163 ⟨0,1,4,3,2⟩⟩,
  ⟨593, ⟨1,2,4,8⟩, ⟨0,1,1,1⟩, 0, 9, TermCert.zero, TermCert.zero, TermCert.orb 39 ⟨1,2,3,4,0⟩, TermCert.orb 183 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 185 ⟨0,1,2,3,4⟩⟩,
  ⟨-1066, ⟨1,2,4,8⟩, ⟨0,1,1,2⟩, 0, 3, TermCert.zero, TermCert.zero, TermCert.orb 37 ⟨1,2,3,4,0⟩, TermCert.orb 47 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 62 ⟨0,1,3,4,2⟩⟩,
  ⟨1640, ⟨1,2,4,8⟩, ⟨0,1,1,2⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 37 ⟨1,2,3,4,0⟩, TermCert.orb 156 ⟨0,1,4,3,2⟩, TermCert.orb 160 ⟨0,1,4,3,2⟩, TermCert.zero⟩,
  ⟨-593, ⟨1,2,4,8⟩, ⟨0,1,1,2⟩, 0, 9, TermCert.zero, TermCert.zero, TermCert.orb 37 ⟨1,2,3,4,0⟩, TermCert.orb 184 ⟨0,1,2,4,3⟩, TermCert.orb 185 ⟨0,1,2,4,3⟩, TermCert.zero⟩,
  ⟨19, ⟨1,2,4,8⟩, ⟨0,1,2,0⟩, 0, 9, TermCert.zero, TermCert.orb 30 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.zero, TermCert.orb 186 ⟨0,1,2,3,4⟩, TermCert.orb 187 ⟨0,1,2,3,4⟩⟩
]

private theorem hCheckeqsChunk3 : eqsChunk3.all checkEq = true := by decide

private def eqsChunk4 : List EqCert := [
  ⟨-19, ⟨1,2,4,8⟩, ⟨0,1,2,1⟩, 0, 9, TermCert.zero, TermCert.orb 29 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 186 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 188 ⟨0,1,2,3,4⟩⟩,
  ⟨19, ⟨1,2,4,8⟩, ⟨0,1,2,2⟩, 0, 9, TermCert.zero, TermCert.orb 31 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 187 ⟨0,1,2,4,3⟩, TermCert.orb 188 ⟨0,1,2,4,3⟩, TermCert.zero⟩,
  ⟨136, ⟨1,2,5,6⟩, ⟨0,1,0,1⟩, 0, 3, TermCert.zero, TermCert.orb 41 ⟨1,2,3,4,0⟩, TermCert.orb 57 ⟨1,2,3,4,0⟩, TermCert.orb 152 ⟨0,1,3,4,2⟩, TermCert.zero, TermCert.orb 154 ⟨0,1,3,4,2⟩⟩,
  ⟨574, ⟨1,2,5,9⟩, ⟨0,1,2,2⟩, 0, 6, TermCert.zero, TermCert.orb 52 ⟨1,2,3,4,0⟩, TermCert.orb 54 ⟨1,2,3,4,0⟩, TermCert.orb 189 ⟨2,3,1,4,0⟩, TermCert.orb 189 ⟨3,2,1,4,0⟩, TermCert.zero⟩,
  ⟨-770, ⟨1,3,4,7⟩, ⟨0,0,0,1⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 74 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 144 ⟨0,2,3,4,1⟩, TermCert.orb 145 ⟨0,2,3,4,1⟩⟩,
  ⟨770, ⟨1,3,4,7⟩, ⟨0,0,0,1⟩, 0, 5, TermCert.zero, TermCert.zero, TermCert.orb 74 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 164 ⟨2,3,0,4,1⟩, TermCert.orb 165 ⟨2,3,0,4,1⟩⟩,
  ⟨-770, ⟨1,3,4,7⟩, ⟨0,0,1,1⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 76 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 146 ⟨0,2,3,4,1⟩, TermCert.orb 147 ⟨0,2,3,4,1⟩⟩,
  ⟨770, ⟨1,3,4,7⟩, ⟨0,0,1,1⟩, 0, 5, TermCert.zero, TermCert.zero, TermCert.orb 76 ⟨1,2,3,4,0⟩, TermCert.orb 169 ⟨2,3,0,4,1⟩, TermCert.zero, TermCert.orb 174 ⟨2,3,0,4,1⟩⟩,
  ⟨770, ⟨1,3,4,7⟩, ⟨0,0,1,2⟩, 0, 5, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 170 ⟨2,3,0,4,1⟩, TermCert.zero, TermCert.orb 175 ⟨2,3,0,4,1⟩⟩,
  ⟨-770, ⟨1,3,4,7⟩, ⟨0,1,0,1⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 80 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.zero, TermCert.orb 149 ⟨0,2,3,4,1⟩⟩,
  ⟨-106, ⟨1,3,4,7⟩, ⟨0,1,0,1⟩, 0, 5, TermCert.zero, TermCert.zero, TermCert.orb 80 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 166 ⟨2,3,0,4,1⟩, TermCert.orb 167 ⟨2,3,0,4,1⟩⟩,
  ⟨-770, ⟨1,3,4,7⟩, ⟨0,1,0,2⟩, 0, 2, TermCert.zero, TermCert.orb 72 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 148 ⟨0,2,3,4,1⟩⟩,
  ⟨-770, ⟨1,3,4,7⟩, ⟨0,1,1,1⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 81 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.zero, TermCert.orb 151 ⟨0,2,3,4,1⟩⟩,
  ⟨-106, ⟨1,3,4,7⟩, ⟨0,1,1,1⟩, 0, 5, TermCert.zero, TermCert.zero, TermCert.orb 81 ⟨1,2,3,4,0⟩, TermCert.orb 168 ⟨2,3,0,4,1⟩, TermCert.zero, TermCert.orb 172 ⟨2,3,0,4,1⟩⟩,
  ⟨-106, ⟨1,3,4,7⟩, ⟨0,1,1,2⟩, 0, 8, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 171 ⟨2,3,4,0,1⟩, TermCert.orb 173 ⟨2,3,4,0,1⟩, TermCert.zero⟩,
  ⟨-770, ⟨1,3,4,7⟩, ⟨0,1,2,2⟩, 0, 2, TermCert.zero, TermCert.orb 73 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 150 ⟨0,2,3,4,1⟩⟩,
  ⟨770, ⟨1,3,4,8⟩, ⟨0,0,1,0⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 78 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 45 ⟨0,2,3,4,1⟩, TermCert.orb 50 ⟨0,2,3,4,1⟩⟩,
  ⟨-770, ⟨1,3,4,8⟩, ⟨0,0,1,0⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 78 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 169 ⟨2,3,4,1,0⟩, TermCert.orb 170 ⟨2,3,4,1,0⟩⟩,
  ⟨770, ⟨1,3,4,8⟩, ⟨0,0,1,1⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 79 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 46 ⟨0,2,3,4,1⟩, TermCert.orb 52 ⟨0,2,3,4,1⟩⟩,
  ⟨-770, ⟨1,3,4,8⟩, ⟨0,0,1,1⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 79 ⟨1,2,3,4,0⟩, TermCert.orb 164 ⟨2,3,4,1,0⟩, TermCert.zero, TermCert.orb 175 ⟨2,3,4,1,0⟩⟩,
  ⟨498, ⟨1,3,4,8⟩, ⟨0,0,1,2⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 77 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 47 ⟨0,2,3,4,1⟩, TermCert.orb 51 ⟨0,2,3,4,1⟩⟩,
  ⟨-770, ⟨1,3,4,8⟩, ⟨0,0,1,2⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 77 ⟨1,2,3,4,0⟩, TermCert.orb 165 ⟨2,3,4,1,0⟩, TermCert.orb 174 ⟨2,3,4,1,0⟩, TermCert.zero⟩,
  ⟨-106, ⟨1,3,4,8⟩, ⟨0,1,1,0⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 83 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.zero, TermCert.orb 65 ⟨0,2,3,4,1⟩⟩,
  ⟨106, ⟨1,3,4,8⟩, ⟨0,1,1,0⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 83 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 168 ⟨2,3,4,1,0⟩, TermCert.orb 171 ⟨2,3,4,1,0⟩⟩,
  ⟨-106, ⟨1,3,4,8⟩, ⟨0,1,1,1⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 84 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.zero, TermCert.orb 67 ⟨0,2,3,4,1⟩⟩,
  ⟨106, ⟨1,3,4,8⟩, ⟨0,1,1,1⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 84 ⟨1,2,3,4,0⟩, TermCert.orb 166 ⟨2,3,4,1,0⟩, TermCert.zero, TermCert.orb 173 ⟨2,3,4,1,0⟩⟩,
  ⟨166, ⟨1,3,4,8⟩, ⟨0,1,1,2⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 82 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.zero, TermCert.orb 66 ⟨0,2,3,4,1⟩⟩,
  ⟨106, ⟨1,3,4,8⟩, ⟨0,1,1,2⟩, 0, 7, TermCert.zero, TermCert.zero, TermCert.orb 82 ⟨1,2,3,4,0⟩, TermCert.orb 167 ⟨2,3,4,1,0⟩, TermCert.orb 172 ⟨2,3,4,1,0⟩, TermCert.zero⟩,
  ⟨68, ⟨1,3,5,6⟩, ⟨0,0,1,2⟩, 0, 2, TermCert.zero, TermCert.orb 96 ⟨1,2,3,4,0⟩, TermCert.orb 98 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 153 ⟨0,2,3,4,1⟩, TermCert.orb 153 ⟨0,2,4,3,1⟩⟩,
  ⟨151, ⟨1,3,5,8⟩, ⟨0,0,0,0⟩, 0, 2, TermCert.zero, TermCert.orb 97 ⟨1,2,3,4,0⟩, TermCert.orb 97 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 68 ⟨0,2,3,4,1⟩, TermCert.orb 68 ⟨0,2,3,4,1⟩⟩
]

private theorem hCheckeqsChunk4 : eqsChunk4.all checkEq = true := by decide

private def eqsChunk5 : List EqCert := [
  ⟨302, ⟨1,3,5,8⟩, ⟨0,1,1,1⟩, 0, 2, TermCert.zero, TermCert.orb 87 ⟨1,2,3,4,0⟩, TermCert.orb 106 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.zero, TermCert.orb 70 ⟨2,0,3,4,1⟩⟩,
  ⟨18, ⟨1,4,7,10⟩, ⟨0,0,0,1⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 111 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 176 ⟨0,2,3,4,1⟩, TermCert.orb 177 ⟨0,2,3,4,1⟩⟩,
  ⟨18, ⟨1,4,7,10⟩, ⟨0,0,1,1⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 114 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 178 ⟨0,2,3,4,1⟩, TermCert.orb 179 ⟨0,2,3,4,1⟩⟩,
  ⟨18, ⟨1,4,7,10⟩, ⟨0,0,1,2⟩, 0, 8, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 181 ⟨2,3,0,4,1⟩, TermCert.zero, TermCert.orb 182 ⟨3,4,0,2,1⟩⟩,
  ⟨-28, ⟨1,4,7,11⟩, ⟨0,0,0,0⟩, 0, 10, TermCert.zero, TermCert.orb 112 ⟨1,2,3,4,0⟩, TermCert.orb 112 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 180 ⟨2,3,4,1,0⟩, TermCert.orb 180 ⟨2,3,4,1,0⟩⟩,
  ⟨-18, ⟨1,4,7,11⟩, ⟨0,0,1,0⟩, 0, 10, TermCert.zero, TermCert.zero, TermCert.orb 116 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 178 ⟨3,4,2,1,0⟩, TermCert.orb 181 ⟨2,3,4,1,0⟩⟩,
  ⟨-38, ⟨1,4,7,11⟩, ⟨0,0,1,0⟩, 0, 12, TermCert.zero, TermCert.zero, TermCert.orb 116 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 190 ⟨0,1,2,3,4⟩, TermCert.orb 191 ⟨0,1,2,3,4⟩⟩,
  ⟨-18, ⟨1,4,7,11⟩, ⟨0,0,1,1⟩, 0, 10, TermCert.zero, TermCert.zero, TermCert.orb 117 ⟨1,2,3,4,0⟩, TermCert.orb 176 ⟨2,3,4,1,0⟩, TermCert.zero, TermCert.orb 182 ⟨3,4,2,1,0⟩⟩,
  ⟨-38, ⟨1,4,7,11⟩, ⟨0,0,1,1⟩, 0, 12, TermCert.zero, TermCert.zero, TermCert.orb 117 ⟨1,2,3,4,0⟩, TermCert.orb 190 ⟨0,1,2,4,3⟩, TermCert.zero, TermCert.orb 192 ⟨0,1,2,3,4⟩⟩,
  ⟨-18, ⟨1,4,7,11⟩, ⟨0,0,1,2⟩, 0, 10, TermCert.zero, TermCert.zero, TermCert.orb 115 ⟨1,2,3,4,0⟩, TermCert.orb 177 ⟨2,3,4,1,0⟩, TermCert.orb 179 ⟨3,4,2,1,0⟩, TermCert.zero⟩,
  ⟨38, ⟨1,4,7,11⟩, ⟨0,0,1,2⟩, 0, 12, TermCert.zero, TermCert.zero, TermCert.orb 115 ⟨1,2,3,4,0⟩, TermCert.orb 191 ⟨0,1,2,4,3⟩, TermCert.orb 192 ⟨0,1,2,4,3⟩, TermCert.zero⟩,
  ⟨-19, ⟨1,4,7,11⟩, ⟨0,1,2,0⟩, 0, 12, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.zero, TermCert.orb 193 ⟨0,1,2,3,4⟩, TermCert.orb 193 ⟨0,2,1,3,4⟩⟩,
  ⟨-38, ⟨1,4,8,9⟩, ⟨0,1,0,1⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 119 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 183 ⟨0,2,3,4,1⟩, TermCert.orb 187 ⟨0,2,3,4,1⟩⟩,
  ⟨38, ⟨1,4,8,9⟩, ⟨0,1,0,1⟩, 0, 10, TermCert.zero, TermCert.zero, TermCert.orb 119 ⟨1,2,3,4,0⟩, TermCert.orb 190 ⟨0,2,3,4,1⟩, TermCert.orb 190 ⟨2,0,4,3,1⟩, TermCert.orb 193 ⟨0,1,3,4,2⟩⟩,
  ⟨-604, ⟨1,4,8,11⟩, ⟨0,1,0,0⟩, 0, 2, TermCert.zero, TermCert.zero, TermCert.orb 120 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 108 ⟨1,2,3,4,0⟩, TermCert.orb 109 ⟨1,2,3,4,0⟩⟩,
  ⟨-574, ⟨1,5,6,8⟩, ⟨0,1,2,0⟩, 0, 2, TermCert.zero, TermCert.orb 121 ⟨1,2,3,4,0⟩, TermCert.orb 125 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 189 ⟨1,2,3,4,0⟩, TermCert.orb 189 ⟨1,3,2,4,0⟩⟩,
  ⟨574, ⟨1,5,6,8⟩, ⟨0,1,2,0⟩, 0, 7, TermCert.zero, TermCert.orb 121 ⟨1,2,3,4,0⟩, TermCert.orb 125 ⟨1,2,3,4,0⟩, TermCert.zero, TermCert.orb 184 ⟨2,3,4,1,0⟩, TermCert.orb 184 ⟨2,4,3,1,0⟩⟩
]

private theorem hCheckeqsChunk5 : eqsChunk5.all checkEq = true := by decide

private def eqsList : List EqCert := eqsChunk0 ++ eqsChunk1 ++ eqsChunk2 ++ eqsChunk3 ++ eqsChunk4 ++ eqsChunk5

private theorem hCheckEqs : eqsList.all checkEq = true := by
  simp only [eqsList, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hCheckeqsChunk0, hCheckeqsChunk1⟩, hCheckeqsChunk2⟩, hCheckeqsChunk3⟩, hCheckeqsChunk4⟩, hCheckeqsChunk5⟩

private def normVs : Fin 5 → Fin 13 := toV5 ⟨0, 1, 4, 7, 10⟩

private def checkNormIdx (idx : Fin 243) : Bool :=
  match normArr[idx.val]? with
  | some tc => checkTerm normVs (decode5N idx) tc
  | none => false

private theorem hNormInj : isInj5 normVs = true := by decide
private theorem hNormSz : normArr.size = 243 := by decide
private theorem hNormPart0 : ((List.finRange 243).take 81).all checkNormIdx = true := by decide
private theorem hNormPart1 : (((List.finRange 243).drop 81).take 81).all checkNormIdx = true := by decide
private theorem hNormPart2 : ((List.finRange 243).drop 162).all checkNormIdx = true := by decide

private theorem hNormAll : (List.finRange 243).all checkNormIdx = true := by
  have hsplit : List.finRange 243 =
      (List.finRange 243).take 81 ++ ((List.finRange 243).drop 81).take 81 ++ (List.finRange 243).drop 162 := by
    conv_lhs => rw [← List.take_append_drop 81 (List.finRange 243)]
    conv_lhs => rw [← List.take_append_drop 81 ((List.finRange 243).drop 81)]
    simp [List.drop_drop, List.append_assoc]
  rw [hsplit, List.all_append, List.all_append, hNormPart0, hNormPart1, hNormPart2]
  rfl

private def addCoeff (arr : Array Int) (tc : TermCert) (delta : Int) : Array Int :=
  match tc with
  | .zero => arr
  | .orb k _ => if h : k < arr.size then arr.set k (arr[k] + delta) else arr

private def stepEq (acc : Array Int) (e : EqCert) : Array Int :=
  let acc := addCoeff acc e.c10 e.mult
  let acc := addCoeff acc e.c11 e.mult
  let acc := addCoeff acc e.c12 e.mult
  let acc := addCoeff acc e.c20 (-e.mult)
  let acc := addCoeff acc e.c21 (-e.mult)
  addCoeff acc e.c22 (-e.mult)

private def buildCoeffs : Array Int :=
  let init : Array Int := Array.replicate repsArr.size 0
  let afterEqs := eqsList.foldl stepEq init
  let afterNorm := normArr.foldl (fun acc tc => addCoeff acc tc (-1)) afterEqs
  slacksList.foldl (fun acc p =>
    if h : p.1 < acc.size then acc.set p.1 (acc[p.1] - (p.2 : Int)) else acc) afterNorm

private theorem hCheckSlacks : slacksList.all (fun p => p.1 < repsArr.size) = true := by decide
set_option maxRecDepth 65536 in
private theorem hCheckCancel : buildCoeffs.toList.all (· == 0) = true := by decide

-- Soundness lemmas
private def valOf (mu : (Fin 5 → Fin 13) → (Fin 5 → Fin 3) → Nat) (k : Nat) : Int :=
  if h : k < repsArr.size then
    let rep := repsArr[k]
    (mu (toV5 rep.vs) (toC5 rep.cs) : Int)
  else 0

private def termVal (v : Nat → Int) (tc : TermCert) : Int :=
  match tc with
  | .zero => 0
  | .orb k _ => if k < repsArr.size then v k else 0

private lemma isInj5_sound {f : Fin 5 → Fin 13} (h : isInj5 f = true) :
    ∀ i j : Fin 5, f i = f j → i = j := by
  intro i j hij
  simp only [isInj5, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h i j
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h1
  exact h1.resolve_left (not_not.mpr hij)

private lemma isInjP5_sound {f : Fin 5 → Fin 5} (h : isInjP5 f = true) :
    ∀ i j : Fin 5, f i = f j → i = j := by
  intro i j hij
  simp only [isInjP5, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h i j
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h1
  exact h1.resolve_left (not_not.mpr hij)

private lemma checkTerm_sound
    {mu : (Fin 5 → Fin 13) → (Fin 5 → Fin 3) → Nat}
    (hinv : ∀ (vs vs' : Fin 5 → Fin 13) (pi : Fin 5 → Fin 5) (cs cs' : Fin 5 → Fin 3),
      (∀ i j : Fin 5, vs i = vs j → i = j) →
      (∀ i j : Fin 5, vs' i = vs' j → i = j) →
      (∀ i j : Fin 5, pi i = pi j → i = j) →
      (∀ i j : Fin 5, d2N (vs i) (vs j) = d2N (vs' (pi i)) (vs' (pi j))) →
      (∀ i j : Fin 5, (cs i = cs j ↔ cs' (pi i) = cs' (pi j))) →
      mu vs cs = mu vs' cs')
    (hprop : ∀ (vs : Fin 5 → Fin 13) (cs : Fin 5 → Fin 3),
      (∃ i j : Fin 5, adjN (vs i) (vs j) = true ∧ cs i = cs j) → mu vs cs = 0)
    {vs : Fin 5 → Fin 13} {cs : Fin 5 → Fin 3} {tc : TermCert}
    (h : checkTerm vs cs tc = true) :
    (mu vs cs : Int) = termVal (valOf mu) tc := by
  cases tc with
  | zero =>
    simp only [checkTerm, hasBadEdge, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨i, j, hadj, hcs⟩
    have hz := hprop vs cs ⟨i, j, hadj, hcs⟩
    simp [termVal, hz]
  | orb k piT =>
    simp only [checkTerm, checkMatch] at h
    by_cases hk : k < repsArr.size
    · simp only [hk, ↓reduceDIte, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨hinj1, hinj2⟩, hinjp⟩, hall⟩
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
        beq_iff_eq] at hall
      have heq := hinv vs (toV5 repsArr[k].vs) (toP5 piT) cs (toC5 repsArr[k].cs)
        (isInj5_sound hinj1) (isInj5_sound hinj2) (isInjP5_sound hinjp)
        (fun i j => by rw [d2N_eq_d2Fast, d2N_eq_d2Fast]; exact (hall i j).1)
        (fun i j => by
          have hc := (hall i j).2
          constructor <;> intro hij
          · have : (cs i == cs j) = true := beq_iff_eq.mpr hij
            rw [this] at hc; exact beq_iff_eq.mp hc.symm
          · have : (toC5 repsArr[k].cs (toP5 piT i) == toC5 repsArr[k].cs (toP5 piT j)) = true :=
              beq_iff_eq.mpr hij
            rw [this] at hc; exact beq_iff_eq.mp hc)
      simp [termVal, valOf, hk, heq]
    · simp [hk] at h

private lemma checkEq_sound
    {mu : (Fin 5 → Fin 13) → (Fin 5 → Fin 3) → Nat}
    (hinv : ∀ (vs vs' : Fin 5 → Fin 13) (pi : Fin 5 → Fin 5) (cs cs' : Fin 5 → Fin 3),
      (∀ i j : Fin 5, vs i = vs j → i = j) →
      (∀ i j : Fin 5, vs' i = vs' j → i = j) →
      (∀ i j : Fin 5, pi i = pi j → i = j) →
      (∀ i j : Fin 5, d2N (vs i) (vs j) = d2N (vs' (pi i)) (vs' (pi j))) →
      (∀ i j : Fin 5, (cs i = cs j ↔ cs' (pi i) = cs' (pi j))) →
      mu vs cs = mu vs' cs')
    (hprop : ∀ (vs : Fin 5 → Fin 13) (cs : Fin 5 → Fin 3),
      (∃ i j : Fin 5, adjN (vs i) (vs j) = true ∧ cs i = cs j) → mu vs cs = 0)
    (hmarg : ∀ (vs : Fin 5 → Fin 13) (w1 w2 : Fin 13) (cs : Fin 5 → Fin 3),
      (∀ i j : Fin 5, i.val < 4 → j.val < 4 → vs i = vs j → i = j) →
      (∀ i : Fin 5, i.val < 4 → w1 ≠ vs i ∧ w2 ≠ vs i) →
      ((List.finRange 3).foldl (fun (acc : Nat) (cw : Fin 3) =>
        acc + mu (fun i => if i.val == 4 then w1 else vs i)
                 (fun i => if i.val == 4 then cw else cs i)) 0) =
      ((List.finRange 3).foldl (fun (acc : Nat) (cw : Fin 3) =>
        acc + mu (fun i => if i.val == 4 then w2 else vs i)
                 (fun i => if i.val == 4 then cw else cs i)) 0))
    {e : EqCert} (he : checkEq e = true) :
    termVal (valOf mu) e.c10 + termVal (valOf mu) e.c11 + termVal (valOf mu) e.c12 -
    termVal (valOf mu) e.c20 - termVal (valOf mu) e.c21 - termVal (valOf mu) e.c22 = 0 := by
  simp only [checkEq, Bool.and_eq_true] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨hinj4, hfresh⟩, ht10⟩, ht11⟩, ht12⟩, ht20⟩, ht21⟩, ht22⟩
  let vs := toV4w e.vs4 0
  let cs := toC4w e.cs4 ⟨0, by decide⟩
  let w1f : Fin 13 := ⟨e.w1 % 13, Nat.mod_lt _ (by decide)⟩
  let w2f : Fin 13 := ⟨e.w2 % 13, Nat.mod_lt _ (by decide)⟩
  have h1 : ∀ i j : Fin 5, i.val < 4 → j.val < 4 → vs i = vs j → i = j := by
    intro i j hi hj hij
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
      beq_iff_eq] at hinj4
    have := hinj4 i j
    rcases this with (hnot | hne) | heq
    · rcases hnot with hni | hnj
      · exact absurd hi hni
      · exact absurd hj hnj
    · exact absurd hij hne
    · exact heq
  have h2 : ∀ i : Fin 5, i.val < 4 → w1f ≠ vs i ∧ w2f ≠ vs i := by
    intro i hi
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, bne_iff_ne] at hfresh
    exact (hfresh i).resolve_left (not_not.mpr hi)
  have hm := hmarg vs w1f w2f cs h1 h2
  have hvs1 : (fun i : Fin 5 => if i.val == 4 then w1f else vs i) = toV4w e.vs4 e.w1 := by
    funext i; fin_cases i <;> rfl
  have hvs2 : (fun i : Fin 5 => if i.val == 4 then w2f else vs i) = toV4w e.vs4 e.w2 := by
    funext i; fin_cases i <;> rfl
  have hcsf : ∀ cw : Fin 3, (fun i : Fin 5 => if i.val == 4 then cw else cs i) = toC4w e.cs4 cw := by
    intro cw; funext i; fin_cases i <;> rfl
  have hfin3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  rw [hfin3] at hm
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hvs1, hvs2, hcsf] at hm
  have hmZ : (mu (toV4w e.vs4 e.w1) (toC4w e.cs4 ⟨0, by decide⟩) : Int) +
      (mu (toV4w e.vs4 e.w1) (toC4w e.cs4 ⟨1, by decide⟩) : Int) +
      (mu (toV4w e.vs4 e.w1) (toC4w e.cs4 ⟨2, by decide⟩) : Int) =
      (mu (toV4w e.vs4 e.w2) (toC4w e.cs4 ⟨0, by decide⟩) : Int) +
      (mu (toV4w e.vs4 e.w2) (toC4w e.cs4 ⟨1, by decide⟩) : Int) +
      (mu (toV4w e.vs4 e.w2) (toC4w e.cs4 ⟨2, by decide⟩) : Int) := by exact_mod_cast hm
  rw [checkTerm_sound hinv hprop ht10, checkTerm_sound hinv hprop ht11,
      checkTerm_sound hinv hprop ht12, checkTerm_sound hinv hprop ht20,
      checkTerm_sound hinv hprop ht21, checkTerm_sound hinv hprop ht22] at hmZ
  omega

private def dot (cs : Array Int) (v : Nat → Int) : Int :=
  ∑ k ∈ Finset.range cs.size, cs.getD k 0 * v k

private lemma dot_set (cs : Array Int) (k : Nat) (hk : k < cs.size) (d : Int) (v : Nat → Int) :
    dot (cs.set k (cs[k] + d) hk) v = dot cs v + d * v k := by
  unfold dot
  rw [Array.size_set]
  have hmem : k ∈ Finset.range cs.size := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hgetk : (cs.set k (cs[k] + d) hk).getD k 0 = cs.getD k 0 + d := by
    simp [Array.getD, hk]
  have hrest : ∑ x ∈ (Finset.range cs.size).erase k, (cs.set k (cs[k] + d) hk).getD x 0 * v x =
      ∑ x ∈ (Finset.range cs.size).erase k, cs.getD x 0 * v x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ k := (Finset.mem_erase.mp hx).1
    have hlt : x < cs.size := Finset.mem_range.mp (Finset.mem_erase.mp hx).2
    simp [Array.getD, hlt, Array.getElem_set_ne, hne.symm]
  rw [hgetk, hrest]
  ring

private lemma dot_addCoeff (cs : Array Int) (hsz : cs.size = repsArr.size)
    (tc : TermCert) (d : Int) (v : Nat → Int) :
    (addCoeff cs tc d).size = repsArr.size ∧
    dot (addCoeff cs tc d) v = dot cs v + d * termVal v tc := by
  cases tc with
  | zero =>
    simp [addCoeff, termVal, hsz]
  | orb k piT =>
    by_cases hk : k < cs.size
    · have hk' : k < repsArr.size := hsz ▸ hk
      simp only [addCoeff, termVal, hk, hk', ↓reduceDIte, ↓reduceIte]
      exact ⟨by rw [Array.size_set, hsz], dot_set cs k hk d v⟩
    · have hk' : ¬ k < repsArr.size := hsz ▸ hk
      simp [addCoeff, termVal, hk', hsz]

private lemma dot_zero (cs : Array Int) (h : cs.toList.all (· == 0) = true) (v : Nat → Int) :
    dot cs v = 0 := by
  unfold dot
  apply Finset.sum_eq_zero
  intro k hk
  have hlt : k < cs.size := Finset.mem_range.mp hk
  have hall := List.all_eq_true.mp h cs[k] (Array.getElem_mem_toList hlt)
  have h0 : cs[k] = 0 := beq_iff_eq.mp hall
  simp [Array.getD, hlt, h0]

private lemma dot_replicate_zero (n : Nat) (v : Nat → Int) :
    dot (Array.replicate n (0 : Int)) v = 0 := by
  unfold dot
  apply Finset.sum_eq_zero
  intro k hk
  have hlt : k < (Array.replicate n (0 : Int)).size := Finset.mem_range.mp hk
  simp [Array.getD]

end Spider43SA

set_option maxRecDepth 8192

/-- Machine-checked Farkas certificate refuting any S_3- and d2-invariant Level-5
Sherali-Adams 3-coloring pseudo-distribution on Spider(4,3) (task 1fdd2d081eec). -/
theorem task_1fdd2d081eec :
  let adjDir : Nat → Nat → Bool := fun a b =>
    (a == 0 && (b == 1 || b == 4 || b == 7 || b == 10)) ||
    (a == 1 && b == 2) || (a == 2 && b == 3) ||
    (a == 4 && b == 5) || (a == 5 && b == 6) ||
    (a == 7 && b == 8) || (a == 8 && b == 9) ||
    (a == 10 && b == 11) || (a == 11 && b == 12)
  let adj : Fin 13 → Fin 13 → Bool := fun u v => adjDir u.val v.val || adjDir v.val u.val
  let d2 : Fin 13 → Fin 13 → Nat := fun u v =>
    if u.val == v.val then 0
    else if adj u v then 1
    else if (List.finRange 13).any (fun w => adj u w && adj w v) then 2
    else 3
  let decode5 : Fin 243 → Fin 5 → Fin 3 := fun idx i =>
    ⟨(idx.val / 3 ^ i.val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩
  ¬ ∃ (D : Nat) (mu : (Fin 5 → Fin 13) → (Fin 5 → Fin 3) → Nat),
    0 < D ∧
    (∀ (vs vs' : Fin 5 → Fin 13) (pi : Fin 5 → Fin 5) (cs cs' : Fin 5 → Fin 3),
      (∀ i j : Fin 5, vs i = vs j → i = j) →
      (∀ i j : Fin 5, vs' i = vs' j → i = j) →
      (∀ i j : Fin 5, pi i = pi j → i = j) →
      (∀ i j : Fin 5, d2 (vs i) (vs j) = d2 (vs' (pi i)) (vs' (pi j))) →
      (∀ i j : Fin 5, (cs i = cs j ↔ cs' (pi i) = cs' (pi j))) →
      mu vs cs = mu vs' cs') ∧
    (∀ (vs : Fin 5 → Fin 13) (cs : Fin 5 → Fin 3),
      (∃ i j : Fin 5, adj (vs i) (vs j) = true ∧ cs i = cs j) → mu vs cs = 0) ∧
    (∀ (vs : Fin 5 → Fin 13), (∀ i j : Fin 5, vs i = vs j → i = j) →
      ((List.finRange 243).foldl (fun (acc : Nat) (idx : Fin 243) =>
        acc + mu vs (decode5 idx)) 0) = D) ∧
    (∀ (vs : Fin 5 → Fin 13) (w1 w2 : Fin 13) (cs : Fin 5 → Fin 3),
      (∀ i j : Fin 5, i.val < 4 → j.val < 4 → vs i = vs j → i = j) →
      (∀ i : Fin 5, i.val < 4 → w1 ≠ vs i ∧ w2 ≠ vs i) →
      ((List.finRange 3).foldl (fun (acc : Nat) (cw : Fin 3) =>
        acc + mu (fun i => if i.val == 4 then w1 else vs i)
                 (fun i => if i.val == 4 then cw else cs i)) 0) =
      ((List.finRange 3).foldl (fun (acc : Nat) (cw : Fin 3) =>
        acc + mu (fun i => if i.val == 4 then w2 else vs i)
                 (fun i => if i.val == 4 then cw else cs i)) 0)) := by
  intro adjDir adj d2 decode5
  rintro ⟨D, mu, hD, hinv, hprop, hnorm, hmarg⟩
  open Spider43SA in
  let v := valOf mu
  have hEqFold : ∀ (l : List EqCert) (acc : Array Int),
      acc.size = repsArr.size → dot acc v = 0 →
      (∀ e ∈ l, checkEq e = true) →
      (l.foldl stepEq acc).size = repsArr.size ∧ dot (l.foldl stepEq acc) v = 0 := by
    intro l
    induction l with
    | nil => intro acc hs hd _; exact ⟨hs, hd⟩
    | cons e es ih =>
      intro acc hs hd hall
      have he : checkEq e = true := hall e (List.mem_cons_self ..)
      have hes : ∀ e' ∈ es, checkEq e' = true := fun e' h => hall e' (List.mem_cons_of_mem _ h)
      have h0 := checkEq_sound hinv hprop hmarg he
      have s1 := dot_addCoeff acc hs e.c10 e.mult v
      have s2 := dot_addCoeff _ s1.1 e.c11 e.mult v
      have s3 := dot_addCoeff _ s2.1 e.c12 e.mult v
      have s4 := dot_addCoeff _ s3.1 e.c20 (-e.mult) v
      have s5 := dot_addCoeff _ s4.1 e.c21 (-e.mult) v
      have s6 := dot_addCoeff _ s5.1 e.c22 (-e.mult) v
      apply ih _ s6.1
      · rw [s6.2, s5.2, s4.2, s3.2, s2.2, s1.2, hd]
        have hlin : 0 + e.mult * termVal v e.c10 + e.mult * termVal v e.c11 + e.mult * termVal v e.c12 +
               -e.mult * termVal v e.c20 + -e.mult * termVal v e.c21 + -e.mult * termVal v e.c22 =
               e.mult * (termVal v e.c10 + termVal v e.c11 + termVal v e.c12 -
                    termVal v e.c20 - termVal v e.c21 - termVal v e.c22) := by ring
        rw [hlin, h0, mul_zero]
      · exact hes
  have hAfterEqs :
      let afterEqs := eqsList.foldl stepEq (Array.replicate repsArr.size 0)
      afterEqs.size = repsArr.size ∧ dot afterEqs v = 0 := by
    apply hEqFold eqsList (Array.replicate repsArr.size 0) (Array.size_replicate ..)
      (dot_replicate_zero repsArr.size v)
    exact List.all_eq_true.mp hCheckEqs
  have hD_eq : (D : Int) = (List.finRange 243).foldl (fun acc idx => acc + termVal v (normArr.getD idx.val .zero)) 0 := by
    have hn := hnorm normVs (isInj5_sound hNormInj)
    have hfold : ∀ (l : List (Fin 243)) (acc : Nat),
        (∀ idx ∈ l, (mu normVs (decode5N idx) : Int) = termVal v (normArr.getD idx.val .zero)) →
        ((l.foldl (fun a idx => a + mu normVs (decode5N idx)) acc : Nat) : Int) =
        l.foldl (fun a idx => a + termVal v (normArr.getD idx.val .zero)) (acc : Int) := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons x xs ih =>
        intro acc hl
        simp only [List.foldl_cons]
        rw [ih (acc + mu normVs (decode5N x)) (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        have hx := hl x (List.mem_cons_self ..)
        push_cast
        rw [hx]
    have hmatch : ∀ idx ∈ List.finRange 243,
        (mu normVs (decode5N idx) : Int) = termVal v (normArr.getD idx.val .zero) := by
      intro idx _
      have hall := List.all_eq_true.mp hNormAll idx (List.mem_finRange idx)
      have hlt : idx.val < normArr.size := by rw [hNormSz]; exact idx.isLt
      simp only [checkNormIdx, Array.getElem?_eq_getElem hlt] at hall
      have hget : normArr.getD idx.val .zero = normArr[idx.val] := by simp [Array.getD, hlt]
      rw [hget]
      exact checkTerm_sound hinv hprop hall
    have h1 := hfold (List.finRange 243) 0 hmatch
    have h2 : (D : Int) = ((List.finRange 243).foldl (fun a idx => a + mu normVs (decode5N idx)) 0 : Nat) := by
      exact_mod_cast hn.symm
    simpa using h2.trans h1
  have hNormFold : ∀ (l : List TermCert) (acc : Array Int) (s : Int),
      acc.size = repsArr.size → dot acc v = s →
      (l.foldl (fun a tc => addCoeff a tc (-1)) acc).size = repsArr.size ∧
      dot (l.foldl (fun a tc => addCoeff a tc (-1)) acc) v =
        s - l.foldl (fun a tc => a + termVal v tc) 0 := by
    intro l
    induction l with
    | nil => intro acc s hs hd; simp [hs, hd]
    | cons tc tcs ih =>
      intro acc s hs hd
      simp only [List.foldl_cons]
      have s1 := dot_addCoeff acc hs tc (-1) v
      have ih1 := ih (addCoeff acc tc (-1)) (s - termVal v tc) s1.1 (by rw [s1.2, hd]; ring)
      refine ⟨ih1.1, ?_⟩
      rw [ih1.2]
      have hshift : ∀ (xs : List TermCert) (a : Int),
          xs.foldl (fun x y => x + termVal v y) a = a + xs.foldl (fun x y => x + termVal v y) 0 := by
        intro xs
        induction xs with
        | nil => intro a; simp
        | cons y ys ihy =>
          intro a
          simp only [List.foldl_cons, zero_add]
          rw [ihy (a + termVal v y), ihy (termVal v y)]
          ring
      rw [hshift tcs (0 + termVal v tc)]
      ring
  have hListNorm : normArr.toList.foldl (fun a tc => a + termVal v tc) 0 =
      (List.finRange 243).foldl (fun a idx => a + termVal v (normArr.getD idx.val .zero)) 0 := by
    have hmap : normArr.toList = (List.finRange 243).map (fun idx => normArr.getD idx.val .zero) := by
      apply List.ext_getElem
      · simp [hNormSz]
      · intro i h1 h2
        have hlt : i < normArr.size := by simpa using h1
        simp [Array.getD, hlt]
    rw [hmap, List.foldl_map]
  have hSlacksFold : ∀ (l : List (Nat × Nat)) (acc : Array Int),
      acc.size = repsArr.size →
      (∀ p ∈ l, p.1 < repsArr.size) →
      dot (l.foldl (fun a p => if h : p.1 < a.size then a.set p.1 (a[p.1] - (p.2 : Int)) else a) acc) v ≤ dot acc v := by
    intro l
    induction l with
    | nil => intro acc _ _; exact le_refl _
    | cons p ps ih =>
      intro acc hs hall
      simp only [List.foldl_cons]
      have hp : p.1 < repsArr.size := hall p (List.mem_cons_self ..)
      have hpa : p.1 < acc.size := hs.symm ▸ hp
      simp only [hpa, ↓reduceDIte]
      have hsz' : (acc.set p.1 (acc[p.1] - (p.2 : Int)) hpa).size = repsArr.size := by
        rw [Array.size_set, hs]
      have hle := ih _ hsz' (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      have hstep : dot (acc.set p.1 (acc[p.1] - (p.2 : Int)) hpa) v = dot acc v + (-(p.2 : Int)) * v p.1 := by
        have := dot_set acc p.1 hpa (-(p.2 : Int)) v
        simpa [sub_eq_add_neg] using this
      have hv0 : 0 ≤ v p.1 := by
        simp only [v, valOf, hp, ↓reduceDIte]
        exact Int.natCast_nonneg _
      have hp0 : (0 : Int) ≤ (p.2 : Int) := Int.natCast_nonneg _
      nlinarith
  have hAfterNorm := hNormFold normArr.toList _ 0 hAfterEqs.1 hAfterEqs.2
  have hAfterSlacks := hSlacksFold slacksList
    (normArr.foldl (fun a tc => addCoeff a tc (-1)) (eqsList.foldl stepEq (Array.replicate repsArr.size 0)))
    (by rw [← Array.foldl_toList]; exact hAfterNorm.1)
    (fun p hp => by
      have := List.all_eq_true.mp hCheckSlacks p hp
      exact decide_eq_true_eq.mp this)
  have hZero : dot buildCoeffs v = 0 := dot_zero buildCoeffs hCheckCancel v
  have hEqBuild : dot buildCoeffs v ≤ -(D : Int) := by
    have hdotNorm : dot (normArr.foldl (fun a tc => addCoeff a tc (-1)) (eqsList.foldl stepEq (Array.replicate repsArr.size 0))) v = -(D : Int) := by
      rw [← Array.foldl_toList, hAfterNorm.2, hListNorm, ← hD_eq]
      ring
    simpa [buildCoeffs, hdotNorm] using hAfterSlacks
  omega

#print axioms task_1fdd2d081eec

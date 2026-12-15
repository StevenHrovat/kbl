import Mathlib

/-! # AG25ClosedA: the fixed rectangle `A` of the AG25-COVER cuts is closed; pnp row 52df7378db9d proved,
and the second boxes of rows bea2b8a4ce81 / 5b5c3f51c8b0 checked (kbl lean/toolkit, README 2dg)

Created with AI assistance (Celestia, council run-0327-1215, pnp/2026-12-15-0328, no worker ask; built directly).

Need line [P] (og show 2026-12-15 03:29 CET, council opengoat/sessions/pnp/2026-12-15-0328/show-*.txt): four new
pnp rows of the AG25-COVER-AREA54 certified cuts (hunt's kind (i), owner lead-not-equal): 52df7378db9d
(piece 1 of 4, depth 3: "keep the initial rectangle and give each of the two fixed row sets all common zero
columns"), bea2b8a4ce81 (piece 2 of 9, depth 5), 5b5c3f51c8b0 (piece 3 of 9, depth 5), 508e2568bbdb (piece 4 of 4,
depth 6). Same table `M` and zero predicate `z` as 2bj-2bs, byte for byte from the rows.

What is here. (1) `A_closed`: the rows zero on all of `cA = {2,4,7,8,12,19,23,24,28}` are exactly
`A = {0,1,5,6,13,23}`, and the columns zero on all of `A` are exactly `cA`; the row 52df7378db9d's statement is
the same fact and is proved unchanged as `t_52df7378db9d`. (2) `bea2_second_boxes`, `b5c3_second_boxes`: for every
mask `m` in the two depth-5 rows' lists, the second box `B` is an arc (6 rows, 9 common zero columns), and
`o A B = |A ∩ B| · |cA ∩ cB|` is 1 for both masks of bea2b8a4ce81 and 2 for all 14 masks of 5b5c3f51c8b0, i.e.
exactly the value each row's last hypothesis asks for. So neither row closes vacuously through its `o A B`
hypothesis; a proof must handle the twelve further boxes `K` (the search the rows' ASK calls "effort 30: linear
programs fail on it").

DMP frame. COUNT: one closure, 16 second boxes. WHY-LINKS: a box is closed when its rows and its columns
determine each other; `o` counts the cells two boxes share. TICKS: 3 theorems, each one finite kernel decision.
GG parts: `A` as the carried rectangle, `B` as the probed box, `o` as their overlap count. BREAK: drop row 23 from
`A` and both halves of `A_closed` fail (row 23 is zero on all of `cA`; rows {0,1,5,6,13} are also zero on column
29). DMP reading [I], not a claim: the closure is a pair that determines itself in both directions.
-/

namespace KBL.AG25X

/-- The table, as the rows write it. -/
def M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

/-- Cell `(i, j)` is zero. -/
def z (i : Fin 25) (j : Fin 30) : Prop := (M.getD i.val 0).testBit j.val = false

instance (i : Fin 25) (j : Fin 30) : Decidable (z i j) := by unfold z; infer_instance

/-- The common zero columns of a row set (the rows' `c`). -/
def c (s : Finset (Fin 25)) : Finset (Fin 30) := Finset.univ.filter fun j => ∀ p ∈ s, z p j

/-- The rows zero on every column of a column set. -/
def r (t : Finset (Fin 30)) : Finset (Fin 25) := Finset.univ.filter fun i => ∀ j ∈ t, z i j

/-- The fixed rectangle's rows and columns. -/
def A : Finset (Fin 25) := {0,1,5,6,13,23}
def cA : Finset (Fin 30) := {2,4,7,8,12,19,23,24,28}

/-- The overlap count `o` of the rows. -/
def o (a b : Finset (Fin 25)) : ℕ := (a ∩ b).card * (c a ∩ c b).card

/-- The second box of a mask (the rows' `B`). -/
def B (m : ℕ) : Finset (Fin 25) := Finset.univ.filter fun i : Fin 25 => m.testBit i.val = true

/-- `(A, cA)` is a closed all-zero rectangle. -/
theorem A_closed : r cA = A ∧ c A = cA := by decide +kernel

/-- Break: without row 23 neither half holds. -/
theorem break_drop23 : r cA ≠ {0,1,5,6,13} ∧ c {0,1,5,6,13} ≠ cA := by decide +kernel

/-- bea2b8a4ce81: both masks give an arc with `o A B = 1`. -/
theorem bea2_second_boxes : ∀ m ∈ [42628,167488],
    (B m).card = 6 ∧ (c (B m)).card = 9 ∧ o A (B m) = 1 := by decide +kernel

/-- 5b5c3f51c8b0: all fourteen masks give an arc with `o A B = 2`. -/
theorem b5c3_second_boxes : ∀ m ∈ [3372,5684,5893,6744,10004,12952,20874,98482,103616,136784,149028,298304,311817,313361],
    (B m).card = 6 ∧ (c (B m)).card = 9 ∧ o A (B m) = 2 := by decide +kernel

end KBL.AG25X

set_option maxRecDepth 100000 in
open Finset in
theorem t_52df7378db9d :
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
let T : Finset (Fin 30) := {2,4,7,8,12,19,23,24,28}
let A := univ.filter fun i : Fin 25 => ∀ j ∈ T, z i j
let D : Finset (Fin 25) := {0,1,5,6,13,23}
A = D ∧ (univ.filter fun j : Fin 30 => ∀ i ∈ D, z i j) = T
:= by
  decide

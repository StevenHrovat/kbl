import Mathlib

/-!
# AG25 incidence table: the mask list `M` is an affine plane of order five

Toolkit brick for the pnp AG25-COVER-AREA54 certified-cut family (rows `2219e1471288`,
`7cf78e9c5b8b`, `a78003b73d09`, `8a983828058f`, all L2 t0 30p, defs none). Those rows
encode the 25 by 30 table by the mask list `M` below, with
`z i j := (M.getD i 0).testBit j = false` ("point i is not on line j"). This file checks,
by kernel `decide` (no `native_decide`), the incidence facts the rows use implicitly:

- `row_card`: each of the 25 masks has exactly 6 set bits among positions 0..29
  (each point lies on 6 lines, so each row of `z` has 24 zeros);
- `col_card`: each of the 30 bit positions is set in exactly 5 masks (each line has 5 points);
- `pair_meet`: any two distinct masks share exactly one set bit (two points span one line).

Break attempt: these are the defining counts of AG(2,5) (25 points, 30 lines, 6 lines per
point, 5 points per line, unique line through two points); a wrong mask would fail `decide`.
Created with AI assistance.
-/

namespace AG25Table

def M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,
  83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,
  269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

/-- Number of set bits of `n` among positions 0..29. -/
def pop30 (n : ℕ) : ℕ := (List.range 30).countP (fun j => n.testBit j)

theorem length_M : M.length = 25 := by decide

theorem row_card : M.all (fun n => pop30 n = 6) = true := by decide

theorem col_card :
    (List.range 30).all (fun j => M.countP (fun n => n.testBit j) = 5) = true := by decide

theorem pair_meet :
    (List.range 25).all (fun a => (List.range 25).all (fun b =>
      a == b || pop30 (M.getD a 0 &&& M.getD b 0) == 1)) = true := by decide

end AG25Table

import Mathlib

/-!
# AG25 block closure of rows 2, 3, 5, 6 (fixed second block of row 4500a69de403)

Toolkit brick 2iz for the pnp AG25-COVER-AREA54 certified-cut family, extending 2ix
(`AG25Table.lean`) and 2iy (`AG25Parallel.lean`). Row `4500a69de403` (L2 t0 30p, defs none)
fixes its second block to `b {2,3,5,6}`, where `z i j := (M.getD i 0).testBit j = false` and
`b r` pairs `r` with the columns that are zero on every row of `r`. Kernel `decide`
(no `native_decide`) checks:

- `cols_2356`: the columns zero on rows 2, 3, 5, 6 are exactly
  `[4,6,10,11,15,16,19,20,24,27,28,29]` (12 columns);
- `closed_2356`: the rows zero on all 12 of those columns are exactly `[2,3,5,6]`, so the
  fixed block is closed (it satisfies the row's maximality clause) and has area 4 * 12 = 48.

Break attempt: the 12 count matches AG(2,5): 30 lines minus the lines through the 4 points
(4 * 6 - pairs meeting, here 18 lines) leaves 12; a wrong mask or column would fail `decide`.
Created with AI assistance.
-/

namespace AG25Block2356

def M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,
  83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,
  269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

/-- Point `i` is not on line `j`. -/
def z (i j : ℕ) : Bool := !(M.getD i 0).testBit j

def rows : List ℕ := [2,3,5,6]

def cols : List ℕ := [4,6,10,11,15,16,19,20,24,27,28,29]

theorem cols_2356 :
    (List.range 30).filter (fun j => rows.all (fun i => z i j)) = cols := by decide

theorem closed_2356 :
    (List.range 25).filter (fun i => cols.all (fun j => z i j)) = rows := by decide

theorem area_2356 : rows.length * cols.length = 48 := by decide

end AG25Block2356

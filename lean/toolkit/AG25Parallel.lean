import Mathlib

/-!
# AG25 parallel classes: every line of the AG25 mask list has exactly four parallels

Toolkit brick for the pnp AG25-COVER-AREA54 certified-cut family (rows `2219e1471288`,
`7cf78e9c5b8b`, `a78003b73d09`, `8a983828058f`, and the B-case key rows such as
`8ea3c4770ad5`), extending `2ix` (`AG25Table.lean`). Same mask list `M`: point `i` lies on
line `j` iff `(M.getD i 0).testBit j`. Kernel `decide` (no `native_decide`) checks:

- `parallel_count`: for each of the 30 lines, exactly 4 other lines share no point with it
  (so the 30 lines split into 6 parallel classes of 5, as in AG(2,5));
- `meet_or_parallel`: two distinct lines share at most one point.

Break attempt: a non-affine incidence table with the 2ix counts would fail `parallel_count`.
Created with AI assistance.
-/

namespace AG25Parallel

def M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,
  83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,
  269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

/-- Number of points on both line `j` and line `k`. -/
def meet (j k : ℕ) : ℕ := M.countP (fun n => n.testBit j && n.testBit k)

theorem parallel_count :
    (List.range 30).all (fun j =>
      (List.range 30).countP (fun k => k != j && meet j k == 0) == 4) = true := by decide

theorem meet_or_parallel :
    (List.range 30).all (fun j => (List.range 30).all (fun k =>
      j == k || meet j k ≤ 1)) = true := by decide

end AG25Parallel

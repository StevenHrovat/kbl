import Mathlib

/-!
# VETM.TruncBlocks: the per-block function half for pnp row 7bb77780910c (encodeBlocks truncation)

Built in council session pnp/2026-12-12-2010 (run-2010, Entropy executor, no worker ask).
Created with AI assistance.

Need: pnp row 7bb77780910c (90p, read at pnp/2026-12-12-1925), statement
`∃ g, ComputableInPolyTime encodePair encodePair g ∧ ∀ x ys, g (x, encodeBlocks ys) = (x,
encodeBlocks (ys.map (fun y => y.take x.length)))`. `vETM/TruncPair.lean` (hunt/1951) is the machine
for one raw block; its "Not covered" names the per-block reset of the counter and the parse of the
block code. Gap Q-vetm-006, next step named in council STATE ("per-block encodeBlocks loop").
This file is the FUNCTION half of that loop (the way `PadCode.lean` was the function half of the pad
parser): it fixes WHICH total map `g` the machine has to compute, as a one-pass transducer with a
three-way state and one counter, and proves the row's equation for it. It builds no machine.

English first: `encodeBlocks ys` writes each block `y` as `true`, then `true b` per bit `b`, then
`false`, and ends the list with one more `false` (the hub's body, byte for byte below). The
transducer `truncBlocks n` reads it left to right. At top level a `true` opens a block (copied, and
the counter is set to `n`), a `false` is copied. Inside a block a `true` announces a bit; the bit is
copied as `true b` while the counter is positive (and the counter drops by one) and skipped when it
is zero; a `false` closes the block (copied, back to top level). So every block is cut to its first
`n` bits and everything else is kept (`truncBlocks_encodeBlocks`). The output is never longer than
the input (`length_truncBlocks_le`), and it is a single left-to-right pass whose only memory is one
counter bounded by `n`: the shape a TM2 machine with an `x`-copy stack (reset source, as in
TruncPair phase 0) and a counter stack can follow, one tick per letter plus a counter refill of at
most `n` ticks per block, so at most quadratically many steps (that count is a [R] reading here,
not proved: the machine is the open step).

Break attempt: (1) `ys = []`: `encodeBlocks [] = [false]`, output `[false]` = `encodeBlocks []`.
(2) `n = 0`: every block becomes `true false`, i.e. the empty block, as `take 0` demands.
(3) Drop the counter reset per block (one counter for the whole list) and only the first `n` bits of
ALL blocks survive: the row's equation fails for `ys = [[a], [b]]`, `n = 1` (`no_reset_breaks`).
(4) Inputs that are not a block code (any `List Bool`) still get an output: the map is total, which
`ComputableInPolyTime` needs, since `encodePair` reaches every pair.

`encodeBlocks` is the hub's definition (PEqualNP.Defs.PolynomialHierarchy, body byte for byte, copy
at og-neon lean/ph1186/src), in a local namespace so the file compiles against Mathlib alone.
DMP gloss [S]: O-ETM-1, time-bounded machines; COUNT reading [R]: one counter, reset per block.
Still open (Q-vetm-006): the TM2 machine computing `fun p => (p.1, truncBlocks p.1.length p.2)` on
`encodePair`, i.e. the per-block counter refill (stack combinator O-ETM-4 or a fixed-stack loop).
-/

namespace VETM.TruncBlocks

/-- The hub's block code (PEqualNP `encodeBlocks`, body byte for byte). -/
def encodeBlocks (ys : List (List Bool)) : List Bool :=
  ys.flatMap (fun y : List Bool =>
    true :: (y.flatMap (fun b : Bool => [true, b]) ++ [false])) ++ [false]

/-- Transducer states: top level, inside a block with `c` bits still allowed, and right after a
`true` inside a block (the next letter is a bit) with `c` bits still allowed. -/
inductive St
  | top
  | blk (c : ℕ)
  | bit (c : ℕ)

/-- One left-to-right pass; `n` is the per-block budget (the length of `x` in the row). -/
def run (n : ℕ) : St → List Bool → List Bool
  | _, [] => []
  | .top, true :: r => true :: run n (.blk n) r
  | .top, false :: r => false :: run n .top r
  | .blk c, true :: r => run n (.bit c) r
  | .blk _, false :: r => false :: run n .top r
  | .bit (c+1), b :: r => true :: b :: run n (.blk c) r
  | .bit 0, _ :: r => run n (.blk 0) r

/-- The total map on raw strings: start at top level. -/
def truncBlocks (n : ℕ) (w : List Bool) : List Bool := run n .top w

/-- The pair map the row's machine has to compute. -/
def g (p : List Bool × List Bool) : List Bool × List Bool := (p.1, truncBlocks p.1.length p.2)

/-- Inside one block: the bits are cut to the remaining budget `c`, the closing `false` is copied,
and the pass goes on at top level. -/
theorem run_blk (n c : ℕ) (y rest : List Bool) :
    run n (.blk c) (y.flatMap (fun b : Bool => [true, b]) ++ [false] ++ rest) =
      (y.take c).flatMap (fun b : Bool => [true, b]) ++ [false] ++ run n .top rest := by
  induction y generalizing c with
  | nil => simp [run]
  | cons b y ih =>
    cases c with
    | zero =>
      have := ih 0
      simp only [List.flatMap_cons, List.take_zero, List.flatMap_nil, List.nil_append] at this ⊢
      simp only [List.cons_append, List.nil_append, run]
      simpa using this
    | succ c =>
      have := ih c
      simp only [List.flatMap_cons, List.take_succ_cons, List.cons_append, List.nil_append,
        List.append_assoc] at this ⊢
      simp only [run]
      simpa [List.append_assoc] using this

/-- The row's equation for the function half: every block is cut to its first `n` bits. -/
theorem truncBlocks_encodeBlocks (n : ℕ) (ys : List (List Bool)) :
    truncBlocks n (encodeBlocks ys) = encodeBlocks (ys.map (fun y => y.take n)) := by
  unfold truncBlocks encodeBlocks
  induction ys with
  | nil => simp [run]
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.append_assoc]
    simp only [run]
    have h := run_blk n n y (List.flatMap (fun y : List Bool =>
      true :: (y.flatMap (fun b : Bool => [true, b]) ++ [false])) ys ++ [false])
    simp only [List.append_assoc, List.singleton_append] at h
    simp only [List.nil_append]
    rw [h, ih]

/-- The row's `∀ x ys` clause holds for `g` (the existential witness of the row, minus the machine). -/
theorem g_encodeBlocks (x : List Bool) (ys : List (List Bool)) :
    g (x, encodeBlocks ys) = (x, encodeBlocks (ys.map (fun y => y.take x.length))) := by
  simp [g, truncBlocks_encodeBlocks]

/-- Credit for a pending `true` that was read inside a block and not yet written: it is written
together with the next bit when the budget allows it. -/
def bonus : St → ℕ
  | .bit (_+1) => 1
  | _ => 0

/-- Length bound with the pending-letter credit. -/
theorem length_run_le (n : ℕ) : ∀ (s : St) (w : List Bool), (run n s w).length ≤ w.length + bonus s
  | .top, [] => by simp [run]
  | .blk _, [] => by simp [run]
  | .bit _, [] => by simp [run]
  | .top, true :: r => by
    have := length_run_le n (.blk n) r; simp only [run, List.length_cons, bonus] at *; omega
  | .top, false :: r => by
    have := length_run_le n .top r; simp only [run, List.length_cons, bonus] at *; omega
  | .blk c, true :: r => by
    have := length_run_le n (.bit c) r
    have hb : bonus (.bit c) ≤ 1 := by cases c <;> simp [bonus]
    simp only [run, List.length_cons, bonus] at *; omega
  | .blk _, false :: r => by
    have := length_run_le n .top r; simp only [run, List.length_cons, bonus] at *; omega
  | .bit (c+1), b :: r => by
    have := length_run_le n (.blk c) r; simp only [run, List.length_cons, bonus] at *; omega
  | .bit 0, _ :: r => by
    have := length_run_le n (.blk 0) r; simp only [run, List.length_cons, bonus] at *; omega

/-- The output is never longer than the input (a linear output bound for the poly-time step). -/
theorem length_truncBlocks_le (n : ℕ) (w : List Bool) : (truncBlocks n w).length ≤ w.length := by
  have := length_run_le n .top w; simpa [truncBlocks, bonus] using this

/-- Break (3): one counter for the whole list, never reset (a new block starts with budget 0). -/
def runNoReset : St → List Bool → List Bool
  | _, [] => []
  | .top, true :: r => true :: runNoReset (.blk 0) r
  | .top, false :: r => false :: runNoReset .top r
  | .blk c, true :: r => runNoReset (.bit c) r
  | .blk _, false :: r => false :: runNoReset .top r
  | .bit (c+1), b :: r => true :: b :: runNoReset (.blk c) r
  | .bit 0, _ :: r => runNoReset (.blk 0) r

/-- With no reset (budget 1 given once, at the first block only) the second block of
`[[true], [true]]` is emptied, so the row's equation fails: the per-block reset is load-bearing. -/
theorem no_reset_breaks :
    true :: runNoReset (.blk 1) ((encodeBlocks [[true], [true]]).tail) ≠
      encodeBlocks ([[true], [true]].map (fun y => y.take 1)) := by
  decide

end VETM.TruncBlocks

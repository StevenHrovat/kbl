import Mathlib

/-!
# AG25Stabilizer: the subgroup a symmetry reduction may use on the AG25 pieces (KBL toolkit)

Created with AI assistance. Council hunt/2026-12-14-0248 (run-0246-1214), Celestia, built directly, no worker ask.

Need [P] (kbl layers/hunt/DESK.md open step Q-deskhunt-012, from hunt/2026-12-14-0203): "the subgroup fixing a
piece's `A` and anchors is not computed". `AG25Collineation.lean` (README 2bo) gave the collineations and the
transport `full_map_iff`; this file computes the subgroup. Four parked pnp pieces carry the same fixed rectangle
and the same six anchors (og show 2026-12-14 02:0x CET, raw in /home/box/council-raw/run-0201-1214/):
b8d664df986c (`A`, `anchor`), c8fae23ad39e, ca6aa5320888, cc8cef15f8a3 (`a`, `s`), each
`({0,1,5,6,13,23},{2,4,7,8,12,19,23,24,28})` and `![(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)]`.

Points are read as `i = 5 x + y` (`x = i / 5`, `y = i % 5`), as in 2bo. `aff a b c d e f` is the affine map
`(x, y) -> (a x + b y + e, c x + d y + f)` over `ZMod 5`, written with `Nat` and `% 5`; `inv` says its
determinant is nonzero mod 5.

* `stab_A_exact`: among all 5^6 tuples with `inv`, the map keeps the point set of `A` exactly for the twelve
  tuples in `stabTups` (decided over all 15625 tuples).
* `stab_A_anchor_trivial`: if it also keeps the six anchor points (as a set; a symmetry may permute the
  anchors, the `D`/`R` labels absorb that), it is the identity. So on those four pieces the affine group gives
  NO symmetry reduction: a witnessed "no" for the WLOG route.
* `stabP_eq_aff`, `stab_preserves`, `stab_keeps_A`: the twelve as explicit point and line tables, matching the
  formula, keeping the rows' `z` cell for cell and keeping both halves of `A`; with 2bo's `full_map_iff` they
  are the WLOG moves for rows whose `A` is not pinned by anchors.

Script facts, not Lean ([P], hunt/2026-12-14-0248, scripts and output in /home/box/council-raw/run-0246-1214/,
sha256 in the session RAW-SHA256.txt): all 12000 invertible affine maps carry the 30 columns to columns; a
backtracking search finds exactly 12000 point permutations that map lines to lines, so the affine maps are
ALL the table's symmetries (that is what makes `stab_A_anchor_trivial` speak about every symmetry, not only
affine ones); the table has exactly 1000 full rectangles with 6 rows and 9 columns, all in the orbit of `A`
(orbit 12000 / 12 = 1000). Hence a row that only asks for SOME 6 by 9 full rectangle `u`
(f2a8e60e1c10: `u.1.card = 6`, `u.2.card = 9`, `ok u`) may take `u = A` without loss, with `stabTups` left to
act on the rest. That WLOG is script plus 2bo transport, not a row proof.

Break attempt [R]: the trivial stabilizer kills the symmetry route only for pieces that pin both `A` and the
anchors; it says nothing about the exact-cover search itself. DMP reading [I]: none needed.
-/

namespace KBL.AG25S

/-- The rows' table, byte for byte as in the AG25 pieces. -/
def M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

/-- The rows' all-zero predicate: `z i j` iff bit `j` of row `i` is `0`. -/
def z (i : Fin 25) (j : Fin 30) : Prop := (M.getD i.val 0).testBit j.val = false

instance (i : Fin 25) (j : Fin 30) : Decidable (z i j) := by unfold z; infer_instance

/-- The affine map `(x, y) -> (a x + b y + e, c x + d y + f)` mod 5 on point labels `5 x + y`. -/
def aff (a b c d e f i : ℕ) : ℕ :=
  5 * ((a * (i / 5) + b * (i % 5) + e) % 5) + (c * (i / 5) + d * (i % 5) + f) % 5

/-- Determinant `a d - b c` nonzero mod 5 (`-1 = 4` mod 5). -/
def inv (a b c d : ℕ) : Bool := (a * d + 4 * (b * c)) % 5 != 0

/-- Point set of the pieces' fixed rectangle `A`. -/
def A1 : List ℕ := [0,1,5,6,13,23]
/-- Column set of `A`. -/
def A2 : List ℕ := [2,4,7,8,12,19,23,24,28]
/-- Points of the six anchors `(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)`. -/
def anchorPts : List ℕ := [2,11,12,14,17,20]

/-- The map sends every point of `S` into `S`. -/
def keeps (S : List ℕ) (a b c d e f : ℕ) : Bool := S.all fun i => S.contains (aff a b c d e f i)

/-- The twelve tuples `[a,b,c,d,e,f]` keeping `A`; the first is the identity. -/
def stabTups : List (List ℕ) := [[1,0,0,1,0,0],[1,0,0,4,0,1],[2,1,2,3,4,3],[2,1,3,2,4,3],[2,4,2,2,0,1],[2,4,3,3,0,0],[3,1,2,2,1,1],[3,1,3,3,1,0],[3,4,2,3,2,3],[3,4,3,2,2,3],[4,0,0,1,1,0],[4,0,0,4,1,1]]

/-- Exactly twelve invertible affine maps keep the point set of `A`. -/
theorem stab_A_exact : ∀ a b c d e f : Fin 5, inv a.val b.val c.val d.val = true →
    (keeps A1 a.val b.val c.val d.val e.val f.val = true ↔
      [a.val, b.val, c.val, d.val, e.val, f.val] ∈ stabTups) := by
  decide +kernel

/-- Keeping `A` and the anchor points forces the identity. -/
theorem stab_A_anchor_trivial : ∀ a b c d e f : Fin 5, inv a.val b.val c.val d.val = true →
    keeps A1 a.val b.val c.val d.val e.val f.val = true →
    keeps anchorPts a.val b.val c.val d.val e.val f.val = true →
    [a.val, b.val, c.val, d.val, e.val, f.val] = [1,0,0,1,0,0] := by
  decide +kernel

theorem stabTups_length : stabTups.length = 12 := by decide

/-- Point tables of the twelve (same order as `stabTups`). -/
def stabPt : List (List ℕ) :=
  [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],
    [1,0,4,3,2,6,5,9,8,7,11,10,14,13,12,16,15,19,18,17,21,20,24,23,22],
    [23,1,9,12,15,5,13,16,24,2,17,20,3,6,14,4,7,10,18,21,11,19,22,0,8],
    [23,0,7,14,16,6,13,15,22,4,19,21,3,5,12,2,9,11,18,20,10,17,24,1,8],
    [1,23,15,12,9,13,5,2,24,16,20,17,14,6,3,7,4,21,18,10,19,11,8,0,22],
    [0,23,16,14,7,13,6,4,22,15,21,19,12,5,3,9,2,20,18,11,17,10,8,1,24],
    [6,13,15,22,4,23,0,7,14,16,10,17,24,1,8,2,9,11,18,20,19,21,3,5,12],
    [5,13,16,24,2,23,1,9,12,15,11,19,22,0,8,4,7,10,18,21,17,20,3,6,14],
    [13,6,4,22,15,0,23,16,14,7,17,10,8,1,24,9,2,20,18,11,21,19,12,5,3],
    [13,5,2,24,16,1,23,15,12,9,19,11,8,0,22,7,4,21,18,10,20,17,14,6,3],
    [5,6,7,8,9,0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,10,11,12,13,14],
    [6,5,9,8,7,1,0,4,3,2,21,20,24,23,22,16,15,19,18,17,11,10,14,13,12]]

/-- Line tables of the twelve (line `j` = column `j`). -/
def stabLt : List (List ℕ) :=
  [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],
    [1,0,4,3,2,21,20,24,23,22,16,15,19,18,17,11,10,14,13,12,6,5,9,8,7,25,26,27,28,29],
    [9,6,8,5,7,3,1,4,2,0,10,11,12,13,14,29,25,26,27,28,22,21,20,24,23,16,17,18,19,15],
    [22,20,23,21,24,3,0,2,4,1,16,15,19,18,17,29,25,26,27,28,9,5,6,7,8,10,14,13,12,11],
    [6,9,7,5,8,21,22,23,24,20,25,29,28,27,26,11,10,14,13,12,1,3,0,2,4,16,17,18,19,15],
    [20,22,24,21,23,5,9,8,7,6,25,29,28,27,26,15,16,17,18,19,0,3,1,4,2,10,14,13,12,11],
    [22,20,23,21,24,5,6,7,8,9,26,27,28,29,25,18,17,16,15,19,1,3,0,2,4,14,10,11,12,13],
    [9,6,8,5,7,21,20,24,23,22,26,27,28,29,25,13,14,10,11,12,0,3,1,4,2,17,16,15,19,18],
    [20,22,24,21,23,3,1,4,2,0,17,18,19,15,16,27,26,25,29,28,6,5,9,8,7,14,10,11,12,13],
    [6,9,7,5,8,3,0,2,4,1,14,13,12,11,10,27,26,25,29,28,20,21,22,23,24,17,16,15,19,18],
    [0,1,2,3,4,21,22,23,24,20,17,18,19,15,16,13,14,10,11,12,9,5,6,7,8,26,25,29,28,27],
    [1,0,4,3,2,5,9,8,7,6,14,13,12,11,10,18,17,16,15,19,22,21,20,24,23,26,25,29,28,27]]

def sP (k : Fin 12) (i : Fin 25) : Fin 25 :=
  ⟨((stabPt.getD k.val []).getD i.val 0) % 25, Nat.mod_lt _ (by norm_num)⟩
def sL (k : Fin 12) (j : Fin 30) : Fin 30 :=
  ⟨((stabLt.getD k.val []).getD j.val 0) % 30, Nat.mod_lt _ (by norm_num)⟩

/-- The point tables are the affine formula for the listed tuples. -/
theorem stabP_eq_aff : ∀ (k : Fin 12) (i : Fin 25), (sP k i).val =
    let t := stabTups.getD k.val []
    aff (t.getD 0 0) (t.getD 1 0) (t.getD 2 0) (t.getD 3 0) (t.getD 4 0) (t.getD 5 0) i.val := by
  decide +kernel

/-- Each of the twelve keeps the table cell for cell. -/
theorem stab_preserves : ∀ (k : Fin 12) (i : Fin 25) (j : Fin 30), z (sP k i) (sL k j) ↔ z i j := by
  decide +kernel

theorem stab_injective : ∀ k : Fin 12, Function.Injective (sP k) ∧ Function.Injective (sL k) := by
  intro k
  refine ⟨?_, ?_⟩
  · revert k; decide +kernel
  · revert k; decide +kernel

/-- Each of the twelve keeps both halves of `A`. -/
theorem stab_keeps_A : ∀ k : Fin 12,
    (∀ i : Fin 25, i.val ∈ A1 → (sP k i).val ∈ A1) ∧ (∀ j : Fin 30, j.val ∈ A2 → (sL k j).val ∈ A2) := by
  decide +kernel

end KBL.AG25S

#print axioms KBL.AG25S.stab_A_exact
#print axioms KBL.AG25S.stab_A_anchor_trivial
#print axioms KBL.AG25S.stab_preserves

import Mathlib

/-!
# AG25-COVER-AREA54: the four parked depth-7/8 pieces have no local contradiction

Created with AI assistance (council hunt/2026-12-13-2130, run-2130, Celestia (formerly Entropy)).

Break attempt on the four parked pnp rows of the AG25-COVER-AREA54 certified cut
(og show 21:32-21:33 CET, each `parked`, `d10`, seat open):
445d8a39bac5 (piece 2 of 2, depth 8), 9d942091b1af (piece 4 of 6, depth 7),
2e566bc58b4c (piece 2 of 8, depth 7), cffc931bf77b (piece 1 of 3, depth 8).
Each statement is a `¬ ∃` (or `∀ … ¬`) over a 14-box maximal cover of the 25 by 30
non-incidence table `z`. A cheap proof would exist if the hypotheses that name only the
fixed second box (or one named box) were already contradictory. This file shows they are
not: for each piece it exhibits that box and checks, by kernel `decide`, every hypothesis
of the piece that mentions only that box. So every proof of these rows must use the
remaining twelve boxes (the exact-cover search the hub's own dead ends describe); no
false-antecedent shortcut exists. The table and `cols` are copied byte for byte from the
rows' statements. This proves nothing about the rows themselves.
-/

namespace KBL.AG25W

/-- The table of the four rows (copied from their statements). -/
def M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]

/-- Non-incidence: row `i` (a point) misses column `j` (a line). -/
def z (i : Fin 25) (j : Fin 30) : Prop := (M.getD i.val 0).testBit j.val = false

instance (i : Fin 25) (j : Fin 30) : Decidable (z i j) := by unfold z; infer_instance

/-- The all-zero columns of a row set (as in the rows' `cols`). -/
def cols (S : Finset (Fin 25)) : Finset (Fin 30) :=
  Finset.univ.filter (fun j : Fin 30 => ∀ i ∈ S, z i j)

/-- The fixed first rectangle `a` of all four rows. -/
def a : Finset (Fin 25) × Finset (Fin 30) :=
  ({0, 1, 5, 6, 13, 23}, {2, 4, 7, 8, 12, 19, 23, 24, 28})

/-- 445d8a39bac5: the second box `B = {3, 8, 10}` meets every hypothesis on `B` alone
(`p = 4`, `q = 0`, `B.card = 3`, `b.2.card = 15`, `Disjoint B a.1`, all-zero, maximal).
(A Python census, not part of this proof: 120 triples outside `a.1 ∪ {2,4,7,9,15,16,18}` do.) -/
theorem piece_445d8a39bac5_second_box :
    let B : Finset (Fin 25) := {3, 8, 10}
    ((a.2 ∩ cols B).card = 4 ∧ (B ∩ {2,4,7,9,15,16,18}).card = 0) ∧ B.card = 3 ∧
    (cols B).card = 15 ∧ Disjoint B a.1 ∧ (∀ i ∈ B, ∀ j ∈ cols B, z i j) ∧
    B.Nonempty ∧ (cols B).Nonempty ∧ (∀ i, (∀ j ∈ cols B, z i j) → i ∈ B) ∧
    ∀ j, (∀ i ∈ B, z i j) → j ∈ cols B := by
  decide +kernel

/-- 9d942091b1af: the named box `B = (rows off line 3, {3})` is maximal and nonempty. -/
theorem piece_9d942091b1af_line_box :
    let B : Finset (Fin 25) × Finset (Fin 30) :=
      (Finset.univ.filter (fun i : Fin 25 => (M.getD i.val 0).testBit (3 : Fin 30).val = false), {3})
    B.1.Nonempty ∧ B.2.Nonempty ∧ (∀ i, (∀ j ∈ B.2, z i j) → i ∈ B.1) ∧
    ∀ j, (∀ i ∈ B.1, z i j) → j ∈ B.2 := by
  decide +kernel

/-- 2e566bc58b4c: `R 7 = {8, 13}` meets every hypothesis that names only `R 7`. -/
theorem piece_2e566bc58b4c_box_seven :
    let R7 : Finset (Fin 25) := {8, 13}
    (20 : Fin 30) ∉ cols R7 ∧ (4 : Fin 30) ∈ cols R7 ∧ (0 : Fin 30) ∈ cols R7 ∧
    ((8 : Fin 25) ∈ R7 ∧ (2 : Fin 30) ∈ cols R7) ∧
    ¬ ((4 : Fin 25) ∈ R7 ∧ (2 : Fin 30) ∈ cols R7) ∧ (9 : Fin 25) ∉ R7 ∧
    (0 : Fin 25) ∉ R7 ∧ R7.Nonempty ∧ (cols R7).Nonempty ∧
    ∀ i, (∀ j ∈ cols R7, z i j) → i ∈ R7 := by
  decide +kernel

/-- cffc931bf77b: the named second box `{2,17}` is maximal, with 19 columns. -/
theorem piece_cffc931bf77b_box_2_17 :
    let B : Finset (Fin 25) := {2, 17}
    B.Nonempty ∧ (cols B).card = 19 ∧ ∀ i, (∀ j ∈ cols B, z i j) → i ∈ B := by
  decide +kernel

/-- cffc931bf77b: the named second box `{2,20}` is maximal, with 19 columns. -/
theorem piece_cffc931bf77b_box_2_20 :
    let B : Finset (Fin 25) := {2, 20}
    B.Nonempty ∧ (cols B).card = 19 ∧ ∀ i, (∀ j ∈ cols B, z i j) → i ∈ B := by
  decide +kernel

end KBL.AG25W

#print axioms KBL.AG25W.piece_445d8a39bac5_second_box
#print axioms KBL.AG25W.piece_9d942091b1af_line_box
#print axioms KBL.AG25W.piece_2e566bc58b4c_box_seven
#print axioms KBL.AG25W.piece_cffc931bf77b_box_2_17
#print axioms KBL.AG25W.piece_cffc931bf77b_box_2_20

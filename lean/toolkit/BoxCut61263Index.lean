import Mathlib
/-!
# BoxCut61263Index: derived indices of the certified cut 8afc86b894be (pieces a18e66d20cea / a25c638edb9a)

Fixes, by kernel evaluation (decide), the indices that both pieces of the unforced branch of
og-61263ad7efcd compute from their 25-row table: the 10th row outside B = {1,5,10,21} is i = 12,
the 4th free column of row 12 is j = 4, row 12 has 24 free columns, and both fixed slots
(R 0 = {0,1,5,6,13,23} and R 1 = B) are closed boxes (rows (cols S) = S) not through row i.
A pointer for later proofs of those pieces; it proves neither piece.

Created with AI assistance.
-/

namespace BoxCut61263

def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

def free (x : Fin 25) (y : Fin 30) : Bool := (table.getD x.val 0).testBit y.val = false

def cols (S : Finset (Fin 25)) : Finset (Fin 30) := Finset.univ.filter fun y => ∀ x ∈ S, free x y = true

def rowsOf (C : Finset (Fin 30)) : Finset (Fin 25) := Finset.univ.filter fun x => ∀ y ∈ C, free x y = true

def B : Finset (Fin 25) := {1,5,10,21}

def R0 : Finset (Fin 25) := {0,1,5,6,13,23}

/-- The row index the pieces call i (index 9 of the sorted rows outside B): exactly 9 rows outside B lie below 12, and 12 is outside B. -/
theorem i_char : (Finset.univ.filter (fun x : Fin 25 => x ∉ B ∧ x < 12)).card = 9 ∧ (12 : Fin 25) ∉ B := by
  decide

/-- The column index the pieces call j (index 3 of the sorted free columns of row 12): exactly 3 free columns of row 12 lie below 4, and column 4 is free in row 12. -/
theorem j_char : (Finset.univ.filter (fun y : Fin 30 => free 12 y = true ∧ y < 4)).card = 3 ∧ free 12 4 = true := by
  decide

theorem row_i_free_card : (Finset.univ.filter (fun y : Fin 30 => free 12 y = true)).card = 24 := by
  decide

theorem R0_closed : rowsOf (cols R0) = R0 := by decide

theorem B_closed : rowsOf (cols B) = B := by decide

theorem i_not_mem_fixed : (12 : Fin 25) ∉ R0 ∧ (12 : Fin 25) ∉ B := by decide

end BoxCut61263

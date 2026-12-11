import Mathlib

/-!
# BlockLookup: where is entry `(r, c)` of a flattened table? (`getD` of `flatMap`)

The snag it eases: hub statements write a table as one bit list,
`(List.finRange n).flatMap fun r => (List.finRange m).map (F r)`, or look entries up with
`l.getD k default`. Every proof about such an encoding needs "the entry at position `r*m + c` is
`F r c`" and "the list has length `n*m`". Both are proved here once. Counted evidence is in README.md.
DMP primitive: count / existence. Only the count (the position) crosses; the content is read back
through the counted position.
-/

namespace Dmp

/-- In a list built by concatenating blocks `g x` (one per element `x` of `l`), the position
"length of all earlier blocks, plus `c`" holds entry `c` of the `i`-th block. -/
theorem getD_flatMap_block {ι α : Type*} (g : ι → List α) (l : List ι) (i c : ℕ) (hi : i < l.length)
    (hc : c < (g (l[i])).length) (d : α) :
    (l.flatMap g).getD (((l.take i).flatMap g).length + c) d = (g (l[i])).getD c d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x t ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, zero_add, List.flatMap_cons,
        List.getElem_cons_zero] at *
      rw [List.getD_append _ _ _ _ hc]
    | succ i =>
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getElem_cons_succ] at *
      have hi' : i < t.length := by simpa using hi
      rw [add_assoc, List.getD_append_right _ _ _ _ (by omega)]
      rw [Nat.add_sub_cancel_left]
      exact ih i hi' hc

/-- A table of `n` rows and `m` columns written row by row has exactly `n * m` entries. -/
theorem rowMajor_length {α : Type*} (n m : ℕ) (F : Fin n → Fin m → α) :
    ((List.finRange n).flatMap fun r => (List.finRange m).map (F r)).length = n * m := by
  have h : ∀ l : List (Fin n),
      (l.flatMap fun r => (List.finRange m).map (F r)).length = l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
  simp [h]

/-- In a table written row by row, entry `(r, c)` sits at position `r * m + c`. -/
theorem rowMajor_getD {α : Type*} (n m : ℕ) (F : Fin n → Fin m → α) (r : Fin n) (c : Fin m)
    (d : α) :
    ((List.finRange n).flatMap fun r => (List.finRange m).map (F r)).getD (r.val * m + c.val) d
      = F r c := by
  have hlen : ∀ l : List (Fin n),
      (l.flatMap fun r => (List.finRange m).map (F r)).length = l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
  have hr : r.val < (List.finRange n).length := by simp
  have hc : c.val < ((fun r => (List.finRange m).map (F r)) ((List.finRange n)[r.val])).length := by
    simp
  have key := getD_flatMap_block (fun r => (List.finRange m).map (F r)) (List.finRange n)
    r.val c.val hr hc d
  have hfin : (List.finRange n)[r.val] = r := by simp
  have htake : ((List.finRange n).take r.val).length = r.val := by simp [Nat.le_of_lt r.isLt]
  rw [hlen, htake] at key
  rw [key, hfin]
  simp

/-- The same table written with `List.range` (indices as plain `ℕ`): it has `n * m` entries.
Quoted need: pnp row 266d3897cc5f (`pack n E := (List.range n).flatMap fun i => (List.range n).map ...`),
hunt/2026-12-11-1125. -/
theorem rangeMajor_length {α : Type*} (n m : ℕ) (F : ℕ → ℕ → α) :
    ((List.range n).flatMap fun r => (List.range m).map (F r)).length = n * m := by
  have h : ∀ l : List ℕ, (l.flatMap fun r => (List.range m).map (F r)).length = l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
  rw [h, List.length_range]

/-- In the `List.range` table, entry `(r, c)` with `r < n`, `c < m` sits at position `r * m + c`. -/
theorem rangeMajor_getD {α : Type*} (n m : ℕ) (F : ℕ → ℕ → α) (r c : ℕ) (hr : r < n) (hc : c < m)
    (d : α) :
    ((List.range n).flatMap fun r => (List.range m).map (F r)).getD (r * m + c) d = F r c := by
  have hlen : ∀ l : List ℕ,
      (l.flatMap fun r => (List.range m).map (F r)).length = l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
  have hi : r < (List.range n).length := by simpa using hr
  have hc' : c < ((fun r => (List.range m).map (F r)) ((List.range n)[r])).length := by simpa using hc
  have key := getD_flatMap_block (fun r => (List.range m).map (F r)) (List.range n) r c hi hc' d
  rw [hlen, List.take_range, List.length_range, Nat.min_eq_left (Nat.le_of_lt hr)] at key
  rw [key]
  simp [List.getD_eq_getElem?_getD, hc]

end Dmp

#print axioms Dmp.getD_flatMap_block
#print axioms Dmp.rowMajor_length
#print axioms Dmp.rowMajor_getD
#print axioms Dmp.rangeMajor_length
#print axioms Dmp.rangeMajor_getD

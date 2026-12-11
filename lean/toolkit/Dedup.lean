import Mathlib

/-!
# Dedup: `List.eraseDups` has no duplicates, so it counts at most the range it lives in

The snag it eases: the pinned core has `List.mem_eraseDups` and `List.eraseDups_cons` but no
`nodup_eraseDups`, and hub statements bound `(…).eraseDups.length` (the number of distinct
variables of a CNF). Quoted need: pnp row 93b48652f51b (`(φ.flatten.map Prod.fst).eraseDups.length ≤ v`),
hunt/2026-12-11-1125. DMP primitive: count / existence — a duplicate-free list inside `range v`
counts at most `v`.
-/

namespace Dmp

/-- `eraseDups` of a list of naturals has no duplicates. -/
theorem nodup_eraseDups_nat (l : List ℕ) : l.eraseDups.Nodup := by
  have nd : ∀ (k : ℕ) (l : List ℕ), l.length ≤ k → l.eraseDups.Nodup := by
    intro k
    induction k with
    | zero => intro l hl; rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]; simp
    | succ k ih =>
      intro l hl
      cases l with
      | nil => simp
      | cons a as =>
        rw [List.eraseDups_cons, List.nodup_cons]
        refine ⟨?_, ih _ ?_⟩
        · rw [List.mem_eraseDups, List.mem_filter]; simp
        · have := List.length_filter_le (fun b => !b == a) as
          simp at hl; omega
  exact nd _ l le_rfl

/-- If every entry of `l` is below `v`, then `l.eraseDups` has at most `v` entries. -/
theorem eraseDups_length_le_of_lt (l : List ℕ) (v : ℕ) (h : ∀ x ∈ l, x < v) :
    l.eraseDups.length ≤ v := by
  have hsub : ∀ x ∈ l.eraseDups, x ∈ List.range v := by
    intro x hx
    rw [List.mem_eraseDups] at hx
    exact List.mem_range.mpr (h x hx)
  simpa using ((nodup_eraseDups_nat l).subperm hsub).length_le

end Dmp

#print axioms Dmp.nodup_eraseDups_nat
#print axioms Dmp.eraseDups_length_le_of_lt

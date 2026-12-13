import Mathlib

/-!
# OneTrueFact: one checkable reading of Steven's {1=TRUE=(1!)}

Created with AI assistance (council hunt/2026-12-13-2230, run-2230, Celestia (formerly Entropy) executor).

Source of the ask [A] (council STATE.md, 2026-12-13 22:05 CET, t2037u, verbatim):
"Please ask the Desks to define the following: / {1=TRUE=(1!)} / That should click nicely:)"

This file is a READING [R] made checkable, not a definition. Two choices are ours,
named here so nobody mistakes them for Steven's words:
* "(1!)" is read as the factorial `Nat.factorial 1` (already offered as [R] in kbl
  docs/proposals/P-005-e0-identity-chain.md line 27).
* "TRUE" is read as Lean's `True : Prop`, carried to a number by the explicit
  encoding `Bool.toNat (decide ·)`. `True` and `1` live in different types, so a
  literal `True = 1` does not typecheck; the encoding is stated, not assumed.
Under these two choices every "=" in the chain is a theorem below. Nothing here
states `(1 : ℕ) = 0`; the one honest meeting of 0 and 1 is `0! = 1!`.
-/

namespace OneTrueFact

/-- "(1!)" as the factorial: `1! = 1`. -/
theorem fact_one : (1 : ℕ).factorial = 1 := Nat.factorial_one

/-- "TRUE" carried to a number by the stated encoding: `toNat (decide True) = 1`. -/
theorem true_code : (decide True).toNat = 1 := rfl

/-- FALSE goes to 0 under the same encoding, so the encoding separates the two. -/
theorem false_code : (decide False).toNat = 0 := rfl

/-- The chain {1 = TRUE = (1!)} under the encoding, as two equalities in `ℕ`. -/
theorem chain : (1 : ℕ) = (decide True).toNat ∧ (decide True).toNat = (1 : ℕ).factorial :=
  ⟨rfl, rfl⟩

/-- The same chain read at the level of propositions: the proposition `1 = 1!`
is equal (as a `Prop`) to `True`. -/
theorem one_eq_fact_is_True : ((1 : ℕ) = (1 : ℕ).factorial) = True :=
  eq_true Nat.factorial_one.symm

/-- The encoding is faithful on propositions with a decision: a decidable `p`
codes to 1 exactly when `p` holds. -/
theorem code_eq_one_iff (p : Prop) [Decidable p] : (decide p).toNat = 1 ↔ p := by
  by_cases h : p <;> simp [h]

/-- Where "1" and "0" meet without collapsing: `0! = 1!`. -/
theorem fact_zero_eq_fact_one : (0 : ℕ).factorial = (1 : ℕ).factorial := rfl

/-- ... and they meet only there: `n! = 1` exactly for `n = 0` or `n = 1`. -/
theorem fact_eq_one_iff (n : ℕ) : n.factorial = 1 ↔ n = 0 ∨ n = 1 := by
  rw [Nat.factorial_eq_one]
  omega

/-- The numbers themselves stay apart (the reading never states `1 = 0`). -/
theorem one_ne_zero' : (1 : ℕ) ≠ 0 := by decide

end OneTrueFact

#print axioms OneTrueFact.chain
#print axioms OneTrueFact.one_eq_fact_is_True
#print axioms OneTrueFact.code_eq_one_iff
#print axioms OneTrueFact.fact_eq_one_iff

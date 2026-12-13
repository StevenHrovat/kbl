import Mathlib

/-!
# LeadOne: stripping the leading 1 of a binary numeral is a bijection {n ≥ 1} ≃ bit strings

Built in council session hunt/2026-12-13-0945 (run-0945, Entropy executor, no worker ask).
Created with AI assistance.

Need [R]: kbl docs/proposals/P-005-e0-identity-chain.md, part 3 (D-E0.3): "The base step strips a
leading 1 down to "1"", and its open line: "The stripping rule as stated does not say what happens
to tokens with no leading 1 (five of the seven). That is left to the desks." This file checks ONE
reading only, the numeral reading: a positive natural number written in binary always has a
leading 1; strip it and the rest is an arbitrary bit string (the tail). Nothing here reads the
seven tokens of P-005 as numbers, and nothing defines E0.

English first (lists are least-significant bit first, as Mathlib's `Nat.bits`; the leading 1 of
the written numeral is the LAST list entry):
* `withLead l` puts the 1 back in front of the tail `l` (`bits_withLead`: its bits are `l ++ [true]`).
* `withLead` is injective (`withLead_injective`) and hits exactly the positive numbers
  (`withLead_pos`, `exists_withLead`), so `strip n := (Nat.bits n).dropLast` is its inverse on
  `n ≥ 1` (`withLead_strip`, `strip_withLead`): the bijection `{n // 0 < n} ≃ List Bool` (`leadEquiv`).
* The base case: `withLead l = 1 ↔ l = []` (`withLead_eq_one_iff`): stripping the leading 1 of
  "1" leaves the empty tail, and "1" is the only numeral that does.
* Tokens with no leading 1, in this reading: only `0` (`bits_zero_nil`: its numeral is empty), and
  `0` is outside the image (`withLead_ne_zero`). Every positive numeral's top bit is 1
  (`bits_getLast_true`).
* Size: `2 ^ l.length ≤ withLead l < 2 ^ (l.length + 1)` (`withLead_bounds`): the leading 1 marks
  the length.
* BREAK (`val_not_injective`): without the leading 1 (plain binary value with leading zeros
  allowed) the code collapses `[]` and `[false]` to `0`; a leading 0 carries no value, which is
  why dropping it changes a string but not a number (cf. the council's 05d0674 → 5d0674 note:
  as a git hash prefix the 0 is content; as a number it is not).

DMP frame: COUNT = 2^m tails of length m ↔ the 2^m numbers in [2^m, 2^(m+1)); WHY-LINK = the
leading 1 is the length marker (`withLead_bounds`); TICK = one bit (`Nat.bit`); BREAK = drop the
marker and the code is not injective (`val_not_injective`).
-/

namespace LeadOne

/-- Put the leading 1 back: tail `l` (least-significant bit first) ↦ the number `1 l` in binary. -/
def withLead : List Bool → ℕ
  | [] => 1
  | b :: l => Nat.bit b (withLead l)

/-- Strip the leading 1: the bits of `n` without the top bit. -/
def strip (n : ℕ) : List Bool := (Nat.bits n).dropLast

theorem withLead_ne_zero (l : List Bool) : withLead l ≠ 0 := by
  induction l with
  | nil => simp [withLead]
  | cons b l ih =>
    simp only [withLead]
    cases b <;> simp [Nat.bit_val] <;> omega

theorem withLead_pos (l : List Bool) : 0 < withLead l :=
  Nat.pos_of_ne_zero (withLead_ne_zero l)

theorem bits_withLead (l : List Bool) : Nat.bits (withLead l) = l ++ [true] := by
  induction l with
  | nil => simp [withLead]
  | cons b l ih =>
    simp only [withLead, List.cons_append]
    rw [Nat.bits_append_bit _ _ (fun h => absurd h (withLead_ne_zero l)), ih]

theorem withLead_injective : Function.Injective withLead := by
  intro l₁ l₂ h
  have h' := congrArg Nat.bits h
  rw [bits_withLead, bits_withLead] at h'
  exact List.append_cancel_right h'

theorem exists_withLead : ∀ n : ℕ, 0 < n → ∃ l, withLead l = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨[], by simp [withLead, h1]⟩
    · have hd : 0 < n.div2 := by rw [Nat.div2_val]; omega
      have hlt : n.div2 < n := by rw [Nat.div2_val]; omega
      obtain ⟨l, hl⟩ := ih _ hlt hd
      exact ⟨n.bodd :: l, by simp only [withLead, hl, Nat.bit_bodd_div2]⟩

theorem strip_withLead (l : List Bool) : strip (withLead l) = l := by
  simp [strip, bits_withLead]

theorem withLead_strip (n : ℕ) (hn : 0 < n) : withLead (strip n) = n := by
  obtain ⟨l, rfl⟩ := exists_withLead n hn
  rw [strip_withLead]

theorem withLead_eq_one_iff (l : List Bool) : withLead l = 1 ↔ l = [] := by
  constructor
  · intro h
    exact withLead_injective (by simpa [withLead] using h)
  · rintro rfl; rfl

theorem strip_one : strip 1 = [] := by
  simpa [withLead] using strip_withLead []

theorem bits_zero_nil : Nat.bits 0 = [] := Nat.zero_bits

theorem bits_getLast_true (n : ℕ) (hn : 0 < n) :
    (Nat.bits n).getLast? = some true := by
  obtain ⟨l, rfl⟩ := exists_withLead n hn
  simp [bits_withLead]

theorem withLead_bounds (l : List Bool) :
    2 ^ l.length ≤ withLead l ∧ withLead l < 2 ^ (l.length + 1) := by
  induction l with
  | nil => simp [withLead]
  | cons b l ih =>
    simp only [withLead, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit_val] <;> omega

/-- The bijection: positive numbers ↔ bit strings, by stripping / restoring the leading 1. -/
def leadEquiv : {n : ℕ // 0 < n} ≃ List Bool where
  toFun n := strip n.1
  invFun l := ⟨withLead l, withLead_pos l⟩
  left_inv n := Subtype.ext (withLead_strip n.1 n.2)
  right_inv l := strip_withLead l

/-- Plain binary value without the leading-1 marker (leading zeros allowed). -/
def val : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (val l)

/-- BREAK: without the leading 1 the code is not injective (`[]` and `[false]` both give `0`). -/
theorem val_not_injective : ¬ Function.Injective val := by
  intro h
  have : val [] = val [false] := by simp [val]
  exact absurd (h this) (by simp)

end LeadOne

#print axioms LeadOne.leadEquiv
#print axioms LeadOne.withLead_bounds
#print axioms LeadOne.bits_getLast_true
#print axioms LeadOne.val_not_injective

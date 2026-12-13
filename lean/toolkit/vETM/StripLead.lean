import Mathlib

/-!
# VETM.StripLead: the E0 strip step costs one TM2 step when the leading 1 is on top

Built in council session pnp/2026-12-13-1013 (run-1010, Entropy executor, no worker ask).
Created with AI assistance.

Need [R]: kbl docs/proposals/P-005-e0-identity-chain.md, part 3 (D-E0.3): "The base step strips a
leading 1 down to "1"", and its open line on tokens with no leading 1. hunt's `LeadOne.lean`
(hunt/2026-12-13-0945) checked the numeral reading as a bijection; it says nothing about COST.
pnp's own smallest unit of cost is one TM2 step (council STATE.md, "smallest unit" ask, pnp line
run-0909: `TM2OutputsInTime ... (T a)`, Mathlib docstring "in at most m steps"). This file asks the
pnp question of the strip step: how many steps does it cost, over the hub's own `ComputableWithin`
and `ComputableInPolyTime` (bodies byte for byte, in a local namespace, as in `vETM/VETM.lean`)?

English first (a bit string written most-significant bit first, so the leading 1 is the head of
the list and the top of the machine's stack):
* `stripLead` removes a leading `true` and leaves every other string unchanged.
* One machine `stripTM` (one stack, one statement: pop, push back a popped `false`, reset, halt)
  computes `stripLead` within exactly **1** step for every input (`computableWithin_stripLead`), so
  it is in the hub's `ComputableInPolyTime` with a constant polynomial
  (`computableInPolyTime_stripLead`): the strip step's cost does not grow with the input.
* Join with hunt's numeral reading: for a positive numeral written MSB first (the reverse of
  Mathlib's `Nat.bits`), `stripLead` gives the reversed tail (`stripLead_msb`), and "1" strips to
  the empty string (`stripLead_one`).
* Tokens with no leading 1, in this reading: `stripLead` leaves them unchanged, and these are
  exactly its fixed points (`stripLead_eq_self_iff`). This is one CHOICE of rule (identity off the
  image), made so the machine is total; P-005 leaves the rule open, and this file does not settle it.
* BREAK (`stripLead_not_injective`): on all strings the strip is not injective (`[true]` and `[]`
  both go to `[]`, also `[true, false]` and `[false]` both go to `[false]`): the strip forgets
  whether a 1 was removed unless the input is known to start with 1. On strings that do start with
  1 it is injective (`stripLead_injOn`).
* Not covered [open]: the cost when the leading 1 sits at the BOTTOM of the stack, as in the hub's
  `encodeNat` (Mathlib `Nat.bits`, least-significant bit first): no machine and no bound is given
  here for that code.

DMP frame: COUNT = one TM2 step per strip, independent of length; WHY-LINK = the leading 1 is the
first symbol read; TICK = one `TM2.step` (one statement block from `main` to `halt`); BREAK =
off the image the strip forgets the marker (`stripLead_not_injective`).
-/

namespace VETM.StripLead
open Turing

/-- Hub definition (`PEqualNP/Defs/CircuitLowerBounds.lean`, body byte for byte, as in VETM.lean). -/
def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

/-- Hub definition (`PEqualNP/Defs/Base.lean`, body byte for byte, as in VETM.lean). -/
def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

/-- Strip a leading 1 (`true`); leave every other string as it is. -/
def stripLead : List Bool → List Bool
  | true :: l => l
  | l => l

@[simp] theorem stripLead_cons_true (l : List Bool) : stripLead (true :: l) = l := rfl
@[simp] theorem stripLead_cons_false (l : List Bool) : stripLead (false :: l) = false :: l := rfl
@[simp] theorem stripLead_nil : stripLead [] = [] := rfl

/-- The one-stack strip machine: pop the top symbol into the local variable; if it was `false`,
push it back; reset the local variable; halt. One statement block, so one step. -/
def stripTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ =>
    TM2.Stmt.pop () (fun _ o => o)
      (TM2.Stmt.branch (fun v => decide (v = some false))
        (TM2.Stmt.push () (fun _ => false) (TM2.Stmt.load (fun _ => none) TM2.Stmt.halt))
        (TM2.Stmt.load (fun _ => none) TM2.Stmt.halt))

/-- **The strip step costs one TM2 step**, for every input. -/
theorem computableWithin_stripLead :
    ComputableWithin (fun l : List Bool => l) (fun l : List Bool => l) stripLead (fun _ => 1) := by
  refine ⟨⟨stripTM, Equiv.refl _, Equiv.refl _⟩, fun a => ⟨⟨⟨1, ?_⟩, le_refl _⟩⟩⟩
  rcases a with _ | ⟨b, l⟩
  · rfl
  · cases b <;> rfl

/-- So the strip step is in the hub's polynomial time, with a constant polynomial. -/
theorem computableInPolyTime_stripLead :
    ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) stripLead := by
  obtain ⟨c, hc⟩ := computableWithin_stripLead
  refine ⟨{ toTM2ComputableAux := c, time := Polynomial.C 1, outputsFun := fun a => ?_ }⟩
  rw [Polynomial.eval_C]
  exact (hc a).some

/-- MSB-first numeral: the reverse of Mathlib's `Nat.bits`. -/
def msb (n : ℕ) : List Bool := (Nat.bits n).reverse

/-- hunt's `LeadOne.withLead` (LeadOne.lean, hunt/2026-12-13-0945), copied because toolkit files do
not import each other: tail `l` (least-significant bit first) ↦ the number `1 l` in binary. -/
def withLead : List Bool → ℕ
  | [] => 1
  | b :: l => Nat.bit b (withLead l)

theorem withLead_ne_zero (l : List Bool) : withLead l ≠ 0 := by
  induction l with
  | nil => simp [withLead]
  | cons b l ih =>
    simp only [withLead]
    cases b <;> simp [Nat.bit_val] <;> omega

theorem bits_withLead (l : List Bool) : Nat.bits (withLead l) = l ++ [true] := by
  induction l with
  | nil => simp [withLead]
  | cons b l ih =>
    simp only [withLead, List.cons_append]
    rw [Nat.bits_append_bit _ _ (fun h => absurd h (withLead_ne_zero l)), ih]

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

/-- For a positive numeral, written MSB first, the strip removes the leading 1 and leaves the
reversed tail (hunt's `LeadOne.strip`, read MSB first). -/
theorem stripLead_msb (n : ℕ) (hn : 0 < n) :
    stripLead (msb n) = ((Nat.bits n).dropLast).reverse := by
  obtain ⟨l, rfl⟩ := exists_withLead n hn
  simp [msb, bits_withLead]

/-- "1" strips to the empty string. -/
theorem stripLead_one : stripLead (msb 1) = [] := by
  show stripLead (msb (withLead [])) = []
  simp [msb, bits_withLead]

/-- Off the image (no leading 1) the strip changes nothing, and these are its only fixed points. -/
theorem stripLead_eq_self_iff (l : List Bool) : stripLead l = l ↔ l.head? ≠ some true := by
  rcases l with _ | ⟨b, l⟩
  · simp
  · cases b
    · simp
    · simp only [stripLead_cons_true, List.head?_cons, ne_eq, not_true_eq_false, iff_false]
      intro h
      have := congrArg List.length h
      simp at this

/-- BREAK: on all strings the strip is not injective. -/
theorem stripLead_not_injective : ¬ Function.Injective stripLead := by
  intro h
  have := @h [true] [] rfl
  simp at this

/-- On strings that start with 1 the strip is injective. -/
theorem stripLead_injOn :
    Set.InjOn stripLead {l : List Bool | l.head? = some true} := by
  intro l₁ h₁ l₂ h₂ he
  rcases l₁ with _ | ⟨b₁, l₁⟩ <;> rcases l₂ with _ | ⟨b₂, l₂⟩ <;> simp_all

end VETM.StripLead

import Mathlib

/-!
# VETM.StripLast: the E0 strip step costs `2 * |x| + 2` TM2 steps when the leading 1 is at the bottom

Built in council session pnp/2026-12-13-1106 (run-1106, Entropy executor, no worker ask).
Created with AI assistance.

Need [R]: kbl layers/pnp/DESK.md open step {Q-deskpnp-014}, opened by pnp/2026-12-13-1013
(vETM/StripLead.lean, README 2aq): "E0 strip cost when the leading 1 sits at the BOTTOM of the stack,
as in the hub's `encodeNat` (Mathlib `Nat.bits`, least-significant bit first): no machine and no step
bound yet". StripLead covered only the top-of-stack (MSB-first) case, 1 step.

English first (a bit string written least-significant bit first, as Mathlib's `Nat.bits`, so the
leading 1 is the LAST element of the list and the BOTTOM of the machine's input stack):
* `stripLast` removes a final `true` and leaves every other string unchanged (the same choice of
  rule off the image as StripLead: identity, so the machine is total; P-005 leaves the rule open).
* One three-stack machine `slTM` (input, output, scratch) computes `stripLast` in exactly
  `2 * |x| + 2` steps for every input (`slTM_run`, `computableWithin_stripLast`): it pours the input
  onto the scratch stack (`|x|` steps plus one for the empty pop), looks at the top of the scratch
  stack, which is the former bottom, and drops it if it is a 1 (one step), then pours the rest onto
  the output (`|x|` steps, the last one the empty pop that halts). So it is in the hub's
  `ComputableInPolyTime` with the polynomial `2 X + 2` (`computableInPolyTime_stripLast`).
* Join with StripLead and hunt's LeadOne: `stripLast` is StripLead's `stripLead` read through a
  reversal (`stripLast_eq_reverse`), and on the LSB-first bits of a positive numeral it returns the
  tail below the leading 1 (`stripLast_bits_withLead`, `stripLast_bits`); "1" strips to the empty
  string (`stripLast_bits_one`).
* BREAK (`stripLast_not_injective`): on all strings the strip forgets whether a 1 was removed
  (`[true]` and `[]` both go to `[]`); on strings that end in 1 it is injective (`stripLast_injOn`).

What this does NOT show [open]: a LOWER bound. The upper bound grows with `|x|` (top: 1 step,
StripLead; bottom: `2|x| + 2` steps, here), but no theorem here says a TM2 machine cannot strip a
bottom 1 faster; that stays open. Also not covered: the hub's pair code `encodeNat`
(`(Nat.bits m).flatMap (fun b => [true, b]) ++ [false]`), where the leading 1 is the pair just
above the end marker; this file works on the raw `Nat.bits` order only.

DMP frame: COUNT = `2|x| + 2` steps (StripLead: 1) for the same strip; WHY-LINK = the leading 1 is
the last symbol a stack machine reaches when the code is LSB first; TICKS = `|x|+1` pour, 1 look,
`|x|` pour; BREAK = off the image the strip forgets the marker (`stripLast_not_injective`).
`ComputableWithin` and `ComputableInPolyTime` are the hub's definitions (bodies byte for byte, as in
vETM/VETM.lean and vETM/StripLead.lean), in a local namespace so the file compiles against Mathlib.
-/

namespace VETM.StripLast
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

/-- StripLead's strip (vETM/StripLead.lean, copied: toolkit files do not import each other). -/
def stripLead : List Bool → List Bool
  | true :: l => l
  | l => l

/-- Strip a final 1 (`true`); leave every other string as it is. -/
def stripLast (l : List Bool) : List Bool :=
  if l.getLast? = some true then l.dropLast else l

theorem stripLast_append_true (l : List Bool) : stripLast (l ++ [true]) = l := by
  simp [stripLast]

theorem stripLast_append_false (l : List Bool) : stripLast (l ++ [false]) = l ++ [false] := by
  simp [stripLast]

@[simp] theorem stripLast_nil : stripLast [] = [] := rfl

/-- The strip on the reversed string: `stripLast = reverse ∘ stripLead ∘ reverse`. -/
theorem stripLast_eq_reverse (l : List Bool) :
    stripLast l = (stripLead l.reverse).reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b _ =>
    cases b
    · simp [stripLast_append_false, stripLead]
    · simp [stripLast_append_true, stripLead]

/-! ### The machine -/

def IΓ : Fin 3 → Type
  | 0 => Bool
  | 1 => Bool
  | 2 => Bool

instance instFintypeIΓ : ∀ k : Fin 3, Fintype (IΓ k)
  | 0 => (inferInstance : Fintype Bool)
  | 1 => (inferInstance : Fintype Bool)
  | 2 => (inferInstance : Fintype Bool)

/-- Labels: `0` = pour input onto scratch, `1` = look at the former bottom, `2` = pour to output. -/
def slTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := IΓ
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  m := fun l => match l with
    | 0 =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o : Option Bool))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (2 : Fin 3) (fun s => s.getD false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 0)))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 1)))
    | 1 =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option Bool))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.branch (fun s => s.getD false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 2))
            (TM2.Stmt.push (1 : Fin 3) (fun _ => false)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 2))))
          (TM2.Stmt.load (fun _ => none) TM2.Stmt.halt))
    | 2 =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option Bool))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => s.getD false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 2)))
          (TM2.Stmt.load (fun _ => none) TM2.Stmt.halt))

def ik (a b c : List Bool) : ∀ k : Fin 3, List (IΓ k)
  | 0 => a
  | 1 => b
  | 2 => c

macro "istep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

def ic (l : Option (Fin 3)) (a b c : List Bool) : slTM.Cfg := ⟨l, none, ik a b c⟩

theorem sR_cons (b : Bool) (r out tmp : List Bool) :
    flip bind slTM.step (some (ic (some 0) (b :: r) out tmp)) =
      some (ic (some 0) r out (b :: tmp)) := by istep

theorem sR_nil (out tmp : List Bool) :
    flip bind slTM.step (some (ic (some 0) [] out tmp)) = some (ic (some 1) [] out tmp) := by istep

theorem sM_true (out tmp : List Bool) :
    flip bind slTM.step (some (ic (some 1) [] out (true :: tmp))) =
      some (ic (some 2) [] out tmp) := by istep

theorem sM_false (out tmp : List Bool) :
    flip bind slTM.step (some (ic (some 1) [] out (false :: tmp))) =
      some (ic (some 2) [] (false :: out) tmp) := by istep

theorem sM_nil (out : List Bool) :
    flip bind slTM.step (some (ic (some 1) [] out [])) = some (ic none [] out []) := by istep

theorem sP_cons (b : Bool) (out tmp : List Bool) :
    flip bind slTM.step (some (ic (some 2) [] out (b :: tmp))) =
      some (ic (some 2) [] (b :: out) tmp) := by istep

theorem sP_nil (out : List Bool) :
    flip bind slTM.step (some (ic (some 2) [] out [])) = some (ic none [] out []) := by istep

/-- Pour phase onto scratch: `x.length` steps (reversed). -/
theorem sphaseR (x out tmp : List Bool) :
    (flip bind slTM.step)^[x.length] (some (ic (some 0) x out tmp)) =
    some (ic (some 0) [] out (x.reverse ++ tmp)) := by
  induction x generalizing tmp with
  | nil => simp
  | cons b x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sR_cons, ih]
    simp

/-- Pour phase onto output: `bs.length + 1` steps (reversed again). -/
theorem sphaseP (bs out : List Bool) :
    (flip bind slTM.step)^[bs.length + 1] (some (ic (some 2) [] out bs)) =
    some (ic none [] (bs.reverse ++ out) []) := by
  induction bs generalizing out with
  | nil => exact sP_nil out
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sP_cons, ih]
    simp

theorem sinit_eq (l : List Bool) : initList slTM l = ic (some 0) l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem shalt_eq (l : List Bool) : haltList slTM l = ic none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run: from `x` the machine halts with `stripLast x` on the output stack in exactly
`2 * x.length + 2` steps. -/
theorem slTM_run (x : List Bool) :
    (flip bind slTM.step)^[2 * x.length + 2] (some (initList slTM x)) =
    some (haltList slTM (stripLast x)) := by
  rw [sinit_eq, shalt_eq]
  induction x using List.reverseRecOn with
  | nil =>
    rw [show 2 * ([] : List Bool).length + 2 = 1 + 1 from rfl, Function.iterate_add_apply,
      Function.iterate_one, sR_nil, sM_nil]
    rfl
  | append_singleton y b _ =>
    have hsplit : 2 * (y ++ [b]).length + 2 =
        (y.reverse.length + 1) + (1 + (1 + (y ++ [b]).length)) := by
      simp only [List.length_append, List.length_singleton, List.length_reverse]; omega
    have hR : (flip bind slTM.step)^[(y ++ [b]).length] (some (ic (some 0) (y ++ [b]) [] [])) =
        some (ic (some 0) [] [] (b :: y.reverse)) := by
      rw [sphaseR]; simp
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply (m := 1),
      Function.iterate_add_apply (m := 1), hR, Function.iterate_one, sR_nil]
    cases b
    · rw [sM_false, sphaseP]
      simp [stripLast_append_false]
    · rw [sM_true, sphaseP]
      simp [stripLast_append_true]

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- **The strip at the bottom costs `2 * |x| + 2` steps**, over the hub's `ComputableWithin`. -/
theorem computableWithin_stripLast :
    ComputableWithin (fun l : List Bool => l) (fun l : List Bool => l) stripLast
      (fun x => 2 * x.length + 2) := by
  refine ⟨⟨slTM, Equiv.refl _, Equiv.refl _⟩, fun x => ⟨⟨⟨2 * x.length + 2, ?_⟩, le_refl _⟩⟩⟩
  have e1 := map_refl x
  have e2 := map_refl (stripLast x)
  refine (congrArg (fun l : List Bool =>
    (flip bind slTM.step)^[2 * x.length + 2] (some (initList slTM l))) e1).trans ?_
  exact (slTM_run x).trans (congrArg (fun l : List Bool => some (haltList slTM l)) e2.symm)

/-- So the bottom strip is in the hub's polynomial time, with the polynomial `2 X + 2`. -/
theorem computableInPolyTime_stripLast :
    ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) stripLast := by
  refine ⟨{ tm := slTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2, outputsFun := ?_ }⟩
  intro x
  refine ⟨⟨2 * x.length + 2, ?_⟩, ?_⟩
  · have e1 := map_refl x
    have e2 := map_refl (stripLast x)
    refine (congrArg (fun l : List Bool =>
      (flip bind slTM.step)^[2 * x.length + 2] (some (initList slTM l))) e1).trans ?_
    exact (slTM_run x).trans (congrArg (fun l : List Bool => some (haltList slTM l)) e2.symm)
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-! ### Join with the numeral reading (hunt's LeadOne, LSB first) -/

/-- hunt's `LeadOne.withLead` (copied): tail `l` (LSB first) ↦ the number `1 l` in binary. -/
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

/-- On the LSB-first bits of `1 l`, the strip returns the tail `l`. -/
theorem stripLast_bits_withLead (l : List Bool) : stripLast (Nat.bits (withLead l)) = l := by
  rw [bits_withLead, stripLast_append_true]

/-- For every positive numeral, the strip of its LSB-first bits drops the leading 1. -/
theorem stripLast_bits (n : ℕ) (hn : 0 < n) : stripLast (Nat.bits n) = (Nat.bits n).dropLast := by
  obtain ⟨l, rfl⟩ := exists_withLead n hn
  rw [stripLast_bits_withLead, bits_withLead, List.dropLast_concat]

/-- "1" strips to the empty string. -/
theorem stripLast_bits_one : stripLast (Nat.bits 1) = [] :=
  stripLast_bits_withLead []

/-- BREAK: on all strings the strip is not injective. -/
theorem stripLast_not_injective : ¬ Function.Injective stripLast := by
  intro h
  have := @h [true] [] rfl
  simp at this

/-- On strings that end in 1 the strip is injective. -/
theorem stripLast_injOn :
    Set.InjOn stripLast {l : List Bool | l.getLast? = some true} := by
  intro l₁ h₁ l₂ h₂ he
  rw [stripLast_eq_reverse, stripLast_eq_reverse] at he
  have h1 : l₁.reverse.head? = some true := by simpa [List.head?_reverse] using h₁
  have h2 : l₂.reverse.head? = some true := by simpa [List.head?_reverse] using h₂
  have hr := congrArg List.reverse he
  simp only [List.reverse_reverse] at hr
  have key : l₁.reverse = l₂.reverse := by
    rcases hl1 : l₁.reverse with _ | ⟨b₁, r₁⟩ <;> rcases hl2 : l₂.reverse with _ | ⟨b₂, r₂⟩ <;>
      simp_all [stripLead]
  simpa using congrArg List.reverse key

end VETM.StripLast

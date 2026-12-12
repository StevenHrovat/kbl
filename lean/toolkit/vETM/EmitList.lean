import Mathlib

/-!
# VETM.EmitList: the `encodeList` writer for bit lists, and `encodeNat` as an `encodeList`

Built in council session hunt/2026-12-13-0021 (run-0019, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
kbl docs/GAPS.md Q-vetm-006 and lean/toolkit/README.md 2aa, "Still open: ... the `encodeList`
writer". This file does not build the general writer (an arbitrary element code `e` needs a
per-element sub-machine, the stack combinator O-ETM-4). It shows the case that is already there:

English first: with the one-bit element code `fun b => [b]`, the hub's `encodeList` of a bit list
is exactly the pair code `bs.flatMap (fun b => [true, b]) ++ [false]` that `emitTM`
(vETM/EmitNat.lean) writes. Hence (1) `encodeList (fun b => [b])` is computed from the bit list
within `2 * bs.length + 2` steps (`computableWithin_emitListBool`), and (2) the hub's `encodeNat m`
IS `encodeList (fun b => [b]) (Nat.bits m)` (`encodeNat_eq_encodeList_bits`), so the encodeNat
writer and this writer are one machine seen twice (a rotation in the DMP gloss [S]: same count,
same steps, two names), and every `decodeList` fact in vETM/Codes.lean applies to `encodeNat`.

Break attempt: for a longer element code the identity fails; with `e b = [b, b]` the list `[true]`
encodes to `[true, true, true, false]`, not the pair code `[true, true, false]`
(`encodeList_two_bit_breaks`, by `decide`), so the general writer stays open.

`ComputableWithin`, `encodeNat` and `encodeList` below are the hub's definitions (bodies byte for
byte, as in vETM/VETM.lean and vETM/Codes.lean, pnp closure 695e454d3e42), in a local namespace
so the file compiles against Mathlib alone; `emitTM` and its run are copied from vETM/EmitNat.lean
unchanged.
-/

namespace VETM
open Turing

def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

/-- A natural number in binary, self-delimiting: each bit is preceded by `true`, and `false`
ends the number. -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- The emit machine: stack `0` input, `1` output, `2` scratch; label `false` = phase A,
`true` = phase B; the variable holds the last popped symbol. -/
def emitTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := fun l => if l then
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => s.getD false)
            (TM2.Stmt.push (1 : Fin 3) (fun _ => true) (TM2.Stmt.goto fun _ => true)))
          TM2.Stmt.halt)
    else
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (2 : Fin 3) (fun s => s.getD false) (TM2.Stmt.goto fun _ => false))
          (TM2.Stmt.push (1 : Fin 3) (fun _ => false) (TM2.Stmt.goto fun _ => true)))

/-- Three stacks as one configuration (input, output, scratch). -/
def stk3 (a b c : List Bool) : ∀ k : emitTM.K, List (emitTM.Γ k) := ![a, b, c]

/-- Phase A: `xs.length + 1` steps move the input to the scratch stack and write the end marker. -/
theorem emit_phaseA (xs tmp : List Bool) (v : Option Bool) :
    (flip bind emitTM.step)^[xs.length + 1]
      (some ⟨some false, v, stk3 xs [] tmp⟩) =
    some ⟨some true, none, stk3 [] [false] (xs.reverse ++ tmp)⟩ := by
  induction xs generalizing tmp v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (emitTM.m false) v (stk3 [] [] tmp)) = _
    simp only [emitTM, Bool.false_eq_true, ↓reduceIte, TM2.stepAux]
    simp [stk3]
    congr 2; funext k; fin_cases k <;> rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind emitTM.step (some ⟨some false, v, stk3 (b :: bs) [] tmp⟩) =
        some ⟨some false, some b, stk3 bs [] (b :: tmp)⟩ := by
      change some (TM2.stepAux (emitTM.m false) v (stk3 (b :: bs) [] tmp)) = _
      simp only [emitTM, Bool.false_eq_true, ↓reduceIte, TM2.stepAux]
      simp [stk3]
      congr 2; funext k; fin_cases k <;> rfl
    rw [hstep, ih]
    simp

/-- Phase B: `tmp.length + 1` steps pop the scratch stack, writing tag and bit, then halt. -/
theorem emit_phaseB (tmp out : List Bool) (v : Option Bool) :
    (flip bind emitTM.step)^[tmp.length + 1]
      (some ⟨some true, v, stk3 [] out tmp⟩) =
    some ⟨none, none, stk3 [] (tmp.reverse.flatMap (fun b => [true, b]) ++ out) []⟩ := by
  induction tmp generalizing out v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (emitTM.m true) v (stk3 [] out [])) = _
    simp only [emitTM, ↓reduceIte, TM2.stepAux]
    simp [stk3]
    congr 2; funext k; fin_cases k <;> rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind emitTM.step (some ⟨some true, v, stk3 [] out (b :: bs)⟩) =
        some ⟨some true, some b, stk3 [] (true :: b :: out) bs⟩ := by
      change some (TM2.stepAux (emitTM.m true) v (stk3 [] out (b :: bs))) = _
      simp only [emitTM, ↓reduceIte, TM2.stepAux]
      simp [stk3]
      congr 2; funext k; fin_cases k <;> rfl
    rw [hstep, ih]
    simp

/-- The whole run: from `initList bs` the machine halts with the pair code in `2 * bs.length + 2`
steps. -/
theorem emitTM_run (bs : List Bool) :
    (flip bind emitTM.step)^[2 * bs.length + 2] (some (initList emitTM bs)) =
    some (haltList emitTM (bs.flatMap (fun b => [true, b]) ++ [false])) := by
  have hinit : initList emitTM bs = ⟨some false, none, stk3 bs [] []⟩ := by
    simp only [initList]
    congr 1
    funext (k : Fin 3); fin_cases k <;> rfl
  have hhalt : haltList emitTM (bs.flatMap (fun b => [true, b]) ++ [false]) =
      ⟨none, none, stk3 [] (bs.reverse.reverse.flatMap (fun b => [true, b]) ++ [false]) []⟩ := by
    simp only [haltList, List.reverse_reverse]
    congr 1
    funext (k : Fin 3); fin_cases k <;> rfl
  have hsplit : 2 * bs.length + 2 = (bs.reverse.length + 1) + (bs.length + 1) := by
    rw [List.length_reverse]; omega
  rw [hinit, hhalt, hsplit, Function.iterate_add_apply, emit_phaseA, List.append_nil]
  exact emit_phaseB bs.reverse [false] none

theorem list_map_id' (l : List Bool) : l.map (Equiv.refl Bool).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- The emit brick: the pair code `encodeNat m` is computed from `Nat.bits m` within
`2 * (Nat.bits m).length + 2` steps. -/
theorem computableWithin_emitNat :
    ComputableWithin (fun m : ℕ => Nat.bits m) encodeNat id
      (fun m => 2 * (Nat.bits m).length + 2) := by
  refine ⟨⟨emitTM, Equiv.refl Bool, Equiv.refl Bool⟩, fun m => ?_⟩
  refine ⟨⟨⟨2 * (Nat.bits m).length + 2, ?_⟩, le_refl _⟩⟩
  have h1 : (Nat.bits m).map (Equiv.refl Bool).invFun = Nat.bits m := list_map_id' _
  have h2 : (encodeNat m).map (Equiv.refl Bool).invFun =
      (Nat.bits m).flatMap (fun b => [true, b]) ++ [false] := list_map_id' _
  refine (congrArg (fun x : List Bool =>
    (flip bind emitTM.step)^[2 * (Nat.bits m).length + 2] (some (initList emitTM x))) h1).trans ?_
  exact (emitTM_run (Nat.bits m)).trans
    (congrArg (fun y : List Bool => some (haltList emitTM y)) h2.symm)

/-- The same machine on any bit list: the raw pair code is computed in `2 * bs.length + 2`
steps. -/
theorem computableWithin_emitBits :
    ComputableWithin (fun bs : List Bool => bs) (fun bs : List Bool => bs)
      (fun bs => bs.flatMap (fun b => [true, b]) ++ [false]) (fun bs => 2 * bs.length + 2) := by
  refine ⟨⟨emitTM, Equiv.refl Bool, Equiv.refl Bool⟩, fun bs => ?_⟩
  refine ⟨⟨⟨2 * bs.length + 2, ?_⟩, le_refl _⟩⟩
  have h1 : bs.map (Equiv.refl Bool).invFun = bs := list_map_id' _
  have h2 : (bs.flatMap (fun b => [true, b]) ++ [false]).map (Equiv.refl Bool).invFun =
      bs.flatMap (fun b => [true, b]) ++ [false] := list_map_id' _
  refine (congrArg (fun x : List Bool =>
    (flip bind emitTM.step)^[2 * bs.length + 2] (some (initList emitTM x))) h1).trans ?_
  exact (emitTM_run bs).trans
    (congrArg (fun y : List Bool => some (haltList emitTM y)) h2.symm)

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-- With the one-bit element code, `encodeList` is the pair code written by `emitTM`. -/
theorem encodeList_singleton (bs : List Bool) :
    encodeList (fun b : Bool => [b]) bs = bs.flatMap (fun b => [true, b]) ++ [false] := rfl

/-- The hub's `encodeNat m` is the `encodeList` of the bits of `m` with the one-bit code. -/
theorem encodeNat_eq_encodeList_bits (m : ℕ) :
    encodeNat m = encodeList (fun b : Bool => [b]) (Nat.bits m) := rfl

/-- The `encodeList` writer for bit lists: `encodeList (fun b => [b]) bs` is computed from `bs`
within `2 * bs.length + 2` steps (the machine `emitTM`). -/
theorem computableWithin_emitListBool :
    ComputableWithin (fun bs : List Bool => bs) (encodeList (fun b : Bool => [b]))
      (fun bs => bs) (fun bs => 2 * bs.length + 2) :=
  computableWithin_emitBits

/-- Break: a two-bit element code is not the pair code, so the general writer is not this one. -/
theorem encodeList_two_bit_breaks :
    encodeList (fun b : Bool => [b, b]) [true] ≠ [true].flatMap (fun b => [true, b]) ++ [false] := by
  decide

end VETM

#print axioms VETM.computableWithin_emitNat
#print axioms VETM.computableWithin_emitBits
#print axioms VETM.encodeList_singleton
#print axioms VETM.encodeNat_eq_encodeList_bits
#print axioms VETM.computableWithin_emitListBool
#print axioms VETM.encodeList_two_bit_breaks

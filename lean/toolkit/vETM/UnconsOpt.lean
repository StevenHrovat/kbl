import Mathlib

/-!
# VETM.UnconsOpt: the total `encodeList encodeNat` uncons stage, with a tagged output

Built in council session pnp/2026-12-13-1806 (run-1805, Celestia (Entropy) executor, no worker
ask). Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
gap Q-vetm-006 (docs/HOWTO-VETM.md item 6). Its latest progress note (hunt/2026-12-13-1750,
UnconsNat.lean) names what is still open, quoted: "Still open: the parser for an arbitrary
(self-delimiting) element code, the empty-list case with a tagged output, and the general
per-element combinator (O-ETM-4 part (c)'s rest) that would run the stage round after round."
This file answers the middle item, "the empty-list case with a tagged output", for the element
code `encodeNat`.

English first: one three-stack machine (input stack over `Bool`, output and scratch stacks over
the hub's pair alphabet `Bool ⊕ Bool`) reads the code of ANY list `l : List ℕ` and halts with
* the empty output if `l = []` (code `[false]`), in exactly 1 step, and
* `Sum.inl true :: encodePair (Nat.bits m, encodeList encodeNat t)` if `l = m :: t`, in exactly
  `2 * |bits m| + 2 * |code t| + 5` steps.
That is `ComputableInPolyTime (encodeList encodeNat) optPair unconsOpt`
(`computableInPolyTime_unconsOpt`, time `2 X + 1`), where `unconsOpt [] = none`,
`unconsOpt (m :: t) = some (Nat.bits m, encodeList encodeNat t)`, and `optPair` is the hub's
`Option`-tag shape (kbl vETM/Codes.lean `optCode`: `none` is the empty string, `some r` is a
`true` tag then the code of `r`) read over the pair alphabet: `none ↦ []`,
`some p ↦ Sum.inl true :: encodePair p`. Phase Z pops the element tag; on `true` it pushes the
output tag to the bottom of the scratch stack, so the final pour puts it at the head of the
output; then UnconsNat's phases R, D, E run unchanged (copied, not imported).

Break attempts: (1) without the output tag, `none` and `some ([], [])` would both be written as
the empty string (`untagged_collides`), so the tag is needed for the code to be read back; with
it, `none` is the only empty output (`optPair_eq_nil_iff`). (2) On `m :: t` the output is
UnconsNat's output with one more letter in front (`unconsOpt_cons_code`, an echo of UnconsNat,
no extra weight). (3) Phase Z on `false` does not check that the input is `[false]`; on list
codes it always is (`encodeList_nil`). Every step count is exact.

`encodePair`, `encodeNat`, `encodeList` and `ComputableInPolyTime` are the hub's definitions
(PEqualNP.Library, bodies byte for byte, as in vETM/UnconsNat.lean and vETM/VETM.lean), in a
local namespace so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1,
time-bounded machines that chain with step counts adding.
-/

namespace VETM.UnconsOpt
open Turing

abbrev Sym := Bool ⊕ Bool

def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

def UΓ : Fin 3 → Type
  | 0 => Bool
  | 1 => Sym
  | 2 => Sym

instance instFintypeUΓ : ∀ k : Fin 3, Fintype (UΓ k)
  | 0 => (inferInstance : Fintype Bool)
  | 1 => (inferInstance : Fintype Sym)
  | 2 => (inferInstance : Fintype Sym)

def tagT : Option Sym → Bool
  | some (Sum.inl true) => true
  | _ => false

/-- Labels: `none` = phase Z (pop the element tag; on `true` push the output tag `inl true` to the
scratch stack and go on, on `false` (the empty list) halt), `some none` = R, `some (some false)` = D,
`some (some true)` = E (the phases of ParseNatKeep's `keepTM`). -/
def uoTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := UΓ
  Λ := Option (Option Bool)
  main := none
  σ := Option Sym
  initialState := none
  m := fun l => match l with
    | none =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map Sum.inl : Option Sym))
        (TM2.Stmt.branch (fun s => tagT s)
          (TM2.Stmt.push (2 : Fin 3) (fun _ => (Sum.inl true : Sym))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some none)))
          (TM2.Stmt.load (fun _ => none) TM2.Stmt.halt))
    | some none =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map Sum.inl : Option Sym))
        (TM2.Stmt.branch (fun s => tagT s)
          (TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map Sum.inl : Option Sym))
            (TM2.Stmt.push (2 : Fin 3) (fun s => (s.getD (Sum.inl false) : Sym))
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some none))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some (some false))))
    | some (some false) =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map Sum.inr : Option Sym))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (2 : Fin 3) (fun s => (s.getD (Sum.inl false) : Sym))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some (some false))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some (some true))))
    | some (some true) =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option Sym))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => (s.getD (Sum.inl false) : Sym))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some (some true))))
          TM2.Stmt.halt)

def ustk (a : List Bool) (b c : List Sym) : ∀ k : Fin 3, List (UΓ k)
  | 0 => a
  | 1 => b
  | 2 => c

macro "ustep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

abbrev UCfg := uoTM.Cfg

def uc (l : Option (Option (Option Bool))) (v : Option Sym) (a : List Bool) (b c : List Sym) :
    UCfg :=
  ⟨l, v, ustk a b c⟩

theorem sZ_cons (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind uoTM.step (some (uc (some none) v (true :: r) out tmp)) =
      some (uc (some (some none)) none r out (Sum.inl true :: tmp)) := by ustep

theorem sZ_nil (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind uoTM.step (some (uc (some none) v (false :: r) out tmp)) =
      some (uc none none r out tmp) := by ustep

theorem sR_pair (b : Bool) (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind uoTM.step (some (uc (some (some none)) v (true :: b :: r) out tmp)) =
      some (uc (some (some none)) none r out (Sum.inl b :: tmp)) := by ustep

theorem sR_end (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind uoTM.step (some (uc (some (some none)) v (false :: r) out tmp)) =
      some (uc (some (some (some false))) none r out tmp) := by ustep

theorem sD_cons (x : Bool) (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind uoTM.step (some (uc (some (some (some false))) v (x :: r) out tmp)) =
      some (uc (some (some (some false))) none r out (Sum.inr x :: tmp)) := by ustep

theorem sD_nil (out tmp : List Sym) (v : Option Sym) :
    flip bind uoTM.step (some (uc (some (some (some false))) v [] out tmp)) =
      some (uc (some (some (some true))) none [] out tmp) := by ustep

theorem sE_cons (out : List Sym) (x : Sym) (tmp : List Sym) (v : Option Sym) :
    flip bind uoTM.step (some (uc (some (some (some true))) v [] out (x :: tmp))) =
      some (uc (some (some (some true))) none [] (x :: out) tmp) := by ustep

theorem sE_nil (out : List Sym) (v : Option Sym) :
    flip bind uoTM.step (some (uc (some (some (some true))) v [] out [])) =
      some (uc none none [] out []) := by ustep

/-- Phase R: `bs.length + 1` steps move the pairs onto the scratch stack as `inl` letters and
consume the end marker. -/
theorem phaseR (bs r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    (flip bind uoTM.step)^[bs.length + 1]
      (some (uc (some (some none)) v (bs.flatMap (fun b => [true, b]) ++ false :: r) out tmp)) =
    some (uc (some (some (some false))) none r out (bs.reverse.map Sum.inl ++ tmp)) := by
  induction bs generalizing tmp v with
  | nil => exact sR_end r out tmp v
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : (b :: bs).flatMap (fun b => [true, b]) ++ false :: r =
        true :: b :: (bs.flatMap (fun b => [true, b]) ++ false :: r) := by simp
    rw [h, sR_pair, ih]
    simp

/-- Phase D: `r.length + 1` steps move the rest onto the scratch stack as `inr` letters. -/
theorem phaseD (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    (flip bind uoTM.step)^[r.length + 1] (some (uc (some (some (some false))) v r out tmp)) =
    some (uc (some (some (some true))) none [] out (r.reverse.map Sum.inr ++ tmp)) := by
  induction r generalizing tmp v with
  | nil => exact sD_nil out tmp v
  | cons x r ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sD_cons, ih]
    simp

/-- Phase E: `tmp.length + 1` steps pour the scratch stack onto the output stack, then halt. -/
theorem phaseE (tmp out : List Sym) (v : Option Sym) :
    (flip bind uoTM.step)^[tmp.length + 1] (some (uc (some (some (some true))) v [] out tmp)) =
    some (uc none none [] (tmp.reverse ++ out) []) := by
  induction tmp generalizing out v with
  | nil => exact sE_nil out v
  | cons x tmp ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sE_cons, ih]
    simp

theorem init_eq (l : List Bool) : initList uoTM l = uc (some none) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem halt_eq (l : List Sym) : haltList uoTM l = uc none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The run on a non-empty list code: from the element tag `true`, the pair code of `bs` and any
rest, the machine halts with `Sum.inl true :: encodePair (bs, rest)` in exactly
`2 * bs.length + 2 * r.length + 5` steps. -/
theorem uoTM_run_cons (bs r : List Bool) :
    (flip bind uoTM.step)^[2 * bs.length + 2 * r.length + 5]
      (some (initList uoTM ((true :: (bs.flatMap (fun b => [true, b]) ++ [false] ++ r)) : List Bool))) =
    some (haltList uoTM ((Sum.inl true :: encodePair (bs, r) : List Sym))) := by
  have hsplit : 2 * bs.length + 2 * r.length + 5 =
      ((r.reverse.map (Sum.inr : Bool → Sym) ++ (bs.reverse.map Sum.inl ++ [Sum.inl true])).length + 1) +
        ((r.length + 1) + ((bs.length + 1) + 1)) := by
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_singleton]; omega
  have hl : bs.flatMap (fun b => [true, b]) ++ [false] ++ r =
      bs.flatMap (fun b => [true, b]) ++ false :: r := by simp
  rw [hsplit, init_eq, halt_eq, hl, Function.iterate_add_apply,
    Function.iterate_add_apply (m := r.length + 1), Function.iterate_add_apply (m := bs.length + 1),
    Function.iterate_one, sZ_cons, phaseR, phaseD, phaseE]
  simp [encodePair]

/-- The run on the empty list's code `[false]`: one step, empty output. -/
theorem uoTM_run_nil :
    (flip bind uoTM.step)^[1] (some (initList uoTM ([false] : List Bool))) =
      some (haltList uoTM ([] : List Sym)) := by
  rw [init_eq, halt_eq, Function.iterate_one, sZ_nil]

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- The hub's `Option`-tag shape over the pair alphabet: `none` is the empty string, `some p` is
the tag `Sum.inl true` then `encodePair p` (as `optCode` in vETM/Codes.lean). -/
def optPair (o : Option (List Bool × List Bool)) : List Sym :=
  o.elim ([] : List Sym) (fun p => Sum.inl true :: encodePair p)

/-- The total uncons of a list of naturals: `none` on `[]`, else the head's bits and the tail's
own list code. -/
def unconsOpt : List ℕ → Option (List Bool × List Bool)
  | [] => none
  | m :: t => some (Nat.bits m, encodeList encodeNat t)

theorem encodeList_nil : encodeList encodeNat ([] : List ℕ) = [false] := rfl

theorem cons_code_tagged (m : ℕ) (t : List ℕ) :
    encodeList encodeNat (m :: t) =
      true :: ((Nat.bits m).flatMap (fun b => [true, b]) ++ [false] ++ encodeList encodeNat t) := by
  simp [encodeList, encodeNat]

/-- The total uncons stage of the `encodeList encodeNat` parser, with a tagged output: from the
code of ANY list `l : List ℕ`, one machine writes `optPair (unconsOpt l)` (the empty string on
`[]`; the tag, then the head's bits and the tail's own list code, on `m :: t`), in at most
`2 n + 1` steps for input length `n`. -/
theorem computableInPolyTime_unconsOpt :
    ComputableInPolyTime (encodeList encodeNat) optPair unconsOpt := by
  refine ⟨{ tm := uoTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Sym,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 1, outputsFun := ?_ }⟩
  intro l
  cases l with
  | nil =>
    refine ⟨⟨1, ?_⟩, ?_⟩
    · exact uoTM_run_nil
    · simp [encodeList_nil]
  | cons m t =>
    set bs := Nat.bits m
    set r := encodeList encodeNat t
    have hc : encodeList encodeNat (m :: t) =
        true :: (bs.flatMap (fun b => [true, b]) ++ [false] ++ r) := cons_code_tagged m t
    have hlen : (true :: (bs.flatMap (fun b => [true, b]) ++ [false] ++ r)).length =
        2 * bs.length + 2 + r.length := by
      simp [List.length_flatMap]; ring
    refine ⟨⟨2 * bs.length + 2 * r.length + 5, ?_⟩, ?_⟩
    · have e1 : (encodeList encodeNat (m :: t)).map (Equiv.refl Bool).invFun =
          true :: (bs.flatMap (fun b => [true, b]) ++ [false] ++ r) := by
        rw [map_refl]; exact hc
      have e2 : (optPair (unconsOpt (m :: t))).map (Equiv.refl Sym).invFun =
          (Sum.inl true :: encodePair (bs, r) : List Sym) := (map_refl _).trans rfl
      refine (congrArg (fun l : List Bool =>
        (flip bind uoTM.step)^[2 * bs.length + 2 * r.length + 5]
          (some (initList uoTM l))) e1).trans ?_
      exact (uoTM_run_cons bs r).trans
        (congrArg (fun l : List Sym => some (haltList uoTM l)) e2.symm)
    · show 2 * bs.length + 2 * r.length + 5 ≤
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 1).eval
          ((encodeList encodeNat (m :: t)).length : ℕ)
      rw [hc, hlen]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega

/-- Break check (1): without the output tag, `none` and `some ([], [])` would both be written as
the empty string. -/
theorem untagged_collides :
    (none : Option (List Bool × List Bool)).elim ([] : List Sym) encodePair =
      (some ([], []) : Option (List Bool × List Bool)).elim ([] : List Sym) encodePair ∧
    (none : Option (List Bool × List Bool)) ≠ some ([], []) := by
  refine ⟨rfl, by simp⟩

/-- With the tag, `none` is the only empty output. -/
theorem optPair_eq_nil_iff (o : Option (List Bool × List Bool)) : optPair o = [] ↔ o = none := by
  cases o <;> simp [optPair]

/-- Break check (2), an echo of UnconsNat: on `m :: t` the output is UnconsNat's output
`encodePair (Nat.bits m, encodeList encodeNat t)` with the tag in front. -/
theorem unconsOpt_cons_code (m : ℕ) (t : List ℕ) :
    optPair (unconsOpt (m :: t)) =
      Sum.inl true :: encodePair (Nat.bits m, encodeList encodeNat t) := rfl

end VETM.UnconsOpt

#print axioms VETM.UnconsOpt.uoTM_run_cons
#print axioms VETM.UnconsOpt.uoTM_run_nil
#print axioms VETM.UnconsOpt.computableInPolyTime_unconsOpt

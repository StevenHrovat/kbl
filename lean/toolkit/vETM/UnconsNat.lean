import Mathlib

/-!
# VETM.UnconsNat: the first `encodeList` parse stage (read the head element, KEEP the tail code)

Built in council session hunt/2026-12-13-1750 (run-1749, Celestia (Entropy) executor, no worker
ask). Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
gap Q-vetm-006 (docs/HOWTO-VETM.md item 6). Its latest progress note (pnp/2026-12-13-1350,
SuccEach.lean) names what is still open, quoted: "Still open: the general per-element combinator
for an ARBITRARY poly-time element machine (O-ETM-4 part (c)'s rest), and the `encodeList`
parser." Before this file the vETM read side parsed a single `encodeNat` code (ParseNat,
ParseNatKeep), and the list machines (SuccEach, RevEach) transformed a whole list code in one
machine; no brick read ONE element off an `encodeList` code and handed the rest on.

English first: a three-stack machine (input stack over `Bool`, output and scratch stacks over the
hub's pair alphabet `Bool ⊕ Bool`) reads `true :: bs.flatMap (fun b => [true, b]) ++ [false] ++ rest`
and halts with `encodePair (bs, rest)`, in exactly `2 * bs.length + 2 * rest.length + 4` steps.
Phase Z pops the element tag; then ParseNatKeep's phases run unchanged (R: bits to the scratch
stack as `inl`; D: the rest to the scratch stack as `inr`; E: pour onto the output stack). Since
`encodeList encodeNat (m :: t) = true :: encodeNat m ++ encodeList encodeNat t`, this gives
`ComputableInPolyTime (fun p : ℕ × List ℕ => encodeList encodeNat (p.1 :: p.2)) encodePair
  (fun p => (Nat.bits p.1, encodeList encodeNat p.2))` (`computableInPolyTime_unconsNat`): the
head's bits and the tail's own list code, ready for a next stage.

What this does and does not close: it is the "uncons" stage of the `encodeList` parser for ONE
element code (`encodeNat`), on NON-EMPTY lists. It is not the parser for an arbitrary element
code, and not the O-ETM-4 stack combinator (a next stage still has to be composed by hand, e.g.
with CompAlpha). Break attempts: (1) the empty list's code `[false]` carries no element tag
(`nil_code_untagged`), so the brick's domain is the non-empty lists; a version on all lists that
reads the head of `[]` as `0` would identify `[]` with `[0]` in its output (`nil_zero_collide`:
both give `(Nat.bits 0, [false])`), so it would lose information, which is why the domain is
restricted rather than defaulted. (2) Phase Z pops the tag without checking it is `true`; on
non-empty list codes it always is (`cons_code_tagged`). (3) The tail is copied, not checked to
be a well-formed list code. Every step count is exact.

`encodePair`, `encodeNat`, `encodeList` and `ComputableInPolyTime` are the hub's definitions
(PEqualNP.Library, bodies byte for byte, as in vETM/ParseNatKeep.lean and vETM/VETM.lean), in a
local namespace so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1,
time-bounded machines that chain with step counts adding.
-/

namespace VETM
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

/-- Labels: `none` = phase Z (pop the tag), `some none` = R, `some (some false)` = D,
`some (some true)` = E (the phases of ParseNatKeep's `keepTM`). -/
def unconsTM : FinTM2 where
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
      TM2.Stmt.pop (0 : Fin 3) (fun _ _ => (none : Option Sym))
        (TM2.Stmt.goto fun _ => some none)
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

abbrev UCfg := unconsTM.Cfg

def uc (l : Option (Option (Option Bool))) (v : Option Sym) (a : List Bool) (b c : List Sym) :
    UCfg :=
  ⟨l, v, ustk a b c⟩

theorem sZ (x : Bool) (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind unconsTM.step (some (uc (some none) v (x :: r) out tmp)) =
      some (uc (some (some none)) none r out tmp) := by ustep

theorem sR_pair (b : Bool) (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind unconsTM.step (some (uc (some (some none)) v (true :: b :: r) out tmp)) =
      some (uc (some (some none)) none r out (Sum.inl b :: tmp)) := by ustep

theorem sR_end (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind unconsTM.step (some (uc (some (some none)) v (false :: r) out tmp)) =
      some (uc (some (some (some false))) none r out tmp) := by ustep

theorem sD_cons (x : Bool) (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind unconsTM.step (some (uc (some (some (some false))) v (x :: r) out tmp)) =
      some (uc (some (some (some false))) none r out (Sum.inr x :: tmp)) := by ustep

theorem sD_nil (out tmp : List Sym) (v : Option Sym) :
    flip bind unconsTM.step (some (uc (some (some (some false))) v [] out tmp)) =
      some (uc (some (some (some true))) none [] out tmp) := by ustep

theorem sE_cons (out : List Sym) (x : Sym) (tmp : List Sym) (v : Option Sym) :
    flip bind unconsTM.step (some (uc (some (some (some true))) v [] out (x :: tmp))) =
      some (uc (some (some (some true))) none [] (x :: out) tmp) := by ustep

theorem sE_nil (out : List Sym) (v : Option Sym) :
    flip bind unconsTM.step (some (uc (some (some (some true))) v [] out [])) =
      some (uc none none [] out []) := by ustep

/-- Phase R: `bs.length + 1` steps move the pairs onto the scratch stack as `inl` letters and
consume the end marker. -/
theorem phaseR (bs r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    (flip bind unconsTM.step)^[bs.length + 1]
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
    (flip bind unconsTM.step)^[r.length + 1] (some (uc (some (some (some false))) v r out tmp)) =
    some (uc (some (some (some true))) none [] out (r.reverse.map Sum.inr ++ tmp)) := by
  induction r generalizing tmp v with
  | nil => exact sD_nil out tmp v
  | cons x r ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sD_cons, ih]
    simp

/-- Phase E: `tmp.length + 1` steps pour the scratch stack onto the output stack, then halt. -/
theorem phaseE (tmp out : List Sym) (v : Option Sym) :
    (flip bind unconsTM.step)^[tmp.length + 1] (some (uc (some (some (some true))) v [] out tmp)) =
    some (uc none none [] (tmp.reverse ++ out) []) := by
  induction tmp generalizing out v with
  | nil => exact sE_nil out v
  | cons x tmp ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sE_cons, ih]
    simp

theorem init_eq (l : List Bool) : initList unconsTM l = uc (some none) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem halt_eq (l : List Sym) : haltList unconsTM l = uc none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run: from a tag, the pair code of `bs` and any rest, the machine halts with
`encodePair (bs, rest)` in exactly `2 * bs.length + 2 * r.length + 4` steps. -/
theorem unconsTM_run (x : Bool) (bs r : List Bool) :
    (flip bind unconsTM.step)^[2 * bs.length + 2 * r.length + 4]
      (some (initList unconsTM ((x :: (bs.flatMap (fun b => [true, b]) ++ [false] ++ r) : List Bool)))) =
    some (haltList unconsTM (encodePair (bs, r))) := by
  have hsplit : 2 * bs.length + 2 * r.length + 4 =
      ((r.reverse.map (Sum.inr : Bool → Sym) ++ bs.reverse.map Sum.inl).length + 1) +
        ((r.length + 1) + ((bs.length + 1) + 1)) := by
    simp only [List.length_append, List.length_map, List.length_reverse]; omega
  have hl : bs.flatMap (fun b => [true, b]) ++ [false] ++ r =
      bs.flatMap (fun b => [true, b]) ++ false :: r := by simp
  rw [hsplit, init_eq, halt_eq, hl, Function.iterate_add_apply,
    Function.iterate_add_apply (m := r.length + 1), Function.iterate_add_apply (m := bs.length + 1),
    Function.iterate_one, sZ, phaseR, List.append_nil, phaseD, phaseE]
  simp [encodePair]

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- The raw uncons brick: from a tag, the pair code of a bit list and any rest, one machine hands
the bits and the rest on as the hub's pair code, in poly time (`2 * |bs| + 2 * |rest| + 4 ≤ 2 n`
steps for input length `n = 2 * |bs| + 2 + |rest|`). -/
theorem computableInPolyTime_unconsBits :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => true :: (p.1.flatMap (fun b => [true, b]) ++ [false] ++ p.2))
      encodePair (fun p => p) := by
  refine ⟨{ tm := unconsTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Sym,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 1, outputsFun := ?_ }⟩
  rintro ⟨bs, r⟩
  have hlen : (true :: (bs.flatMap (fun b => [true, b]) ++ [false] ++ r)).length =
      2 * bs.length + 2 + r.length := by
    simp [List.length_flatMap]; ring
  refine ⟨⟨2 * bs.length + 2 * r.length + 4, ?_⟩, ?_⟩
  · have e1 := map_refl (true :: (bs.flatMap (fun b => [true, b]) ++ [false] ++ r))
    have e2 := map_refl (encodePair (bs, r))
    refine (congrArg (fun l : List Bool =>
      (flip bind unconsTM.step)^[2 * bs.length + 2 * r.length + 4]
        (some (initList unconsTM l))) e1).trans ?_
    exact (unconsTM_run true bs r).trans
      (congrArg (fun l : List Sym => some (haltList unconsTM l)) e2.symm)
  · simp only [hlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- A non-empty list code starts with its element tag, then the head's own code, then the tail's
list code. -/
theorem cons_code_tagged (m : ℕ) (t : List ℕ) :
    encodeList encodeNat (m :: t) =
      true :: ((Nat.bits m).flatMap (fun b => [true, b]) ++ [false] ++ encodeList encodeNat t) := by
  simp [encodeList, encodeNat]

/-- The uncons stage of the `encodeList encodeNat` parser: from the code of a non-empty list
`m :: t`, one machine writes `encodePair (Nat.bits m, encodeList encodeNat t)`, the head's bits and
the tail's own list code, ready for a next stage. -/
theorem computableInPolyTime_unconsNat :
    ComputableInPolyTime (fun p : ℕ × List ℕ => encodeList encodeNat (p.1 :: p.2)) encodePair
      (fun p => (Nat.bits p.1, encodeList encodeNat p.2)) := by
  obtain ⟨c⟩ := computableInPolyTime_unconsBits
  refine ⟨{ tm := c.tm, inputAlphabet := c.inputAlphabet, outputAlphabet := c.outputAlphabet,
             time := c.time, outputsFun := fun p => ?_ }⟩
  have h := c.outputsFun (Nat.bits p.1, encodeList encodeNat p.2)
  rw [cons_code_tagged]
  exact h

/-- Break check (1): the empty list's code carries no element tag, so the brick's domain is the
non-empty lists. -/
theorem nil_code_untagged (r : List Bool) : encodeList encodeNat ([] : List ℕ) ≠ true :: r := by
  simp [encodeList]

/-- Break check (1'): a version on all lists that read the head of `[]` as `0` would give `[]`
and `[0]` the same output, so it would lose information. -/
theorem nil_zero_collide :
    (Nat.bits ((([] : List ℕ)).headD 0), encodeList encodeNat ([] : List ℕ).tail) =
      (Nat.bits (([0] : List ℕ).headD 0), encodeList encodeNat ([0] : List ℕ).tail) ∧
    ([] : List ℕ) ≠ [0] := by
  refine ⟨rfl, by simp⟩

/-- Break check (3): the brick keeps the tail: for `m = 1`, `t = [0]` the output carries the
tail's code `[true, false, false]` on the `inr` side. -/
theorem uncons_keeps_tail :
    encodePair (Nat.bits 1, encodeList encodeNat [0]) ≠ encodePair (Nat.bits 1, encodeList encodeNat []) := by
  decide

end VETM

#print axioms VETM.unconsTM_run
#print axioms VETM.computableInPolyTime_unconsBits
#print axioms VETM.computableInPolyTime_unconsNat

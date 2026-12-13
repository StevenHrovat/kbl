import Mathlib

/-!
# VETM.ParseNatKeep: a parse machine that KEEPS the rest (hands value and rest on, as the pair code)

Built in council session hunt/2026-12-13-0606 (run-0604, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
gap Q-vetm-006 (docs/HOWTO-VETM.md item 6). The ParseNat.lean entry (hunt/2026-12-12-1904) names
what is still open: "a parser that keeps `rest` for a next stage (needs O-ETM-4)"; the
pnp/2026-12-13-0543 finding names ParseNat's "discarded `rest`" as part of the open stack
combinator. Before this file the vETM read side either skipped a code (`skipNat`, rest only) or
read it and threw the rest away (`parseTM`, value only).

English first: a three-stack machine (input stack over `Bool`, output and scratch stacks over the
hub's pair alphabet `Bool ⊕ Bool`) reads `bs.flatMap (fun b => [true, b]) ++ [false] ++ rest`
and halts with `encodePair (bs, rest)` on its output stack, in exactly
`2 * bs.length + 2 * rest.length + 3` steps. Phase R pops a tag; on `true` it pops the bit and
pushes `inl bit` on the scratch stack; on `false` it goes to phase D, which pops each rest letter
and pushes `inr letter` on the scratch stack; phase E pours the scratch stack onto the output
stack, one reversal putting both parts back in order. Hence
`ComputableInPolyTime (fun p => encodeNat p.1 ++ p.2) encodePair (fun p => (Nat.bits p.1, p.2))`
(`computableInPolyTime_parseNatKeep`, polynomial `2 X + 1`).

What this does and does not close: it is the "keep `rest`" half for one self-delimiting code,
done inside one machine by changing alphabet (Bool in, pair code out). It is NOT the stack
combinator of O-ETM-4 (a sub-machine run on the head of a stack while `rest` waits across
rounds); a next stage still has to be composed by hand. Break attempt: pushing the bits straight
to the output stack would reverse them (hence the scratch stack); the machine does not check that
`rest` is well formed, it copies it; `keep_not_discard` checks that the output really differs
from the discard brick's. Every step count is exact.

`encodePair` and `ComputableInPolyTime` are the hub's definitions (PEqualNP.Library, bodies byte
for byte, as in vETM/TruncPair.lean), `encodeNat` as in vETM/ParseNat.lean, in a local namespace
so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded machines that
chain with step counts adding.
-/

namespace VETM
open Turing

abbrev Sym := Bool ⊕ Bool

def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

def KΓ : Fin 3 → Type
  | 0 => Bool
  | 1 => Sym
  | 2 => Sym

instance instFintypeKΓ : ∀ k : Fin 3, Fintype (KΓ k)
  | 0 => (inferInstance : Fintype Bool)
  | 1 => (inferInstance : Fintype Sym)
  | 2 => (inferInstance : Fintype Sym)

def tagT : Option Sym → Bool
  | some (Sum.inl true) => true
  | _ => false

def keepTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := KΓ
  Λ := Option Bool
  main := none
  σ := Option Sym
  initialState := none
  m := fun l => match l with
    | none =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map Sum.inl : Option Sym))
        (TM2.Stmt.branch (fun s => tagT s)
          (TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map Sum.inl : Option Sym))
            (TM2.Stmt.push (2 : Fin 3) (fun s => (s.getD (Sum.inl false) : Sym))
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => none))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some false)))
    | some false =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map Sum.inr : Option Sym))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (2 : Fin 3) (fun s => (s.getD (Sum.inl false) : Sym))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some false)))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some true)))
    | some true =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option Sym))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => (s.getD (Sum.inl false) : Sym))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some true)))
          TM2.Stmt.halt)

def kstk (a : List Bool) (b c : List Sym) : ∀ k : Fin 3, List (KΓ k)
  | 0 => a
  | 1 => b
  | 2 => c

macro "kstep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

abbrev KCfg := keepTM.Cfg

def kc (l : Option (Option Bool)) (v : Option Sym) (a : List Bool) (b c : List Sym) : KCfg :=
  ⟨l, v, kstk a b c⟩

theorem sR_pair (b : Bool) (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind keepTM.step (some (kc (some none) v (true :: b :: r) out tmp)) =
      some (kc (some none) none r out (Sum.inl b :: tmp)) := by kstep

theorem sR_end (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind keepTM.step (some (kc (some none) v (false :: r) out tmp)) =
      some (kc (some (some false)) none r out tmp) := by kstep

theorem sD_cons (x : Bool) (r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    flip bind keepTM.step (some (kc (some (some false)) v (x :: r) out tmp)) =
      some (kc (some (some false)) none r out (Sum.inr x :: tmp)) := by kstep

theorem sD_nil (out tmp : List Sym) (v : Option Sym) :
    flip bind keepTM.step (some (kc (some (some false)) v [] out tmp)) =
      some (kc (some (some true)) none [] out tmp) := by kstep

theorem sE_cons (out : List Sym) (x : Sym) (tmp : List Sym) (v : Option Sym) :
    flip bind keepTM.step (some (kc (some (some true)) v [] out (x :: tmp))) =
      some (kc (some (some true)) none [] (x :: out) tmp) := by kstep

theorem sE_nil (out : List Sym) (v : Option Sym) :
    flip bind keepTM.step (some (kc (some (some true)) v [] out [])) =
      some (kc none none [] out []) := by kstep

/-- Phase R: `bs.length + 1` steps move the pairs onto the scratch stack as `inl` letters and
consume the end marker. -/
theorem phaseR (bs r : List Bool) (out tmp : List Sym) (v : Option Sym) :
    (flip bind keepTM.step)^[bs.length + 1]
      (some (kc (some none) v (bs.flatMap (fun b => [true, b]) ++ false :: r) out tmp)) =
    some (kc (some (some false)) none r out (bs.reverse.map Sum.inl ++ tmp)) := by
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
    (flip bind keepTM.step)^[r.length + 1] (some (kc (some (some false)) v r out tmp)) =
    some (kc (some (some true)) none [] out (r.reverse.map Sum.inr ++ tmp)) := by
  induction r generalizing tmp v with
  | nil => exact sD_nil out tmp v
  | cons x r ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sD_cons, ih]
    simp

/-- Phase E: `tmp.length + 1` steps pour the scratch stack onto the output stack, then halt. -/
theorem phaseE (tmp out : List Sym) (v : Option Sym) :
    (flip bind keepTM.step)^[tmp.length + 1] (some (kc (some (some true)) v [] out tmp)) =
    some (kc none none [] (tmp.reverse ++ out) []) := by
  induction tmp generalizing out v with
  | nil => exact sE_nil out v
  | cons x tmp ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sE_cons, ih]
    simp

theorem init_eq (l : List Bool) : initList keepTM l = kc (some none) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem halt_eq (l : List Sym) : haltList keepTM l = kc none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run: from the pair code of `bs` followed by `rest`, the machine halts with
`encodePair (bs, rest)` in exactly `2 * bs.length + 2 * rest.length + 3` steps. -/
theorem keepTM_run (bs r : List Bool) :
    (flip bind keepTM.step)^[2 * bs.length + 2 * r.length + 3]
      (some (initList keepTM (bs.flatMap (fun b => [true, b]) ++ [false] ++ r))) =
    some (haltList keepTM (encodePair (bs, r))) := by
  have hsplit : 2 * bs.length + 2 * r.length + 3 =
      ((r.reverse.map (Sum.inr : Bool → Sym) ++ bs.reverse.map Sum.inl).length + 1) +
        ((r.length + 1) + (bs.length + 1)) := by
    simp only [List.length_append, List.length_map, List.length_reverse]; omega
  have hl : bs.flatMap (fun b => [true, b]) ++ [false] ++ r =
      bs.flatMap (fun b => [true, b]) ++ false :: r := by simp
  rw [hsplit, init_eq, halt_eq, hl, Function.iterate_add_apply,
    Function.iterate_add_apply (m := r.length + 1), phaseR, List.append_nil, phaseD, phaseE]
  simp [encodePair]

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- The raw keep-the-rest parse brick: from the pair code of a bit list followed by any rest,
one machine hands BOTH on, as the hub's pair code `encodePair (bs, rest)`, in poly time
(`2 * |bs| + 2 * |rest| + 3 ≤ 2 n + 1` steps for input length `n = 2 * |bs| + 1 + |rest|`). -/
theorem computableInPolyTime_parseBitsKeep :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => p.1.flatMap (fun b => [true, b]) ++ [false] ++ p.2)
      encodePair (fun p => p) := by
  refine ⟨{ tm := keepTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Sym,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 1, outputsFun := ?_ }⟩
  rintro ⟨bs, r⟩
  have hlen : (bs.flatMap (fun b => [true, b]) ++ [false] ++ r).length =
      2 * bs.length + 1 + r.length := by
    simp [List.length_flatMap]; ring
  refine ⟨⟨2 * bs.length + 2 * r.length + 3, ?_⟩, ?_⟩
  · have e1 := map_refl (bs.flatMap (fun b => [true, b]) ++ [false] ++ r)
    have e2 := map_refl (encodePair (bs, r))
    refine (congrArg (fun l : List Bool =>
      (flip bind keepTM.step)^[2 * bs.length + 2 * r.length + 3] (some (initList keepTM l))) e1).trans ?_
    exact (keepTM_run bs r).trans
      (congrArg (fun l : List Sym => some (haltList keepTM l)) e2.symm)
  · simp only [hlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- The keep-the-rest parse brick for `encodeNat`: from `encodeNat m ++ rest` one machine writes
`encodePair (Nat.bits m, rest)`, so a next stage gets both the decoded bits and the untouched
rest (ParseNat.lean's `parseTM` discards the rest). -/
theorem computableInPolyTime_parseNatKeep :
    ComputableInPolyTime (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodePair
      (fun p => (Nat.bits p.1, p.2)) := by
  obtain ⟨c⟩ := computableInPolyTime_parseBitsKeep
  exact ⟨{ tm := c.tm, inputAlphabet := c.inputAlphabet, outputAlphabet := c.outputAlphabet,
           time := c.time, outputsFun := fun p => c.outputsFun (Nat.bits p.1, p.2) }⟩

/-- Break check: the brick is not the discard brick; the rest survives, e.g. for `m = 1` and
rest `[true]` the output is `[inl true, inr true]`, not `[inl true]`. -/
theorem keep_not_discard :
    encodePair (Nat.bits 1, [true]) ≠ encodePair (Nat.bits 1, []) := by decide

end VETM

#print axioms VETM.keepTM_run
#print axioms VETM.computableInPolyTime_parseBitsKeep
#print axioms VETM.computableInPolyTime_parseNatKeep

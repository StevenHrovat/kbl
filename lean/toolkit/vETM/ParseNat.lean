import Mathlib

/-!
# VETM.ParseNat: a machine that READS the pair code of a bit list (the parse half for `encodeNat`)

Built in council session hunt/2026-12-12-1904 (run-1902, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
gap Q-vetm-006 (docs/HOWTO-VETM.md item 6, "parse/emit bricks for `encodeList`/`encodeNat`");
the hunt/2026-12-12-1805 entry for EmitNat.lean names what is still open: "the parse stage from
`encodeNat m ++ rest`". kbl lean/toolkit/README.md open step (1) ("a machine that OUTPUTS the
decoded value (not only skips)"). Before this file the vETM read side only skipped a code
(`skipNat`); this machine hands the decoded bits on.

English first: a three-stack machine reads `bs.flatMap (fun b => [true, b]) ++ [false] ++ rest`
and halts with `bs` on its output stack, in `2 * bs.length + rest.length + 3` steps. Phase R
pops a tag; on `true` it pops the bit and pushes it on a scratch stack (one step per pair); on
`false` it goes to phase D, which pops and discards the rest of the input (the halt
configuration needs every non-output stack empty); phase E pops the scratch stack onto the
output stack, which turns the reversed bits back into order. Hence `Nat.bits m` is computed from
`encodeNat m ++ rest` (`computableWithin_parseNat_rest`) and from `encodeNat m` alone
(`computableWithin_parseNat`), the inverse direction of `computableWithin_emitNat`.

Break attempt: writing the bits straight onto the output stack while reading gives them
reversed (last-in first-out), which is why the scratch stack is there. A second break: the
machine does not check that `rest` is well formed; it discards it, so the brick says nothing
about what follows the code. Every step count is exact.

`ComputableWithin` and `encodeNat` below are the hub's definitions (bodies byte for byte, as in
vETM/VETM.lean and vETM/EmitNat.lean, pnp closure 695e454d3e42), in a local namespace so the
file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded machines that chain
with step counts adding.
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

/-- The parse machine: stack `0` input, `1` output, `2` scratch; label `none` = phase R (read
pairs), `some false` = phase D (discard the rest), `some true` = phase E (emit the bits). The
variable holds the last popped symbol and is reset to `none` before every jump. -/
def parseTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Option Bool
  main := none
  σ := Option Bool
  initialState := none
  m := fun l => match l with
    | none =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.getD false)
          (TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
            (TM2.Stmt.push (2 : Fin 3) (fun s => s.getD false)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => none))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some false)))
    | some false =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some false))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some true)))
    | some true =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => s.getD false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => some true)))
          TM2.Stmt.halt)

/-- Three stacks as one configuration (input, output, scratch). -/
def pstk (a b c : List Bool) : ∀ k : parseTM.K, List (parseTM.Γ k) := ![a, b, c]

/-- Phase R: `bs.length + 1` steps read the pairs onto the scratch stack and consume the end
marker. -/
theorem parse_phaseR (bs rest tmp : List Bool) :
    (flip bind parseTM.step)^[bs.length + 1]
      (some ⟨some none, none, pstk (bs.flatMap (fun b => [true, b]) ++ false :: rest) [] tmp⟩) =
    some ⟨some (some false), none, pstk rest [] (bs.reverse ++ tmp)⟩ := by
  induction bs generalizing tmp with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (parseTM.m none) none (pstk (false :: rest) [] tmp)) = _
    simp only [parseTM, TM2.stepAux]
    simp [pstk]
    congr 2; funext k; fin_cases k <;> rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind parseTM.step
        (some ⟨some none, none,
          pstk ((b :: bs).flatMap (fun b => [true, b]) ++ false :: rest) [] tmp⟩) =
        some ⟨some none, none,
          pstk (bs.flatMap (fun b => [true, b]) ++ false :: rest) [] (b :: tmp)⟩ := by
      change some (TM2.stepAux (parseTM.m none) none
        (pstk ((b :: bs).flatMap (fun b => [true, b]) ++ false :: rest) [] tmp)) = _
      simp only [parseTM, TM2.stepAux]
      simp [pstk]
      congr 2; funext k; fin_cases k <;> rfl
    rw [hstep, ih]
    simp

/-- Phase D: `rest.length + 1` steps discard the rest of the input. -/
theorem parse_phaseD (rest tmp : List Bool) :
    (flip bind parseTM.step)^[rest.length + 1]
      (some ⟨some (some false), none, pstk rest [] tmp⟩) =
    some ⟨some (some true), none, pstk [] [] tmp⟩ := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (parseTM.m (some false)) none (pstk [] [] tmp)) = _
    simp only [parseTM, TM2.stepAux]
    simp [pstk]
    congr 2; funext k; fin_cases k <;> rfl
  | cons r rs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind parseTM.step (some ⟨some (some false), none, pstk (r :: rs) [] tmp⟩) =
        some ⟨some (some false), none, pstk rs [] tmp⟩ := by
      change some (TM2.stepAux (parseTM.m (some false)) none (pstk (r :: rs) [] tmp)) = _
      simp only [parseTM, TM2.stepAux]
      simp [pstk]
      congr 2; funext k; fin_cases k <;> rfl
    rw [hstep, ih]

/-- Phase E: `tmp.length + 1` steps pop the scratch stack onto the output stack, then halt. -/
theorem parse_phaseE (tmp out : List Bool) :
    (flip bind parseTM.step)^[tmp.length + 1]
      (some ⟨some (some true), none, pstk [] out tmp⟩) =
    some ⟨none, none, pstk [] (tmp.reverse ++ out) []⟩ := by
  induction tmp generalizing out with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (parseTM.m (some true)) none (pstk [] out [])) = _
    simp only [parseTM, TM2.stepAux]
    simp [pstk]
    congr 2; funext k; fin_cases k <;> rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind parseTM.step (some ⟨some (some true), none, pstk [] out (b :: bs)⟩) =
        some ⟨some (some true), none, pstk [] (b :: out) bs⟩ := by
      change some (TM2.stepAux (parseTM.m (some true)) none (pstk [] out (b :: bs))) = _
      simp only [parseTM, TM2.stepAux]
      simp [pstk]
      congr 2; funext k; fin_cases k <;> rfl
    rw [hstep, ih]
    simp

/-- The whole run: from the pair code of `bs` followed by `rest`, the machine halts with `bs`
in `2 * bs.length + rest.length + 3` steps. -/
theorem parseTM_run (bs rest : List Bool) :
    (flip bind parseTM.step)^[2 * bs.length + rest.length + 3]
      (some (initList parseTM (bs.flatMap (fun b => [true, b]) ++ [false] ++ rest))) =
    some (haltList parseTM bs) := by
  have hinit : initList parseTM (bs.flatMap (fun b => [true, b]) ++ [false] ++ rest) =
      ⟨some none, none, pstk (bs.flatMap (fun b => [true, b]) ++ false :: rest) [] []⟩ := by
    simp only [initList, List.append_assoc, List.singleton_append]
    congr 1
    funext (k : Fin 3); fin_cases k <;> rfl
  have hhalt : haltList parseTM bs = ⟨none, none, pstk [] (bs.reverse.reverse ++ []) []⟩ := by
    simp only [haltList, List.reverse_reverse, List.append_nil]
    congr 1
    funext (k : Fin 3); fin_cases k <;> rfl
  have hsplit : 2 * bs.length + rest.length + 3 =
      (bs.reverse.length + 1) + ((rest.length + 1) + (bs.length + 1)) := by
    rw [List.length_reverse]; omega
  rw [hinit, hhalt, hsplit, Function.iterate_add_apply (n := (rest.length + 1) + (bs.length + 1)),
    Function.iterate_add_apply (m := rest.length + 1) (n := bs.length + 1),
    parse_phaseR, List.append_nil, parse_phaseD]
  exact parse_phaseE bs.reverse []

theorem list_map_id'' (l : List Bool) : l.map (Equiv.refl Bool).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- The raw parse brick: the bit list is read back from its pair code followed by any rest,
within `2 * bs.length + rest.length + 3` steps. -/
theorem computableWithin_parseBits_rest :
    ComputableWithin (fun p : List Bool × List Bool => p.1.flatMap (fun b => [true, b]) ++ [false] ++ p.2)
      (fun bs : List Bool => bs) Prod.fst (fun p => 2 * p.1.length + p.2.length + 3) := by
  refine ⟨⟨parseTM, Equiv.refl Bool, Equiv.refl Bool⟩, fun p => ?_⟩
  refine ⟨⟨⟨2 * p.1.length + p.2.length + 3, ?_⟩, le_refl _⟩⟩
  have h1 : (p.1.flatMap (fun b => [true, b]) ++ [false] ++ p.2).map (Equiv.refl Bool).invFun =
      p.1.flatMap (fun b => [true, b]) ++ [false] ++ p.2 := list_map_id'' _
  have h2 : p.1.map (Equiv.refl Bool).invFun = p.1 := list_map_id'' _
  refine (congrArg (fun x : List Bool =>
    (flip bind parseTM.step)^[2 * p.1.length + p.2.length + 3] (some (initList parseTM x))) h1).trans ?_
  exact (parseTM_run p.1 p.2).trans
    (congrArg (fun y : List Bool => some (haltList parseTM y)) h2.symm)

/-- The parse brick with a rest: `Nat.bits m` is read from `encodeNat m ++ rest` within
`2 * (Nat.bits m).length + rest.length + 3` steps (the rest is discarded, not checked). -/
theorem computableWithin_parseNat_rest :
    ComputableWithin (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun m : ℕ => Nat.bits m)
      Prod.fst (fun p => 2 * (Nat.bits p.1).length + p.2.length + 3) := by
  refine ⟨⟨parseTM, Equiv.refl Bool, Equiv.refl Bool⟩, fun p => ?_⟩
  refine ⟨⟨⟨2 * (Nat.bits p.1).length + p.2.length + 3, ?_⟩, le_refl _⟩⟩
  have h1 : (encodeNat p.1 ++ p.2).map (Equiv.refl Bool).invFun =
      (Nat.bits p.1).flatMap (fun b => [true, b]) ++ [false] ++ p.2 := list_map_id'' _
  have h2 : (Nat.bits p.1).map (Equiv.refl Bool).invFun = Nat.bits p.1 := list_map_id'' _
  refine (congrArg (fun x : List Bool =>
    (flip bind parseTM.step)^[2 * (Nat.bits p.1).length + p.2.length + 3]
      (some (initList parseTM x))) h1).trans ?_
  exact (parseTM_run (Nat.bits p.1) p.2).trans
    (congrArg (fun y : List Bool => some (haltList parseTM y)) h2.symm)

/-- The parse brick: `Nat.bits m` is read from `encodeNat m` within
`2 * (Nat.bits m).length + 3` steps (the inverse direction of `computableWithin_emitNat`). -/
theorem computableWithin_parseNat :
    ComputableWithin encodeNat (fun m : ℕ => Nat.bits m) id
      (fun m => 2 * (Nat.bits m).length + 3) := by
  refine ⟨⟨parseTM, Equiv.refl Bool, Equiv.refl Bool⟩, fun m => ?_⟩
  refine ⟨⟨⟨2 * (Nat.bits m).length + 3, ?_⟩, le_refl _⟩⟩
  have h1 : (encodeNat m).map (Equiv.refl Bool).invFun =
      (Nat.bits m).flatMap (fun b => [true, b]) ++ [false] ++ [] := by
    rw [List.append_nil]; exact list_map_id'' _
  have h2 : (Nat.bits m).map (Equiv.refl Bool).invFun = Nat.bits m := list_map_id'' _
  have hT : 2 * (Nat.bits m).length + 3 = 2 * (Nat.bits m).length + ([] : List Bool).length + 3 := by
    simp
  refine (congrArg (fun x : List Bool =>
    (flip bind parseTM.step)^[2 * (Nat.bits m).length + 3] (some (initList parseTM x))) h1).trans ?_
  rw [hT]
  exact (parseTM_run (Nat.bits m) []).trans
    (congrArg (fun y : List Bool => some (haltList parseTM y)) h2.symm)

end VETM

#print axioms VETM.computableWithin_parseBits_rest
#print axioms VETM.computableWithin_parseNat_rest
#print axioms VETM.computableWithin_parseNat

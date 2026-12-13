import Mathlib

/-!
# VETM.StripPair: the E0 strip on the hub's pair code `encodeNat` costs at most `2 * |x| + 3` TM2 steps

Built in council session pnp/2026-12-13-1619 (run-1618, Celestia (Entropy) executor, no worker ask).
Created with AI assistance.

Need [R]: kbl layers/pnp/DESK.md open step {Q-deskpnp-015}, opened by pnp/2026-12-13-1106
(vETM/StripLast.lean, README 2as), quoted: "the strip on the hub's pair code `encodeNat`
(`(Nat.bits m).flatMap (fun b => [true, b]) ++ [false]`, where the leading 1 is the pair just above
the end marker; StripLast works on raw `Nat.bits`)".

English first. On the hub's code a positive numeral `m` with LSB-first bits `l ++ [true]` is written
`l.flatMap (fun b => [true, b]) ++ [true, true, false]`: its leading 1 is the pair `[true, true]`
just above the end marker `false`, at the BOTTOM of the machine's input stack.
* `stripPair` removes that pair: a string ending in `[true, true, false]` loses those three symbols
  and gets its end marker back; every other string is left as it is (the same total rule off the
  image as StripLead and StripLast: identity; P-005 leaves the rule open).
* One three-stack machine `spTM` (input, output, scratch) computes `stripPair` (`spTM_run`): it pours
  the input onto the scratch stack (`|x|` steps plus one for the empty pop), then in ONE step pops up
  to three symbols from the scratch top (the former bottom) and either recognises `false, true, true`
  (writes the end marker `false` at the bottom of the output) or pushes back what it popped, then
  pours the rest onto the output. Exactly `2 * |x|` steps on a string ending in `[true, true, false]`,
  `2 * |x| + 3` on every other nonempty string, `2` on the empty one; so the hub's `ComputableWithin`
  with the budget `2 * |x| + 3` (`computableWithin_stripPair`) and the hub's `ComputableInPolyTime`
  with the polynomial `2 X + 3` (`computableInPolyTime_stripPair`).
* Join with the numeral reading (hunt's LeadOne, copied as in StripLast): on the code of `1 l` the
  strip returns `l`'s pairs plus the end marker (`stripPair_encodeNat_withLead`); for every positive
  `m` it is the code of `(Nat.bits m).dropLast` (`stripPair_encodeNat`); "1" strips to `[false]`,
  the code of 0 (`stripPair_encodeNat_one`). When the bits below the leading 1 are themselves a
  numeral's bits `Nat.bits k`, the result is `encodeNat k` (`stripPair_encodeNat_eq`).
* Cost compared with StripLast: the pair code doubles the length (`|encodeNat m| = 2 |bits m| + 1`),
  and the machine stays linear in the code length; StripLead (MSB first, top) costs 1 step.
* BREAK (`stripPair_not_injective`): off the image the strip forgets what was removed
  (`[true, true, false]` and `[false]` both go to `[false]`); on strings that end in
  `[true, true, false]` it is injective (`stripPair_injOn`).

What this does NOT show [open]: a LOWER bound, as in StripLast; no theorem here says a TM2 machine
cannot strip the bottom pair faster than linear. Also open: whether the result is canonical, since
the bits below the leading 1 may end in 0 (e.g. 5 = bits [1,0,1] strips to bits [1,0], which is not
`Nat.bits` of any number); `stripPair_encodeNat_eq` needs that hypothesis.

DMP frame: COUNT = at most `2|x| + 3` steps for the pair-code strip (StripLast: `2|x| + 2` on raw
bits, StripLead: 1 on MSB first); WHY-LINK = the leading 1 is the last pair a stack machine reaches
when the code is LSB first; TICKS = `|x|+1` pour, 1 look of up to 3 symbols, the rest a pour;
BREAK = off the image the strip forgets the pair (`stripPair_not_injective`). `ComputableWithin` and
`ComputableInPolyTime` are the hub's definitions (bodies byte for byte, as in vETM/VETM.lean and
vETM/StripLast.lean), and `encodeNat` is the hub's (`PEqualNP/Defs`, copied as in vETM/Codes.lean),
in a local namespace so the file compiles against Mathlib.
-/

namespace VETM.StripPair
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

/-- Hub code for a natural number (as in vETM/Codes.lean, byte for byte). -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- Strip the pair code's leading 1: a final `[true, true, false]` becomes `[false]`;
every other string is left as it is. -/
def stripPair (l : List Bool) : List Bool :=
  match l.reverse with
  | false :: true :: true :: r => r.reverse ++ [false]
  | _ => l

theorem stripPair_append (y : List Bool) : stripPair (y ++ [true, true, false]) = y ++ [false] := by
  simp [stripPair]

@[simp] theorem stripPair_nil : stripPair [] = [] := rfl

/-! ### The machine -/

def IΓ : Fin 3 → Type
  | 0 => Bool
  | 1 => Bool
  | 2 => Bool

instance instFintypeIΓ : ∀ k : Fin 3, Fintype (IΓ k)
  | 0 => (inferInstance : Fintype Bool)
  | 1 => (inferInstance : Fintype Bool)
  | 2 => (inferInstance : Fintype Bool)

/-- Labels: `0` = pour input onto scratch, `1` = look at up to three former-bottom symbols,
`2` = pour scratch to output. -/
def spTM : FinTM2 where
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
            -- first symbol `true`: push it back, pour
            (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 2)))
            -- first symbol `false`: look at the second
            (TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option Bool))
              (TM2.Stmt.branch (fun s => s.isSome)
                (TM2.Stmt.branch (fun s => s.getD false)
                  -- `false, true`: look at the third
                  (TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option Bool))
                    (TM2.Stmt.branch (fun s => s.isSome)
                      (TM2.Stmt.branch (fun s => s.getD false)
                        -- `false, true, true`: the pair; write the end marker
                        (TM2.Stmt.push (1 : Fin 3) (fun _ => false)
                          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 2)))
                        -- `false, true, false`: push back
                        (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
                          (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
                            (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
                              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 2))))))
                      -- `false, true`, then empty: push back
                      (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
                        (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
                          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 2))))))
                  -- `false, false`: push back
                  (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
                    (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
                      (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 2)))))
                -- `false`, then empty: push back
                (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
                  (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => 2))))))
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

def ic (l : Option (Fin 3)) (a b c : List Bool) : spTM.Cfg := ⟨l, none, ik a b c⟩

theorem sR_cons (b : Bool) (r out tmp : List Bool) :
    flip bind spTM.step (some (ic (some 0) (b :: r) out tmp)) =
      some (ic (some 0) r out (b :: tmp)) := by istep

theorem sR_nil (out tmp : List Bool) :
    flip bind spTM.step (some (ic (some 0) [] out tmp)) = some (ic (some 1) [] out tmp) := by istep

/-- The look step on the pair: `false, true, true` on top of the scratch stack. -/
theorem sM_hit (out tmp : List Bool) :
    flip bind spTM.step (some (ic (some 1) [] out (false :: true :: true :: tmp))) =
      some (ic (some 2) [] (false :: out) tmp) := by istep

/-- The look step on anything else that is nonempty: the scratch stack is unchanged. -/
theorem sM_miss (out tmp : List Bool) (h0 : tmp ≠ [])
    (h : ∀ r, tmp ≠ false :: true :: true :: r) :
    flip bind spTM.step (some (ic (some 1) [] out tmp)) = some (ic (some 2) [] out tmp) := by
  match tmp, h0, h with
  | true :: t, _, _ => istep
  | [false], _, _ => istep
  | false :: false :: t, _, _ => istep
  | [false, true], _, _ => istep
  | false :: true :: false :: t, _, _ => istep
  | false :: true :: true :: t, _, h => exact absurd rfl (h t)

theorem sM_nil (out : List Bool) :
    flip bind spTM.step (some (ic (some 1) [] out [])) = some (ic none [] out []) := by istep

theorem sP_cons (b : Bool) (out tmp : List Bool) :
    flip bind spTM.step (some (ic (some 2) [] out (b :: tmp))) =
      some (ic (some 2) [] (b :: out) tmp) := by istep

theorem sP_nil (out : List Bool) :
    flip bind spTM.step (some (ic (some 2) [] out [])) = some (ic none [] out []) := by istep

/-- Pour phase onto scratch: `x.length` steps (reversed). -/
theorem sphaseR (x out tmp : List Bool) :
    (flip bind spTM.step)^[x.length] (some (ic (some 0) x out tmp)) =
    some (ic (some 0) [] out (x.reverse ++ tmp)) := by
  induction x generalizing tmp with
  | nil => simp
  | cons b x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sR_cons, ih]
    simp

/-- Pour phase onto output: `bs.length + 1` steps (reversed again). -/
theorem sphaseP (bs out : List Bool) :
    (flip bind spTM.step)^[bs.length + 1] (some (ic (some 2) [] out bs)) =
    some (ic none [] (bs.reverse ++ out) []) := by
  induction bs generalizing out with
  | nil => exact sP_nil out
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sP_cons, ih]
    simp

theorem sinit_eq (l : List Bool) : initList spTM l = ic (some 0) l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem shalt_eq (l : List Bool) : haltList spTM l = ic none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The step count of the run. -/
def spSteps (x : List Bool) : ℕ :=
  match x.reverse with
  | [] => 2
  | false :: true :: true :: _ => 2 * x.length
  | _ => 2 * x.length + 3

theorem spSteps_le (x : List Bool) : spSteps x ≤ 2 * x.length + 3 := by
  unfold spSteps
  split <;> omega

/-- The whole run: from `x` the machine halts with `stripPair x` on the output stack in exactly
`spSteps x` steps (`2 |x|` on the image, `2 |x| + 3` on other nonempty strings, `2` on `[]`). -/
theorem spTM_run (x : List Bool) :
    (flip bind spTM.step)^[spSteps x] (some (initList spTM x)) =
    some (haltList spTM (stripPair x)) := by
  rw [sinit_eq, shalt_eq]
  have hR : (flip bind spTM.step)^[x.length + 1] (some (ic (some 0) x [] [])) =
      some (ic (some 1) [] [] x.reverse) := by
    rw [Function.iterate_succ_apply', sphaseR, List.append_nil, sR_nil]
  unfold spSteps stripPair
  split
  · rename_i h
    have hx : x = [] := List.reverse_eq_nil_iff.mp h
    subst hx
    change (flip bind spTM.step)^[1 + 1] _ = _
    rw [Function.iterate_add_apply, Function.iterate_one, sR_nil, sM_nil]
    rfl
  · rename_i r h
    have hl : x.length = r.length + 3 := by
      have := congrArg List.length h; simp at this; omega
    have hsplit : 2 * x.length = (r.length + 1) + (1 + (x.length + 1)) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply (m := 1), hR, h,
      Function.iterate_one, sM_hit, sphaseP]
  · rename_i h1 h2
    have hne : x.reverse ≠ [] := fun h => h1 h
    have hmiss : ∀ r, x.reverse ≠ false :: true :: true :: r := fun r h => h2 r h
    have hsplit : 2 * x.length + 3 = (x.reverse.length + 1) + (1 + (x.length + 1)) := by
      simp only [List.length_reverse]; omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply (m := 1), hR,
      Function.iterate_one, sM_miss _ _ hne hmiss, sphaseP]
    simp

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- **The strip of the pair code's leading 1 costs at most `2 * |x| + 3` steps**, over the hub's
`ComputableWithin`. -/
theorem computableWithin_stripPair :
    ComputableWithin (fun l : List Bool => l) (fun l : List Bool => l) stripPair
      (fun x => 2 * x.length + 3) := by
  refine ⟨⟨spTM, Equiv.refl _, Equiv.refl _⟩, fun x => ⟨⟨⟨spSteps x, ?_⟩, spSteps_le x⟩⟩⟩
  have e1 := map_refl x
  have e2 := map_refl (stripPair x)
  refine (congrArg (fun l : List Bool =>
    (flip bind spTM.step)^[spSteps x] (some (initList spTM l))) e1).trans ?_
  exact (spTM_run x).trans (congrArg (fun l : List Bool => some (haltList spTM l)) e2.symm)

/-- So the pair-code strip is in the hub's polynomial time, with the polynomial `2 X + 3`. -/
theorem computableInPolyTime_stripPair :
    ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) stripPair := by
  refine ⟨{ tm := spTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3, outputsFun := ?_ }⟩
  intro x
  refine ⟨⟨spSteps x, ?_⟩, ?_⟩
  · have e1 := map_refl x
    have e2 := map_refl (stripPair x)
    refine (congrArg (fun l : List Bool =>
      (flip bind spTM.step)^[spSteps x] (some (initList spTM l))) e1).trans ?_
    exact (spTM_run x).trans (congrArg (fun l : List Bool => some (haltList spTM l)) e2.symm)
  · have := spSteps_le x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-! ### Join with the numeral reading (hunt's LeadOne, LSB first; copied as in StripLast) -/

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

/-- On the code of `1 l`, the strip returns `l`'s pairs plus the end marker. -/
theorem stripPair_encodeNat_withLead (l : List Bool) :
    stripPair (encodeNat (withLead l)) = l.flatMap (fun b => [true, b]) ++ [false] := by
  unfold encodeNat
  rw [bits_withLead, List.flatMap_append]
  have : l.flatMap (fun b => [true, b]) ++ [true].flatMap (fun b => [true, b]) ++ [false] =
      l.flatMap (fun b => [true, b]) ++ [true, true, false] := by simp
  rw [this, stripPair_append]

/-- For every positive numeral, the strip of its code is the pair code of its bits without the
leading 1. -/
theorem stripPair_encodeNat (n : ℕ) (hn : 0 < n) :
    stripPair (encodeNat n) = (Nat.bits n).dropLast.flatMap (fun b => [true, b]) ++ [false] := by
  obtain ⟨l, rfl⟩ := exists_withLead n hn
  rw [stripPair_encodeNat_withLead, bits_withLead, List.dropLast_concat]

/-- When the bits below the leading 1 are a numeral's bits, the result is that numeral's code. -/
theorem stripPair_encodeNat_eq (n k : ℕ) (hn : 0 < n) (hk : (Nat.bits n).dropLast = Nat.bits k) :
    stripPair (encodeNat n) = encodeNat k := by
  rw [stripPair_encodeNat n hn, hk]; rfl

/-- "1" strips to `[false]`, the code of 0. -/
theorem stripPair_encodeNat_one : stripPair (encodeNat 1) = encodeNat 0 := by
  rw [stripPair_encodeNat_eq 1 0 (by norm_num) (by simp)]

/-- BREAK: on all strings the strip is not injective. -/
theorem stripPair_not_injective : ¬ Function.Injective stripPair := by
  intro h
  have := @h [true, true, false] [false] rfl
  simp at this

/-- On strings that end in `[true, true, false]` the strip is injective. -/
theorem stripPair_injOn :
    Set.InjOn stripPair {l : List Bool | ∃ y, l = y ++ [true, true, false]} := by
  rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ he
  rw [stripPair_append, stripPair_append] at he
  rw [List.append_cancel_right he]

end VETM.StripPair

import Mathlib

/-!
# VETM.HomList: the `encodeList` writer for EVERY element code on bit elements

Built in council session hunt/2026-12-13-1233 (run-1232, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
kbl docs/GAPS.md Q-vetm-006, progress note of pnp/2026-12-13-1200 (vETM/GraphPair.lean), quoted:
"still open: the per-element form (a sub-machine on the HEAD of a stack, round after round, with
the rest kept; O-ETM-4 part (c)'s rest), hence the `encodeList` writer/parser for an arbitrary
element code". vETM/EmitList.lean wrote `encodeList` only for the one-bit code `fun b => [b]` and
its break `encodeList_two_bit_breaks` showed the two-bit code `fun b => [b, b]` is not covered.

English first: (1) for every letter map `h : Bool → List Bool` and every suffix `s`, one
three-stack machine `homTM h s` reads `x` and halts with `x.flatMap h ++ s` in exactly
`2 * |x| + 2` steps: it moves `x` onto a scratch stack, writes `s` in ONE step (`stepAux_pushAll`),
then writes each letter's image `h b` in ONE step from the last letter back
(`computableWithin_homSuffix`, hub `ComputableInPolyTime (fun x => x) (fun x => x)` form
`computableInPolyTime_homSuffix`). (2) Since `encodeList e x = x.flatMap (fun b => true :: e b) ++
[false]` for bit elements (`encodeList_eq_flatMap`), the hub's `encodeList e` is computed for EVERY
element code `e : Bool → List Bool` in `2 * |x| + 2` steps (`computableInPolyTime_encodeList`),
covering EmitList's break case `fun b => [b, b]` (`computableInPolyTime_encodeList_twoBit`).

Break attempt (what this does NOT cover): for elements that are themselves bit strings, the
per-element map "reverse each element" on the `encodeList` code is NOT a letter homomorphism of
the code plus a suffix (`reverseEach_not_hom`: three concrete lists force `h` to be the identity
and `s = []`, and a fourth then contradicts it). So a writer/transformer over `encodeList` codes
of `List Bool` elements still needs the per-element combinator (O-ETM-4 (c)'s rest), and the
`encodeList` parser is not built here.

`ComputableWithin`, `ComputableInPolyTime` and `encodeList` below are the hub's definitions
(PEqualNP.Library, bodies byte for byte, as in vETM/EmitList.lean and vETM/PairHom.lean), in a
local namespace so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded
machines that chain with step counts adding. COUNT reading [R]: `|x| + 1` ticks read, `|x| + 1`
ticks write.
-/

namespace VETM.HomList
open Turing

def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-! ### (1) The machine `x ↦ x.flatMap h ++ s` -/

/-- One statement that pushes every letter of `l` (first letter first) onto stack `1`. -/
def pushAll {Λ σ : Type} : List Bool → TM2.Stmt (fun _ : Fin 3 => Bool) Λ σ →
    TM2.Stmt (fun _ : Fin 3 => Bool) Λ σ
  | [], q => q
  | a :: l, q => TM2.Stmt.push (1 : Fin 3) (fun _ => a) (pushAll l q)

/-- Three stacks as one configuration (input, output, scratch). -/
def stk3 (a b c : List Bool) : ∀ _ : Fin 3, List Bool := ![a, b, c]

theorem stepAux_pushAll {Λ σ : Type} [DecidableEq (Fin 3)] (l : List Bool)
    (q : TM2.Stmt (fun _ : Fin 3 => Bool) Λ σ) (v : σ) (S : ∀ _ : Fin 3, List Bool) :
    TM2.stepAux (pushAll l q) v S = TM2.stepAux q v (Function.update S 1 (l.reverse ++ S 1)) := by
  induction l generalizing S with
  | nil =>
    show TM2.stepAux q v S = TM2.stepAux q v (Function.update S 1 (S 1))
    rw [Function.update_eq_self]
  | cons a l ih =>
    simp only [pushAll, TM2.stepAux]
    rw [ih, Function.update_idem, Function.update_self]
    simp

/-- The machine: label `false` = read phase, `true` = write phase; stack `0` input, `1` output,
`2` scratch. -/
def homTM (h : Bool → List Bool) (s : List Bool) : FinTM2 where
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
          (TM2.Stmt.branch (fun s => s.getD false)
            (pushAll (h true).reverse (TM2.Stmt.goto fun _ => true))
            (pushAll (h false).reverse (TM2.Stmt.goto fun _ => true)))
          TM2.Stmt.halt)
    else
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (2 : Fin 3) (fun s => s.getD false) (TM2.Stmt.goto fun _ => false))
          (pushAll s.reverse (TM2.Stmt.goto fun _ => true)))

/-- Read phase: `xs.length + 1` steps move the input to the scratch stack and write `s`. -/
theorem hom_phaseA (h : Bool → List Bool) (s xs tmp : List Bool) (v : Option Bool) :
    (flip bind (homTM h s).step)^[xs.length + 1]
      (some ⟨some false, v, stk3 xs [] tmp⟩) =
    some ⟨some true, none, stk3 [] s (xs.reverse ++ tmp)⟩ := by
  induction xs generalizing tmp v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    show some (TM2.stepAux (pushAll s.reverse (TM2.Stmt.goto fun _ => true)) none
      (Function.update (stk3 [] [] tmp) 0 [])) = _
    rw [stepAux_pushAll]
    simp only [TM2.stepAux]
    congr 2; funext k; fin_cases k <;> simp [stk3, Function.update]
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind (homTM h s).step (some ⟨some false, v, stk3 (b :: bs) [] tmp⟩) =
        some ⟨some false, some b, stk3 bs [] (b :: tmp)⟩ := by
      change some (TM2.stepAux ((homTM h s).m false) v (stk3 (b :: bs) [] tmp)) = _
      simp only [homTM, Bool.false_eq_true, ↓reduceIte, TM2.stepAux]
      simp [stk3]
      congr 2; funext k; fin_cases k <;> rfl
    rw [hstep, ih]
    simp

/-- Write phase: `tmp.length + 1` steps pop the scratch stack, writing each image, then halt. -/
theorem hom_phaseB (h : Bool → List Bool) (s tmp out : List Bool) (v : Option Bool) :
    (flip bind (homTM h s).step)^[tmp.length + 1]
      (some ⟨some true, v, stk3 [] out tmp⟩) =
    some ⟨none, none, stk3 [] (tmp.reverse.flatMap h ++ out) []⟩ := by
  induction tmp generalizing out v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux ((homTM h s).m true) v (stk3 [] out [])) = _
    simp only [homTM, ↓reduceIte, TM2.stepAux]
    simp [stk3]
    congr 2; funext k; fin_cases k <;> rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind (homTM h s).step (some ⟨some true, v, stk3 [] out (b :: bs)⟩) =
        some ⟨some true, some b, stk3 [] (h b ++ out) bs⟩ := by
      cases b
      · show some (TM2.stepAux (pushAll (h false).reverse (TM2.Stmt.goto fun _ => true)) (some false)
          (Function.update (stk3 [] out (false :: bs)) 2 bs)) = _
        rw [stepAux_pushAll]
        simp only [TM2.stepAux]
        congr 2; funext k; fin_cases k <;> simp [stk3, Function.update]
      · show some (TM2.stepAux (pushAll (h true).reverse (TM2.Stmt.goto fun _ => true)) (some true)
          (Function.update (stk3 [] out (true :: bs)) 2 bs)) = _
        rw [stepAux_pushAll]
        simp only [TM2.stepAux]
        congr 2; funext k; fin_cases k <;> simp [stk3, Function.update]
    rw [hstep, ih]
    simp

theorem hom_run (h : Bool → List Bool) (s x : List Bool) :
    (flip bind (homTM h s).step)^[2 * x.length + 2] (some (initList (homTM h s) x)) =
    some (haltList (homTM h s) (x.flatMap h ++ s)) := by
  have hinit : initList (homTM h s) x = ⟨some false, none, stk3 x [] []⟩ := by
    simp only [initList]
    congr 1
    funext (k : Fin 3); fin_cases k <;> rfl
  have hhalt : haltList (homTM h s) (x.flatMap h ++ s) =
      ⟨none, none, stk3 [] (x.reverse.reverse.flatMap h ++ s) []⟩ := by
    simp only [haltList, List.reverse_reverse]
    congr 1
    funext (k : Fin 3); fin_cases k <;> rfl
  have hsplit : 2 * x.length + 2 = (x.reverse.length + 1) + (x.length + 1) := by
    rw [List.length_reverse]; omega
  rw [hinit, hhalt, hsplit, Function.iterate_add_apply, hom_phaseA, List.append_nil]
  exact hom_phaseB h s x.reverse s none

theorem list_map_id' (l : List Bool) : l.map (Equiv.refl Bool).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- **The homomorphism-plus-suffix writer**, budget form: `x ↦ x.flatMap h ++ s` within
`2 * |x| + 2` steps, for every `h` and `s`. -/
theorem computableWithin_homSuffix (h : Bool → List Bool) (s : List Bool) :
    ComputableWithin (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x => x.flatMap h ++ s) (fun x => 2 * x.length + 2) := by
  refine ⟨⟨homTM h s, Equiv.refl Bool, Equiv.refl Bool⟩, fun x => ?_⟩
  refine ⟨⟨⟨2 * x.length + 2, ?_⟩, le_refl _⟩⟩
  have h1 : x.map (Equiv.refl Bool).invFun = x := list_map_id' _
  have h2 : (x.flatMap h ++ s).map (Equiv.refl Bool).invFun = x.flatMap h ++ s := list_map_id' _
  refine (congrArg (fun y : List Bool =>
    (flip bind (homTM h s).step)^[2 * x.length + 2] (some (initList (homTM h s) y))) h1).trans ?_
  exact (hom_run h s x).trans (congrArg (fun y : List Bool => some (haltList (homTM h s) y)) h2.symm)

/-- The same writer in the hub's poly-time form, polynomial `2 X + 2`. -/
theorem computableInPolyTime_homSuffix (h : Bool → List Bool) (s : List Bool) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x => x.flatMap h ++ s) := by
  refine ⟨{ tm := homTM h s, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2, outputsFun := ?_ }⟩
  intro x
  refine ⟨⟨2 * x.length + 2, ?_⟩, ?_⟩
  · have e1 := list_map_id' x
    have e2 := list_map_id' (x.flatMap h ++ s)
    refine (congrArg (fun l : List Bool =>
      (flip bind (homTM h s).step)^[2 * x.length + 2] (some (initList (homTM h s) l))) e1).trans ?_
    exact (hom_run h s x).trans
      (congrArg (fun l : List Bool => some (haltList (homTM h s) l)) e2.symm)
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-! ### (2) The `encodeList` writer for every element code on bit elements -/

theorem encodeList_eq_flatMap (e : Bool → List Bool) (x : List Bool) :
    encodeList e x = x.flatMap (fun b => true :: e b) ++ [false] := rfl

/-- **The `encodeList` writer**, for EVERY element code `e : Bool → List Bool`: hub poly-time,
`2 * |x| + 2` steps. -/
theorem computableInPolyTime_encodeList (e : Bool → List Bool) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) (encodeList e) :=
  computableInPolyTime_homSuffix (fun b => true :: e b) [false]

theorem computableWithin_encodeList (e : Bool → List Bool) :
    ComputableWithin (fun x : List Bool => x) (fun x : List Bool => x) (encodeList e)
      (fun x => 2 * x.length + 2) :=
  computableWithin_homSuffix (fun b => true :: e b) [false]

/-- EmitList's break case, the two-bit code `fun b => [b, b]`, is now covered. -/
theorem computableInPolyTime_encodeList_twoBit :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (encodeList (fun b : Bool => [b, b])) :=
  computableInPolyTime_encodeList _

/-! ### Break: a per-element map on `List Bool` elements is not a code homomorphism -/

/-- The element code for bit-string elements: `encodeList (fun b => [b])`. -/
def encB (bs : List Bool) : List Bool := encodeList (fun b : Bool => [b]) bs

/-- **Break.** "Reverse each element", read on the `encodeList encB` code, is not
`code ↦ code.flatMap h ++ s` for any `h`, `s`: the lists `[]`, `[[]]`, `[[true]]` force `h` to be
the identity and `s = []`, and then `[[true, false]]` contradicts it. So the per-element
combinator (O-ETM-4 (c)'s rest) is still needed for `List Bool` elements. -/
theorem reverseEach_not_hom :
    ¬ ∃ (h : Bool → List Bool) (s : List Bool), ∀ l : List (List Bool),
      encodeList encB (l.map List.reverse) = (encodeList encB l).flatMap h ++ s := by
  rintro ⟨h, s, hh⟩
  have h0 := hh []
  have h1 := hh [[]]
  have h2 := hh [[true]]
  have h3 := hh [[true, false]]
  simp only [encodeList, encB, List.map_nil, List.map_cons, List.reverse_nil, List.reverse_cons,
    List.flatMap_nil, List.flatMap_cons, List.nil_append, List.cons_append,
    List.append_nil] at h0 h1 h2 h3
  have hl0 := congrArg List.length h0
  have hl1 := congrArg List.length h1
  have hl2 := congrArg List.length h2
  simp only [List.length_append, List.length_cons, List.length_nil] at hl0 hl1 hl2
  have ht : (h true).length = 1 := by omega
  have hf : (h false).length = 1 := by omega
  have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hs
  obtain ⟨t, ht'⟩ := List.length_eq_one_iff.1 ht
  obtain ⟨f, hf'⟩ := List.length_eq_one_iff.1 hf
  -- now `h true = [t]`, `h false = [f]`; `[]` gives `f = false`, `[[]]` gives `t = true`, and
  -- `[[true, false]]` then asks (simp closes it from the three equations) `[true, true, false, true, true, false, false]` to equal
  -- `[true, true, true, true, false, false, false]`
  simp [ht', hf'] at h0 h1 h3

end VETM.HomList

#print axioms VETM.HomList.stepAux_pushAll
#print axioms VETM.HomList.hom_run
#print axioms VETM.HomList.computableWithin_homSuffix
#print axioms VETM.HomList.computableInPolyTime_homSuffix
#print axioms VETM.HomList.computableInPolyTime_encodeList
#print axioms VETM.HomList.computableWithin_encodeList
#print axioms VETM.HomList.computableInPolyTime_encodeList_twoBit
#print axioms VETM.HomList.reverseEach_not_hom

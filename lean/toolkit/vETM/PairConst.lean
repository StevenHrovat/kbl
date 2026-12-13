import Mathlib

/-!
# VETM.PairConst: a pair writer for a fixed witness, `x ↦ (x, w₀)` into the hub's pair code

Built in council session hunt/2026-12-13-1053 (run-1052, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
kbl docs/GAPS.md Q-vetm-006, progress note of pnp/2026-12-13-0822 (vETM/SndPair.lean): "The
injecting-side rest of pnp/2026-12-13-0725 is answered for the empty witness; still open: injecting
a computed nonempty witness (a pair writer)". SndPair's `computableInPolyTime_inj` writes only
`(x, [])`. This file writes a FIXED, possibly nonempty witness `w₀` beside `x`.

English first: (1) for every fixed bit list `w₀`, one three-stack machine `pcTM w₀` reads `x` and
halts with `encodePair (x, w₀)` on its output stack in exactly `2 * |x| + 2` steps, the same count as
SndPair's injection for every `w₀`: the `|w₀|` `inr` letters are written by ONE step (a TM2 step runs
a whole statement, and the statement for "end of input" pushes all of them, `stepAux_pushAll`). So
`fun x => (x, w₀)` is in the hub's `ComputableInPolyTime (fun x => x) encodePair` with the polynomial
`2 X + 2` (`computableInPolyTime_pairConst`). (2) Used with CompAlpha's
`computableInPolyTime_comp_alpha` (entered as a hypothesis word for word; toolkit files do not
import each other): a language with a hub verifier `R` and ONE witness `w₀` that works for every
input (`x ∈ L ↔ (x, w₀) ∈ R`) is in the hub's `P` (`P_of_const_witness`), which generalises
SndPair's `P_of_NP_zero_bound` (the case `w₀ = []`).

Break attempts: the writer is injective but not onto (`pairConst_not_surjective`); the machine's
program depends on `w₀` (its one long statement has `|w₀|` pushes), so this is one machine PER
witness, not one machine that computes the witness from `x`: a witness that depends on `x` is NOT
covered (`const_witness_needed`: a relation where every `x` has a witness but no single one works).
Still open (Q-vetm-006): injecting a COMPUTED witness `x ↦ (x, g x)` (needs the
sub-machine-on-the-head-of-a-stack combinator, O-ETM-4 (c)), and the general `encodeList`
writer/parser.

`encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P` below are the hub's definitions
(PEqualNP.Library, Defs/Base.lean, bodies byte for byte, as in vETM/SndPair.lean), in a local
namespace so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded machines
that chain with step counts adding. COUNT reading [R]: `|x| + 1` ticks read (the last one writes
all of `w₀`), then `|x| + 1` ticks pour.
-/

namespace VETM.PairConst
open Turing

abbrev Sym := Bool ⊕ Bool

/-- The hub's pair code over `Bool ⊕ Bool` (PEqualNP.Library.encodePair, body byte for byte). -/
def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-! ### (1) The writer `x ↦ (x, w₀)` -/

def IΓ : Fin 3 → Type
  | 0 => Bool
  | 1 => Sym
  | 2 => Bool

instance instFintypeIΓ : ∀ k : Fin 3, Fintype (IΓ k)
  | 0 => (inferInstance : Fintype Bool)
  | 1 => (inferInstance : Fintype Sym)
  | 2 => (inferInstance : Fintype Bool)

/-- One statement that pushes every letter of `l` (first letter first) onto the output stack. -/
def pushAll : List Sym → TM2.Stmt IΓ Bool (Option Bool) → TM2.Stmt IΓ Bool (Option Bool)
  | [], q => q
  | a :: l, q => TM2.Stmt.push (1 : Fin 3) (fun _ => (a : IΓ 1)) (pushAll l q)

theorem stepAux_pushAll (l : List Sym) (q : TM2.Stmt IΓ Bool (Option Bool)) (v : Option Bool)
    (S : ∀ k : Fin 3, List (IΓ k)) :
    TM2.stepAux (pushAll l q) v S =
      TM2.stepAux q v (Function.update S 1 (List.append l.reverse (S 1))) := by
  induction l generalizing S with
  | nil =>
    show TM2.stepAux q v S = TM2.stepAux q v (Function.update S 1 (S 1))
    rw [Function.update_eq_self]
  | cons a l ih =>
    simp only [pushAll, TM2.stepAux]
    rw [ih, Function.update_idem, Function.update_self]
    have h : (l.reverse ++ [a]).append (S 1) = l.reverse.append (a :: S 1) :=
      List.append_assoc (α := Sym) l.reverse [a] (S 1)
    simp only [List.reverse_cons]
    exact congrArg (fun t : List (IΓ 1) => TM2.stepAux q v (Function.update S 1 t)) h.symm

def pcTM (w₀ : List Bool) : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := IΓ
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := fun l => match l with
    | false =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o : Option Bool))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (2 : Fin 3) (fun s => s.getD false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => false)))
          (pushAll (w₀.map Sum.inr).reverse
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true))))
    | true =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option Bool))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => (Sum.inl (s.getD false) : Sym))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true)))
          TM2.Stmt.halt)

def ik (a : List Bool) (b : List Sym) (c : List Bool) : ∀ k : Fin 3, List (IΓ k)
  | 0 => a
  | 1 => b
  | 2 => c

macro "istep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

def ic (w₀ : List Bool) (l : Option Bool) (v : Option Bool) (a : List Bool) (b : List Sym)
    (c : List Bool) : (pcTM w₀).Cfg :=
  ⟨l, v, ik a b c⟩

theorem iR_cons (w₀ : List Bool) (b : Bool) (r : List Bool) (out : List Sym) (tmp : List Bool)
    (v : Option Bool) :
    flip bind (pcTM w₀).step (some (ic w₀ (some false) v (b :: r) out tmp)) =
      some (ic w₀ (some false) none r out (b :: tmp)) := by istep

theorem iR_nil (w₀ : List Bool) (out : List Sym) (tmp : List Bool) (v : Option Bool) :
    flip bind (pcTM w₀).step (some (ic w₀ (some false) v [] out tmp)) =
      some (ic w₀ (some true) none [] (w₀.map Sum.inr ++ out) tmp) := by
  show some (TM2.stepAux (pushAll (w₀.map Sum.inr).reverse
      (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true))) none
      (Function.update (ik [] out tmp) 0 (ik [] out tmp 0).tail)) = _
  rw [stepAux_pushAll]
  refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_)
  funext (k : Fin 3)
  fin_cases k <;> first | rfl | (simp [Function.update]; done) | (simp [Function.update]; rfl)

theorem iP_cons (w₀ : List Bool) (b : Bool) (out : List Sym) (tmp : List Bool) (v : Option Bool) :
    flip bind (pcTM w₀).step (some (ic w₀ (some true) v [] out (b :: tmp))) =
      some (ic w₀ (some true) none [] (Sum.inl b :: out) tmp) := by istep

theorem iP_nil (w₀ : List Bool) (out : List Sym) (v : Option Bool) :
    flip bind (pcTM w₀).step (some (ic w₀ (some true) v [] out [])) =
      some (ic w₀ none none [] out []) := by istep

/-- Read phase: `x.length` steps move the bits onto the scratch stack (reversed). -/
theorem iphaseR (w₀ x : List Bool) (out : List Sym) (tmp : List Bool) :
    (flip bind (pcTM w₀).step)^[x.length] (some (ic w₀ (some false) none x out tmp)) =
    some (ic w₀ (some false) none [] out (x.reverse ++ tmp)) := by
  induction x generalizing tmp with
  | nil => simp
  | cons b x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, iR_cons, ih]
    simp

/-- Pour phase: `bs.length + 1` steps pour the scratch stack onto the output as `inl` letters. -/
theorem iphaseP (w₀ bs : List Bool) (out : List Sym) (v : Option Bool) :
    (flip bind (pcTM w₀).step)^[bs.length + 1] (some (ic w₀ (some true) v [] out bs)) =
    some (ic w₀ none none [] (bs.reverse.map Sum.inl ++ out) []) := by
  induction bs generalizing out v with
  | nil => exact iP_nil w₀ out v
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, iP_cons, ih]
    simp

theorem iinit_eq (w₀ l : List Bool) : initList (pcTM w₀) l = ic w₀ (some false) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem ihalt_eq (w₀ : List Bool) (l : List Sym) : haltList (pcTM w₀) l = ic w₀ none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run: from `x` the machine halts with `encodePair (x, w₀)` on the output stack
in exactly `2 * x.length + 2` steps, whatever `w₀` is. -/
theorem pcTM_run (w₀ x : List Bool) :
    (flip bind (pcTM w₀).step)^[2 * x.length + 2] (some (initList (pcTM w₀) x)) =
    some (haltList (pcTM w₀) (encodePair (x, w₀))) := by
  have hsplit : 2 * x.length + 2 = (x.reverse.length + 1) + (1 + x.length) := by
    simp only [List.length_reverse]; omega
  rw [hsplit, iinit_eq, ihalt_eq, Function.iterate_add_apply, Function.iterate_add_apply (m := 1),
    iphaseR, List.append_nil, Function.iterate_one, iR_nil, iphaseP]
  simp [encodePair]

/-- **The pair-writer brick.** For every fixed `w₀`, `x ↦ (x, w₀)` is poly-time from `Bool` into
the hub's pair code, by one three-stack machine in exactly `2 * |x| + 2` steps. -/
theorem computableInPolyTime_pairConst (w₀ : List Bool) :
    ComputableInPolyTime (fun x : List Bool => x) encodePair
      (fun x : List Bool => (x, w₀)) := by
  refine ⟨{ tm := pcTM w₀, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Sym,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2, outputsFun := ?_ }⟩
  intro x
  refine ⟨⟨2 * x.length + 2, ?_⟩, ?_⟩
  · have e1 := map_refl x
    have e2 := map_refl (encodePair (x, w₀))
    refine (congrArg (fun l : List Bool =>
      (flip bind (pcTM w₀).step)^[2 * x.length + 2] (some (initList (pcTM w₀) l))) e1).trans ?_
    exact (pcTM_run w₀ x).trans
      (congrArg (fun l : List Sym => some (haltList (pcTM w₀) l)) e2.symm)
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Break attempt: the writer is not onto (no pair with a second part other than `w₀` is hit). -/
theorem pairConst_not_surjective (w₀ : List Bool) :
    ¬ Function.Surjective (fun x : List Bool => (x, w₀)) := by
  intro h
  obtain ⟨x, hx⟩ := h ([], true :: w₀)
  have := congrArg (fun p : List Bool × List Bool => p.2.length) hx
  simp at this

/-! ### (2) Use over the hub's `P` -/

/-- Hub `DecidableInPolyTime` (PEqualNP.Library, body byte for byte). -/
def DecidableInPolyTime {α αΓ : Type} (ea : α → List αΓ) (S : Set α) : Prop :=
  ∃ f : α → Bool, (∀ a, a ∈ S ↔ f a = true) ∧ ComputableInPolyTime ea Computability.encodeBool f

/-- Hub `P` (body byte for byte). -/
def P : Set (Language Bool) :=
  {L | DecidableInPolyTime (fun x : List Bool => x) L}

/-- The hypothesis below is, word for word, the statement of vETM/CompAlpha.lean's
`computableInPolyTime_comp_alpha` ([Lean]+PASS there). -/
abbrev CompAlphaStmt : Prop :=
  ∀ {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
      (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ) (g : α → β) (h : β → γ),
      ComputableInPolyTime ea eb g → ComputableInPolyTime eb ec h →
        ComputableInPolyTime ea ec (h ∘ g)

/-- (2) **A fixed witness, used.** If a hub verifier `R` (decided over the pair code) has ONE
witness `w₀` that works for every input, then `L` is in the hub's `P`: write `(x, w₀)`, then run
the verifier. (`w₀ = []` is SndPair's `P_of_NP_zero_bound`.) -/
theorem P_of_const_witness (hComp : CompAlphaStmt) {L : Language Bool}
    {R : Set (List Bool × List Bool)} (hR : DecidableInPolyTime encodePair R) (w₀ : List Bool)
    (hL : ∀ x : List Bool, x ∈ L ↔ (x, w₀) ∈ R) :
    L ∈ P := by
  obtain ⟨g, hg, hc⟩ := hR
  exact ⟨g ∘ (fun x : List Bool => (x, w₀)), fun x => (hL x).trans (hg _),
    hComp (fun x : List Bool => x) encodePair Computability.encodeBool
      (fun x : List Bool => (x, w₀)) g (computableInPolyTime_pairConst w₀) hc⟩

/-- Break attempt for (2): one witness per input is not one witness for all inputs. In
`{(x, w) | w = x}` every `x` has a witness (itself), yet no single `w₀` works for both `[]` and
`[true]`, so (2) does not apply and a COMPUTED witness writer would be needed. -/
theorem const_witness_needed :
    (∀ x : List Bool, ∃ w : List Bool, (x, w) ∈ {p : List Bool × List Bool | p.2 = p.1}) ∧
      ¬ ∃ w₀ : List Bool, ∀ x : List Bool, (x, w₀) ∈ {p : List Bool × List Bool | p.2 = p.1} := by
  refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
  rintro ⟨w₀, h⟩
  have h1 : w₀ = [] := h []
  have h2 : w₀ = [true] := h [true]
  rw [h1] at h2
  simp at h2

end VETM.PairConst

#print axioms VETM.PairConst.stepAux_pushAll
#print axioms VETM.PairConst.pcTM_run
#print axioms VETM.PairConst.computableInPolyTime_pairConst
#print axioms VETM.PairConst.pairConst_not_surjective
#print axioms VETM.PairConst.P_of_const_witness
#print axioms VETM.PairConst.const_witness_needed

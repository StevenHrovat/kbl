import Mathlib

/-!
# VETM.FstPair: the `Bool ⊕ Bool` to `Bool` projection (a non-bijective letter change), and P ⊆ NP

Built in council session pnp/2026-12-13-0725 (run-0725, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
vETM/CompAlpha.lean (hunt/2026-12-13-0708) names as its open rest "a non-bijective letter change
(e.g. `Sum.inl` on one side of a fixed machine)"; toolkit README 2d open step (5), "the `Bool ⊕ Bool`
NP-side bridge: not built"; pnp desk state {Q-deskpnp-006} "no NP-side brick"; gap Q-vetm-006
(docs/HOWTO-VETM.md item 6, "`Bool ⊕ Bool` alphabet for NP-side bricks"). The hub's `NP` asks for a
verifier decided over `encodePair` (alphabet `Bool ⊕ Bool`), while `P` decides over `Bool`; before
this file no vETM machine went from the pair alphabet back to `Bool`.

English first: a three-stack machine reads `encodePair (x, w)` (the `inl` letters of `x`, then the
`inr` letters of `w`), keeps the `inl` letters on a scratch stack, throws the `inr` letters away and
pours the scratch stack onto a `Bool` output stack, in exactly `2 * x.length + w.length + 2` steps.
So `Prod.fst` is in the hub's `ComputableInPolyTime encodePair (fun x => x)` with the polynomial
`2 X + 2` (`computableInPolyTime_fst`). Composed with a `P` decider by CompAlpha's
`computableInPolyTime_comp_alpha` (entered as a hypothesis, word for word; toolkit files do not
import each other), every language in the hub's `P` is in the hub's `NP` with the zero polynomial
and the verifier `{p | p.1 ∈ L}` (`P_subset_NP_of_comp`).

Break attempt: the projection forgets `w`, so it is not a renaming along an equivalence (CompAlpha's
`computableInPolyTime_map_input` cannot give it): `fst_not_injective`. The machine must also empty
the input stack (the `inr` letters) or the halting configuration does not match `haltList`.
Not covered: whether the hub already has P ⊆ NP as an accepted row was not checked this session;
this is a toolkit brick, not a hand-in.

`encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P`, `NP` below are the hub's
definitions (PEqualNP.Library, Defs/Base.lean, bodies byte for byte), in a local namespace so the
file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded machines that chain with
step counts adding. COUNT reading [R]: `|x|` + `|w|` + 1 + (`|x|` + 1) ticks over the three phases.
-/

namespace VETM.Fst
open Turing

abbrev Sym := Bool ⊕ Bool

/-- The hub's pair code over `Bool ⊕ Bool` (PEqualNP.Library.encodePair, body byte for byte). -/
def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

def FΓ : Fin 3 → Type
  | 0 => Sym
  | 1 => Bool
  | 2 => Sym

instance instFintypeFΓ : ∀ k : Fin 3, Fintype (FΓ k)
  | 0 => (inferInstance : Fintype Sym)
  | 1 => (inferInstance : Fintype Bool)
  | 2 => (inferInstance : Fintype Sym)

def isInl : Option Sym → Bool
  | some (Sum.inl _) => true
  | _ => false

def toB : Option Sym → Bool
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b
  | none => false

def fstTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := FΓ
  Λ := Bool
  main := false
  σ := Option Sym
  initialState := none
  m := fun l => match l with
    | false =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o : Option Sym))
        (TM2.Stmt.branch (fun s => isInl s)
          (TM2.Stmt.push (2 : Fin 3) (fun s => (s.getD (Sum.inl false) : Sym))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => false)))
          (TM2.Stmt.branch (fun s => s.isSome)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => false))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true))))
    | true =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option Sym))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => toB s)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true)))
          TM2.Stmt.halt)

def fstk (a : List Sym) (b : List Bool) (c : List Sym) : ∀ k : Fin 3, List (FΓ k)
  | 0 => a
  | 1 => b
  | 2 => c

macro "fstep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

def fc (l : Option Bool) (v : Option Sym) (a : List Sym) (b : List Bool) (c : List Sym) :
    fstTM.Cfg :=
  ⟨l, v, fstk a b c⟩

theorem sR_inl (b : Bool) (r : List Sym) (out : List Bool) (tmp : List Sym) (v : Option Sym) :
    flip bind fstTM.step (some (fc (some false) v (Sum.inl b :: r) out tmp)) =
      some (fc (some false) none r out (Sum.inl b :: tmp)) := by fstep

theorem sR_inr (b : Bool) (r : List Sym) (out : List Bool) (tmp : List Sym) (v : Option Sym) :
    flip bind fstTM.step (some (fc (some false) v (Sum.inr b :: r) out tmp)) =
      some (fc (some false) none r out tmp) := by fstep

theorem sR_nil (out : List Bool) (tmp : List Sym) (v : Option Sym) :
    flip bind fstTM.step (some (fc (some false) v [] out tmp)) =
      some (fc (some true) none [] out tmp) := by fstep

theorem sP_cons (b : Bool) (out : List Bool) (tmp : List Sym) (v : Option Sym) :
    flip bind fstTM.step (some (fc (some true) v [] out (Sum.inl b :: tmp))) =
      some (fc (some true) none [] (b :: out) tmp) := by fstep

theorem sP_nil (out : List Bool) (v : Option Sym) :
    flip bind fstTM.step (some (fc (some true) v [] out [])) =
      some (fc none none [] out []) := by fstep

/-- Phase X: `x.length` steps move the `inl` letters onto the scratch stack. -/
theorem phaseX (x : List Bool) (r : List Sym) (out : List Bool) (tmp : List Sym) :
    (flip bind fstTM.step)^[x.length] (some (fc (some false) none (x.map Sum.inl ++ r) out tmp)) =
    some (fc (some false) none r out (x.reverse.map Sum.inl ++ tmp)) := by
  induction x generalizing tmp with
  | nil => simp
  | cons b x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, List.cons_append, sR_inl, ih]
    simp

/-- Phase W: `w.length` steps throw the `inr` letters away. -/
theorem phaseW (w : List Bool) (out : List Bool) (tmp : List Sym) :
    (flip bind fstTM.step)^[w.length] (some (fc (some false) none (w.map Sum.inr) out tmp)) =
    some (fc (some false) none [] out tmp) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, sR_inr, ih]

/-- Phase P: `bs.length + 1` steps pour the scratch stack onto the `Bool` output, then halt. -/
theorem phaseP (bs out : List Bool) (v : Option Sym) :
    (flip bind fstTM.step)^[bs.length + 1] (some (fc (some true) v [] out (bs.map Sum.inl))) =
    some (fc none none [] (bs.reverse ++ out) []) := by
  induction bs generalizing out v with
  | nil => exact sP_nil out v
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, sP_cons, ih]
    simp

theorem init_eq (l : List Sym) : initList fstTM l = fc (some false) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem halt_eq (l : List Bool) : haltList fstTM l = fc none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run: from `encodePair (x, w)` the machine halts with `x` on the `Bool` output stack
in exactly `2 * x.length + w.length + 2` steps. -/
theorem fstTM_run (x w : List Bool) :
    (flip bind fstTM.step)^[2 * x.length + w.length + 2]
      (some (initList fstTM (encodePair (x, w)))) =
    some (haltList fstTM x) := by
  have hsplit : 2 * x.length + w.length + 2 =
      (x.reverse.length + 1) + (1 + (w.length + x.length)) := by
    simp only [List.length_reverse]; omega
  rw [hsplit, init_eq, halt_eq, encodePair, Function.iterate_add_apply,
    Function.iterate_add_apply (m := 1), Function.iterate_add_apply (m := w.length), phaseX,
    List.append_nil, phaseW, Function.iterate_one, sR_nil, phaseP]
  simp

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- **The projection brick.** Over the hub's pair code, `Prod.fst` (keep `x`, forget `w`) is
poly-time with output over `Bool`, by one three-stack machine running in
`2 * |x| + |w| + 2 ≤ 2 * (|x| + |w|) + 2` steps. -/
theorem computableInPolyTime_fst :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (Prod.fst : List Bool × List Bool → List Bool) := by
  refine ⟨{ tm := fstTM, inputAlphabet := Equiv.refl Sym, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2, outputsFun := ?_ }⟩
  rintro ⟨x, w⟩
  have hlen : (encodePair (x, w)).length = x.length + w.length := by simp [encodePair]
  refine ⟨⟨2 * x.length + w.length + 2, ?_⟩, ?_⟩
  · have e1 := map_refl (encodePair (x, w))
    have e2 := map_refl x
    refine (congrArg (fun l : List Sym =>
      (flip bind fstTM.step)^[2 * x.length + w.length + 2] (some (initList fstTM l))) e1).trans ?_
    exact (fstTM_run x w).trans
      (congrArg (fun l : List Bool => some (haltList fstTM l)) e2.symm)
  · simp only [hlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Break attempt: `Prod.fst` forgets the witness, so it is not injective and cannot come from a
renaming along an equivalence (CompAlpha's `computableInPolyTime_map_input`). -/
theorem fst_not_injective :
    ¬ Function.Injective (Prod.fst : List Bool × List Bool → List Bool) := by
  intro h
  have := h (a₁ := ([], [true])) (a₂ := ([], [false])) rfl
  simp at this

/-! ### The NP-side use: P ⊆ NP over the hub's definitions -/

/-- Hub `DecidableInPolyTime` (PEqualNP.Library, body byte for byte). -/
def DecidableInPolyTime {α αΓ : Type} (ea : α → List αΓ) (S : Set α) : Prop :=
  ∃ f : α → Bool, (∀ a, a ∈ S ↔ f a = true) ∧ ComputableInPolyTime ea Computability.encodeBool f

/-- Hub `P` (body byte for byte). -/
def P : Set (Language Bool) :=
  {L | DecidableInPolyTime (fun x : List Bool => x) L}

/-- Hub `NP`, by verifiers (body byte for byte). -/
def NP : Set (Language Bool) :=
  {L | ∃ (R : Set (List Bool × List Bool)) (p : Polynomial ℕ),
    DecidableInPolyTime encodePair R ∧
      ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ (x, w) ∈ R}

/-- **P ⊆ NP**, over the hub's definitions. The hypothesis is, word for word, the statement of
vETM/CompAlpha.lean's `computableInPolyTime_comp_alpha` ([Lean]+PASS there). The verifier is
`{p | p.1 ∈ L}` with the zero polynomial; it is decided over `encodePair` by the projection brick
followed by the `P` decider. -/
theorem P_subset_NP_of_comp
    (hComp : ∀ {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
      (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ) (g : α → β) (h : β → γ),
      ComputableInPolyTime ea eb g → ComputableInPolyTime eb ec h →
        ComputableInPolyTime ea ec (h ∘ g)) :
    P ⊆ NP := by
  rintro L ⟨f, hf, hc⟩
  refine ⟨{p | p.1 ∈ L}, 0, ⟨f ∘ Prod.fst, fun a => hf a.1,
    hComp encodePair (fun x : List Bool => x) Computability.encodeBool Prod.fst f
      computableInPolyTime_fst hc⟩, fun x => ⟨fun hx => ⟨[], by simp, hx⟩, ?_⟩⟩
  rintro ⟨w, _, hw⟩
  exact hw

end VETM.Fst

#print axioms VETM.Fst.fstTM_run
#print axioms VETM.Fst.computableInPolyTime_fst
#print axioms VETM.Fst.fst_not_injective
#print axioms VETM.Fst.P_subset_NP_of_comp

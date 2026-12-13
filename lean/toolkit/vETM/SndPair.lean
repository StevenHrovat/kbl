import Mathlib

/-!
# VETM.SndPair: the injecting side of the pair code (`Bool` into `Bool ⊕ Bool`, and `Prod.snd`)

Built in council session pnp/2026-12-13-0822 (run-0820, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
vETM/FstPair.lean (pnp/2026-12-13-0725) and kbl docs/GAPS.md Q-vetm-006 name as an open rest
"the injecting side (a verifier that reads `w`)". FstPair goes from the hub's pair code back to
`Bool` and keeps `x`; no vETM machine yet went from `Bool` INTO the pair alphabet, or kept `w`.

English first: (1) a three-stack machine reads a bit list `x` and writes `encodePair (x, [])`
(each bit as an `inl` letter) in exactly `2 * |x| + 2` steps, so `fun x => (x, [])` is in the hub's
`ComputableInPolyTime (fun x => x) encodePair` with the polynomial `2 X + 2`
(`computableInPolyTime_inj`); (2) a three-stack machine reads `encodePair (x, w)`, throws the `inl`
letters away and keeps the `inr` letters, halting with `w` on a `Bool` output stack in exactly
`|x| + 2 * |w| + 2` steps (`computableInPolyTime_snd`, polynomial `2 X + 2`): a stage that reads `w`.
Used with CompAlpha's `computableInPolyTime_comp_alpha` (entered as a hypothesis word for word;
toolkit files do not import each other): (3) a verifier over the pair code that reads only `w`,
built from a `P` decider (`decidable_snd_of_P`), and (4) the converse direction of FstPair's
`P_subset_NP_of_comp`: a language with a hub-`NP` verifier whose witness bound polynomial is `0` is
in the hub's `P`, by feeding `(x, [])` to the verifier (`P_of_NP_zero_bound`).

Break attempts: `fun x => (x, [])` is injective but not onto (`inj_not_surjective`), so it is not a
renaming along an equivalence either (CompAlpha's `computableInPolyTime_map_output` cannot give
it); `Prod.snd` forgets `x` (`snd_not_injective`); and (4) needs the bound to be `0` at the actual
lengths: for a nonzero bound the step `w = []` fails (`zero_bound_needed`, a one-line witness).
Not covered: a verifier that reads `x` and `w` together beyond these two stages (that is any
`DecidableInPolyTime encodePair R`, no brick needed); the sub-machine-on-the-head-of-a-stack
combinator (O-ETM-4 (c)) and the general `encodeList` writer/parser stay open.

`encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P`, `NP` below are the hub's
definitions (PEqualNP.Library, Defs/Base.lean, bodies byte for byte, as in vETM/FstPair.lean), in a
local namespace so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded
machines that chain with step counts adding. COUNT reading [R]: inj `|x| + 1` then `|x| + 1` ticks;
snd `|x| + |w| + 1` then `|w| + 1` ticks.
-/

namespace VETM.Snd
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

/-! ### (1) The injection `x ↦ (x, [])` into the pair code -/

def IΓ : Fin 3 → Type
  | 0 => Bool
  | 1 => Sym
  | 2 => Bool

instance instFintypeIΓ : ∀ k : Fin 3, Fintype (IΓ k)
  | 0 => (inferInstance : Fintype Bool)
  | 1 => (inferInstance : Fintype Sym)
  | 2 => (inferInstance : Fintype Bool)

def injTM : FinTM2 where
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
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true)))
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

def ic (l : Option Bool) (v : Option Bool) (a : List Bool) (b : List Sym) (c : List Bool) :
    injTM.Cfg :=
  ⟨l, v, ik a b c⟩

theorem iR_cons (b : Bool) (r : List Bool) (out : List Sym) (tmp : List Bool) (v : Option Bool) :
    flip bind injTM.step (some (ic (some false) v (b :: r) out tmp)) =
      some (ic (some false) none r out (b :: tmp)) := by istep

theorem iR_nil (out : List Sym) (tmp : List Bool) (v : Option Bool) :
    flip bind injTM.step (some (ic (some false) v [] out tmp)) =
      some (ic (some true) none [] out tmp) := by istep

theorem iP_cons (b : Bool) (out : List Sym) (tmp : List Bool) (v : Option Bool) :
    flip bind injTM.step (some (ic (some true) v [] out (b :: tmp))) =
      some (ic (some true) none [] (Sum.inl b :: out) tmp) := by istep

theorem iP_nil (out : List Sym) (v : Option Bool) :
    flip bind injTM.step (some (ic (some true) v [] out [])) =
      some (ic none none [] out []) := by istep

/-- Read phase: `x.length` steps move the bits onto the scratch stack (reversed). -/
theorem iphaseR (x : List Bool) (out : List Sym) (tmp : List Bool) :
    (flip bind injTM.step)^[x.length] (some (ic (some false) none x out tmp)) =
    some (ic (some false) none [] out (x.reverse ++ tmp)) := by
  induction x generalizing tmp with
  | nil => simp
  | cons b x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, iR_cons, ih]
    simp

/-- Pour phase: `bs.length + 1` steps pour the scratch stack onto the output as `inl` letters. -/
theorem iphaseP (bs : List Bool) (out : List Sym) (v : Option Bool) :
    (flip bind injTM.step)^[bs.length + 1] (some (ic (some true) v [] out bs)) =
    some (ic none none [] (bs.reverse.map Sum.inl ++ out) []) := by
  induction bs generalizing out v with
  | nil => exact iP_nil out v
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, iP_cons, ih]
    simp

theorem iinit_eq (l : List Bool) : initList injTM l = ic (some false) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem ihalt_eq (l : List Sym) : haltList injTM l = ic none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run: from `x` the machine halts with `encodePair (x, [])` on the output stack
in exactly `2 * x.length + 2` steps. -/
theorem injTM_run (x : List Bool) :
    (flip bind injTM.step)^[2 * x.length + 2] (some (initList injTM x)) =
    some (haltList injTM (encodePair (x, []))) := by
  have hsplit : 2 * x.length + 2 = (x.reverse.length + 1) + (1 + x.length) := by
    simp only [List.length_reverse]; omega
  rw [hsplit, iinit_eq, ihalt_eq, Function.iterate_add_apply, Function.iterate_add_apply (m := 1),
    iphaseR, List.append_nil, Function.iterate_one, iR_nil, iphaseP]
  simp [encodePair]

/-- **The injection brick.** `x ↦ (x, [])` is poly-time from `Bool` into the hub's pair code,
by one three-stack machine in exactly `2 * |x| + 2` steps. -/
theorem computableInPolyTime_inj :
    ComputableInPolyTime (fun x : List Bool => x) encodePair
      (fun x : List Bool => (x, ([] : List Bool))) := by
  refine ⟨{ tm := injTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Sym,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2, outputsFun := ?_ }⟩
  intro x
  refine ⟨⟨2 * x.length + 2, ?_⟩, ?_⟩
  · have e1 := map_refl x
    have e2 := map_refl (encodePair (x, []))
    refine (congrArg (fun l : List Bool =>
      (flip bind injTM.step)^[2 * x.length + 2] (some (initList injTM l))) e1).trans ?_
    exact (injTM_run x).trans
      (congrArg (fun l : List Sym => some (haltList injTM l)) e2.symm)
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Break attempt: the injection is not onto (no `(x, w)` with `w ≠ []` is hit), so it is not a
renaming along an equivalence. -/
theorem inj_not_surjective :
    ¬ Function.Surjective (fun x : List Bool => (x, ([] : List Bool))) := by
  intro h
  obtain ⟨x, hx⟩ := h ([], [true])
  simp at hx

/-! ### (2) The second projection `Prod.snd`: a stage that reads `w` -/

def SΓ : Fin 3 → Type
  | 0 => Sym
  | 1 => Bool
  | 2 => Bool

instance instFintypeSΓ : ∀ k : Fin 3, Fintype (SΓ k)
  | 0 => (inferInstance : Fintype Sym)
  | 1 => (inferInstance : Fintype Bool)
  | 2 => (inferInstance : Fintype Bool)

def isInr : Option Sym → Bool
  | some (Sum.inr _) => true
  | _ => false

def toB : Option Sym → Bool
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b
  | none => false

def sndTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := SΓ
  Λ := Bool
  main := false
  σ := Option Sym
  initialState := none
  m := fun l => match l with
    | false =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o : Option Sym))
        (TM2.Stmt.branch (fun s => isInr s)
          (TM2.Stmt.push (2 : Fin 3) (fun s => toB s)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => false)))
          (TM2.Stmt.branch (fun s => s.isSome)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => false))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true))))
    | true =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => ((Option.map Sum.inr o : Option Sym)))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => toB s)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true)))
          TM2.Stmt.halt)

def sk (a : List Sym) (b : List Bool) (c : List Bool) : ∀ k : Fin 3, List (SΓ k)
  | 0 => a
  | 1 => b
  | 2 => c

macro "sstep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

def sc (l : Option Bool) (v : Option Sym) (a : List Sym) (b : List Bool) (c : List Bool) :
    sndTM.Cfg :=
  ⟨l, v, sk a b c⟩

theorem sR_inl (b : Bool) (r : List Sym) (out tmp : List Bool) (v : Option Sym) :
    flip bind sndTM.step (some (sc (some false) v (Sum.inl b :: r) out tmp)) =
      some (sc (some false) none r out tmp) := by sstep

theorem sR_inr (b : Bool) (r : List Sym) (out tmp : List Bool) (v : Option Sym) :
    flip bind sndTM.step (some (sc (some false) v (Sum.inr b :: r) out tmp)) =
      some (sc (some false) none r out (b :: tmp)) := by sstep

theorem sR_nil (out tmp : List Bool) (v : Option Sym) :
    flip bind sndTM.step (some (sc (some false) v [] out tmp)) =
      some (sc (some true) none [] out tmp) := by sstep

theorem sP_cons (b : Bool) (out tmp : List Bool) (v : Option Sym) :
    flip bind sndTM.step (some (sc (some true) v [] out (b :: tmp))) =
      some (sc (some true) none [] (b :: out) tmp) := by sstep

theorem sP_nil (out : List Bool) (v : Option Sym) :
    flip bind sndTM.step (some (sc (some true) v [] out [])) =
      some (sc none none [] out []) := by sstep

/-- Phase X: `x.length` steps throw the `inl` letters away. -/
theorem sphaseX (x : List Bool) (r : List Sym) (out tmp : List Bool) :
    (flip bind sndTM.step)^[x.length] (some (sc (some false) none (x.map Sum.inl ++ r) out tmp)) =
    some (sc (some false) none r out tmp) := by
  induction x with
  | nil => simp
  | cons b x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, List.cons_append, sR_inl, ih]

/-- Phase W: `w.length` steps move the `inr` letters onto the scratch stack (as bits, reversed). -/
theorem sphaseW (w : List Bool) (out tmp : List Bool) :
    (flip bind sndTM.step)^[w.length] (some (sc (some false) none (w.map Sum.inr) out tmp)) =
    some (sc (some false) none [] out (w.reverse ++ tmp)) := by
  induction w generalizing tmp with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, sR_inr, ih]
    simp

/-- Phase P: `bs.length + 1` steps pour the scratch stack onto the output, then halt. -/
theorem sphaseP (bs out : List Bool) (v : Option Sym) :
    (flip bind sndTM.step)^[bs.length + 1] (some (sc (some true) v [] out bs)) =
    some (sc none none [] (bs.reverse ++ out) []) := by
  induction bs generalizing out v with
  | nil => exact sP_nil out v
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sP_cons, ih]
    simp

theorem sinit_eq (l : List Sym) : initList sndTM l = sc (some false) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem shalt_eq (l : List Bool) : haltList sndTM l = sc none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run: from `encodePair (x, w)` the machine halts with `w` on the `Bool` output stack
in exactly `x.length + 2 * w.length + 2` steps. -/
theorem sndTM_run (x w : List Bool) :
    (flip bind sndTM.step)^[x.length + 2 * w.length + 2]
      (some (initList sndTM (encodePair (x, w)))) =
    some (haltList sndTM w) := by
  have hsplit : x.length + 2 * w.length + 2 =
      (w.reverse.length + 1) + (1 + (w.length + x.length)) := by
    simp only [List.length_reverse]; omega
  rw [hsplit, sinit_eq, shalt_eq, encodePair, Function.iterate_add_apply,
    Function.iterate_add_apply (m := 1), Function.iterate_add_apply (m := w.length), sphaseX,
    sphaseW, List.append_nil, Function.iterate_one, sR_nil, sphaseP]
  simp

/-- **The second-projection brick.** Over the hub's pair code, `Prod.snd` (keep `w`, forget `x`)
is poly-time with output over `Bool`, by one three-stack machine in
`|x| + 2 * |w| + 2 ≤ 2 * (|x| + |w|) + 2` steps. -/
theorem computableInPolyTime_snd :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (Prod.snd : List Bool × List Bool → List Bool) := by
  refine ⟨{ tm := sndTM, inputAlphabet := Equiv.refl Sym, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2, outputsFun := ?_ }⟩
  rintro ⟨x, w⟩
  have hlen : (encodePair (x, w)).length = x.length + w.length := by simp [encodePair]
  refine ⟨⟨x.length + 2 * w.length + 2, ?_⟩, ?_⟩
  · have e1 := map_refl (encodePair (x, w))
    have e2 := map_refl w
    refine (congrArg (fun l : List Sym =>
      (flip bind sndTM.step)^[x.length + 2 * w.length + 2] (some (initList sndTM l))) e1).trans ?_
    exact (sndTM_run x w).trans
      (congrArg (fun l : List Bool => some (haltList sndTM l)) e2.symm)
  · simp only [hlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Break attempt: `Prod.snd` forgets `x`, so it is not injective. -/
theorem snd_not_injective :
    ¬ Function.Injective (Prod.snd : List Bool × List Bool → List Bool) := by
  intro h
  have := h (a₁ := ([true], [])) (a₂ := ([false], [])) rfl
  simp at this

/-! ### (3), (4) Uses over the hub's `P` and `NP` -/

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

/-- The hypothesis below is, word for word, the statement of vETM/CompAlpha.lean's
`computableInPolyTime_comp_alpha` ([Lean]+PASS there). -/
abbrev CompAlphaStmt : Prop :=
  ∀ {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
      (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ) (g : α → β) (h : β → γ),
      ComputableInPolyTime ea eb g → ComputableInPolyTime eb ec h →
        ComputableInPolyTime ea ec (h ∘ g)

/-- (3) **A verifier that reads `w`.** For any `L` in the hub's `P`, the relation
`{(x, w) | w ∈ L}` is decided in poly-time over the pair code: the `Prod.snd` stage, then the
`P` decider. -/
theorem decidable_snd_of_P (hComp : CompAlphaStmt) {L : Language Bool} (hL : L ∈ P) :
    DecidableInPolyTime encodePair {p : List Bool × List Bool | p.2 ∈ L} := by
  obtain ⟨f, hf, hc⟩ := hL
  exact ⟨f ∘ Prod.snd, fun a => hf a.2,
    hComp encodePair (fun x : List Bool => x) Computability.encodeBool Prod.snd f
      computableInPolyTime_snd hc⟩

/-- (4) **The injecting side, used.** If `L` has a hub-`NP` verifier `R` whose witness bound
polynomial is `0`, then `L` is in the hub's `P`: decide `(x, [])` with the verifier, after the
injection stage. (The converse of FstPair's `P_subset_NP_of_comp`, which uses the bound `0`.) -/
theorem P_of_NP_zero_bound (hComp : CompAlphaStmt) {L : Language Bool}
    {R : Set (List Bool × List Bool)} (hR : DecidableInPolyTime encodePair R)
    (hL : ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ (0 : Polynomial ℕ).eval x.length ∧
      (x, w) ∈ R) :
    L ∈ P := by
  obtain ⟨g, hg, hc⟩ := hR
  refine ⟨g ∘ (fun x : List Bool => (x, ([] : List Bool))), fun x => ?_,
    hComp (fun x : List Bool => x) encodePair Computability.encodeBool
      (fun x : List Bool => (x, ([] : List Bool))) g computableInPolyTime_inj hc⟩
  refine (hL x).trans ?_
  rw [Function.comp_apply, ← hg]
  constructor
  · rintro ⟨w, hw, hxw⟩
    simp only [Polynomial.eval_zero, Nat.le_zero, List.length_eq_zero_iff] at hw
    subst hw; exact hxw
  · intro h; exact ⟨[], by simp, h⟩

/-- Break attempt for (4): with a nonzero bound the step `w = []` fails; e.g. the relation
`{(x, w) | w = [true]}` has a length-1 witness for every `x` but `(x, [])` is not in it. -/
theorem zero_bound_needed :
    ∃ (R : Set (List Bool × List Bool)) (x : List Bool),
      (∃ w : List Bool, w.length ≤ (1 : Polynomial ℕ).eval x.length ∧ (x, w) ∈ R) ∧
        (x, ([] : List Bool)) ∉ R :=
  ⟨{p | p.2 = [true]}, [], ⟨[true], by simp, rfl⟩, by simp⟩

end VETM.Snd

#print axioms VETM.Snd.injTM_run
#print axioms VETM.Snd.computableInPolyTime_inj
#print axioms VETM.Snd.inj_not_surjective
#print axioms VETM.Snd.sndTM_run
#print axioms VETM.Snd.computableInPolyTime_snd
#print axioms VETM.Snd.snd_not_injective
#print axioms VETM.Snd.decidable_snd_of_P
#print axioms VETM.Snd.P_of_NP_zero_bound
#print axioms VETM.Snd.zero_bound_needed

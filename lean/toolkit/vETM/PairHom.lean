import Mathlib

/-!
# VETM.PairHom: a pair writer for a COMPUTED witness, `x ↦ (x, x.flatMap h)` into the hub's pair code

Built in council session hunt/2026-12-13-1137 (run-1137, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
kbl docs/GAPS.md Q-vetm-006, progress note of hunt/2026-12-13-1053 (vETM/PairConst.lean): "still
open: injecting a witness COMPUTED from `x`, `x ↦ (x, g x)`". PairConst writes one FIXED `w₀`, and
its break `const_witness_needed` names the relation `{(x, w) | w = x}` that no fixed witness serves.

English first: (1) for every letter map `h : Bool → List Bool` (a list homomorphism), one
four-stack machine `phTM h` reads `x` and halts with `encodePair (x, x.flatMap h)` on its output
stack in exactly `3 * |x| + 3` steps: it reads `x` onto two scratch stacks, writes the `inr` image
of each letter from the last one back (all of `h b` in ONE step, `stepAux_pushAll`), then pours the
`inl` copy of `x`. So `fun x => (x, x.flatMap h)` is in the hub's
`ComputableInPolyTime (fun x => x) encodePair` with the polynomial `3 X + 3`
(`computableInPolyTime_pairHom`); `h b = [b]` gives the duplicator `x ↦ (x, x)`
(`computableInPolyTime_dup`). (2) Used with CompAlpha's `computableInPolyTime_comp_alpha` (entered
as a hypothesis word for word; toolkit files do not import each other): a language with a hub
verifier `R` and a witness `x.flatMap h` computed letter by letter is in the hub's `P`
(`P_of_hom_witness`); PairConst's own break relation `{w = x}` is served (`dup_witness_serves`).

Break attempts: the witness must be a homomorphic image: `x ↦ x.reverse` is computed but is not
`x.flatMap h` for any `h` (`reverse_not_flatMap`), so a general computed witness `x ↦ (x, g x)`
for a poly-time `g` is still NOT covered (needs the sub-machine-on-the-head-of-a-stack
combinator, O-ETM-4 (c)). The writer is not onto (`pairHom_not_surjective`).

`encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P` below are the hub's definitions
(PEqualNP.Library, Defs/Base.lean, bodies byte for byte, as in vETM/PairConst.lean), in a local
namespace so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded machines
that chain with step counts adding. COUNT reading [R]: `|x| + 1` ticks read, `|x| + 1` ticks write
the witness, `|x| + 1` ticks pour.
-/

namespace VETM.PairHom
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

/-! ### (1) The writer `x ↦ (x, x.flatMap h)` -/

/-- The three phases: read, write the witness, pour. -/
inductive Ph
  | r | w | p
  deriving DecidableEq, Inhabited

instance : Fintype Ph := Fintype.ofList [Ph.r, Ph.w, Ph.p] (by intro x; cases x <;> simp)

def IΓ : Fin 4 → Type
  | 0 => Bool
  | 1 => Sym
  | 2 => Bool
  | 3 => Bool

instance instFintypeIΓ : ∀ k : Fin 4, Fintype (IΓ k)
  | 0 => (inferInstance : Fintype Bool)
  | 1 => (inferInstance : Fintype Sym)
  | 2 => (inferInstance : Fintype Bool)
  | 3 => (inferInstance : Fintype Bool)

/-- One statement that pushes every letter of `l` (first letter first) onto the output stack. -/
def pushAll : List Sym → TM2.Stmt IΓ Ph (Option Bool) → TM2.Stmt IΓ Ph (Option Bool)
  | [], q => q
  | a :: l, q => TM2.Stmt.push (1 : Fin 4) (fun _ => (a : IΓ 1)) (pushAll l q)

theorem stepAux_pushAll (l : List Sym) (q : TM2.Stmt IΓ Ph (Option Bool)) (v : Option Bool)
    (S : ∀ k : Fin 4, List (IΓ k)) :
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

/-- The statement that writes the `inr` image of one letter. -/
def wr (h : Bool → List Bool) (b : Bool) : TM2.Stmt IΓ Ph (Option Bool) :=
  pushAll ((h b).map Sum.inr).reverse (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Ph.w))

def phTM (h : Bool → List Bool) : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ := IΓ
  Λ := Ph
  main := Ph.r
  σ := Option Bool
  initialState := none
  m := fun l => match l with
    | Ph.r =>
      TM2.Stmt.pop (0 : Fin 4) (fun _ o => (o : Option Bool))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (2 : Fin 4) (fun s => s.getD false)
            (TM2.Stmt.push (3 : Fin 4) (fun s => s.getD false)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Ph.r))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Ph.w)))
    | Ph.w =>
      TM2.Stmt.pop (3 : Fin 4) (fun _ o => (o : Option Bool))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.branch (fun s => s.getD false) (wr h true) (wr h false))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Ph.p)))
    | Ph.p =>
      TM2.Stmt.pop (2 : Fin 4) (fun _ o => (o : Option Bool))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 4) (fun s => (Sum.inl (s.getD false) : Sym))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Ph.p)))
          TM2.Stmt.halt)

def ik (a : List Bool) (b : List Sym) (c d : List Bool) : ∀ k : Fin 4, List (IΓ k)
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

macro "istep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 4); fin_cases k <;> rfl))

def ic (h : Bool → List Bool) (l : Option Ph) (v : Option Bool) (a : List Bool) (b : List Sym)
    (c d : List Bool) : (phTM h).Cfg :=
  ⟨l, v, ik a b c d⟩

theorem iR_cons (h : Bool → List Bool) (b : Bool) (r : List Bool) (out : List Sym)
    (c d : List Bool) (v : Option Bool) :
    flip bind (phTM h).step (some (ic h (some Ph.r) v (b :: r) out c d)) =
      some (ic h (some Ph.r) none r out (b :: c) (b :: d)) := by istep

theorem iR_nil (h : Bool → List Bool) (out : List Sym) (c d : List Bool) (v : Option Bool) :
    flip bind (phTM h).step (some (ic h (some Ph.r) v [] out c d)) =
      some (ic h (some Ph.w) none [] out c d) := by istep

theorem iW_cons (h : Bool → List Bool) (b : Bool) (out : List Sym) (c d : List Bool)
    (v : Option Bool) :
    flip bind (phTM h).step (some (ic h (some Ph.w) v [] out c (b :: d))) =
      some (ic h (some Ph.w) none [] ((h b).map Sum.inr ++ out) c d) := by
  cases b
  · show some (TM2.stepAux (pushAll ((h false).map Sum.inr).reverse
        (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Ph.w))) (some false)
        (Function.update (ik [] out c (false :: d)) (3 : Fin 4) d)) = _
    rw [stepAux_pushAll]
    refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_)
    funext (k : Fin 4)
    fin_cases k <;> first | rfl | (simp [Function.update]; done) | (simp [Function.update]; rfl)
  · show some (TM2.stepAux (pushAll ((h true).map Sum.inr).reverse
        (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Ph.w))) (some true)
        (Function.update (ik [] out c (true :: d)) (3 : Fin 4) d)) = _
    rw [stepAux_pushAll]
    refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_)
    funext (k : Fin 4)
    fin_cases k <;> first | rfl | (simp [Function.update]; done) | (simp [Function.update]; rfl)

theorem iW_nil (h : Bool → List Bool) (out : List Sym) (c : List Bool) (v : Option Bool) :
    flip bind (phTM h).step (some (ic h (some Ph.w) v [] out c [])) =
      some (ic h (some Ph.p) none [] out c []) := by istep

theorem iP_cons (h : Bool → List Bool) (b : Bool) (out : List Sym) (c : List Bool)
    (v : Option Bool) :
    flip bind (phTM h).step (some (ic h (some Ph.p) v [] out (b :: c) [])) =
      some (ic h (some Ph.p) none [] (Sum.inl b :: out) c []) := by istep

theorem iP_nil (h : Bool → List Bool) (out : List Sym) (v : Option Bool) :
    flip bind (phTM h).step (some (ic h (some Ph.p) v [] out [] [])) =
      some (ic h none none [] out [] []) := by istep

/-- Read phase: `x.length` steps copy the bits onto both scratch stacks (reversed). -/
theorem iphaseR (h : Bool → List Bool) (x : List Bool) (out : List Sym) (c d : List Bool) :
    (flip bind (phTM h).step)^[x.length] (some (ic h (some Ph.r) none x out c d)) =
    some (ic h (some Ph.r) none [] out (x.reverse ++ c) (x.reverse ++ d)) := by
  induction x generalizing c d with
  | nil => simp
  | cons b x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, iR_cons, ih]
    simp

/-- Write phase: `bs.length` steps write the `inr` images, last letter first. -/
theorem iphaseW (h : Bool → List Bool) (bs : List Bool) (out : List Sym) (c : List Bool) :
    (flip bind (phTM h).step)^[bs.length] (some (ic h (some Ph.w) none [] out c bs)) =
    some (ic h (some Ph.w) none [] ((bs.reverse.flatMap h).map Sum.inr ++ out) c []) := by
  induction bs generalizing out with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, iW_cons, ih]
    simp [List.flatMap_append, List.append_assoc]

/-- Pour phase: `bs.length + 1` steps pour the scratch stack onto the output as `inl` letters. -/
theorem iphaseP (h : Bool → List Bool) (bs : List Bool) (out : List Sym) (v : Option Bool) :
    (flip bind (phTM h).step)^[bs.length + 1] (some (ic h (some Ph.p) v [] out bs [])) =
    some (ic h none none [] (bs.reverse.map Sum.inl ++ out) [] []) := by
  induction bs generalizing out v with
  | nil => exact iP_nil h out v
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, iP_cons, ih]
    simp

theorem iinit_eq (h : Bool → List Bool) (l : List Bool) :
    initList (phTM h) l = ic h (some Ph.r) none l [] [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 4); fin_cases k <;> rfl

theorem ihalt_eq (h : Bool → List Bool) (l : List Sym) :
    haltList (phTM h) l = ic h none none [] l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 4); fin_cases k <;> rfl

/-- The whole run: from `x` the machine halts with `encodePair (x, x.flatMap h)` on the output
stack in exactly `3 * x.length + 3` steps. -/
theorem phTM_run (h : Bool → List Bool) (x : List Bool) :
    (flip bind (phTM h).step)^[3 * x.length + 3] (some (initList (phTM h) x)) =
    some (haltList (phTM h) (encodePair (x, x.flatMap h))) := by
  rw [iinit_eq, ihalt_eq]
  have e : (flip bind (phTM h).step)^[3 * x.length + 3] (some (ic h (some Ph.r) none x [] [] [])) =
      (flip bind (phTM h).step)^[x.reverse.length + 1] ((flip bind (phTM h).step)^[1]
        ((flip bind (phTM h).step)^[x.reverse.length] ((flip bind (phTM h).step)^[1]
          ((flip bind (phTM h).step)^[x.length] (some (ic h (some Ph.r) none x [] [] [])))))) := by
    simp only [← Function.iterate_add_apply, List.length_reverse]
    congr 1
    omega
  rw [e, iphaseR, List.append_nil, Function.iterate_one, iR_nil, iphaseW,
    iW_nil, iphaseP]
  simp [encodePair]

/-- **The computed-witness pair writer.** For every letter map `h`, `x ↦ (x, x.flatMap h)` is
poly-time from `Bool` into the hub's pair code, by one four-stack machine in exactly
`3 * |x| + 3` steps. -/
theorem computableInPolyTime_pairHom (h : Bool → List Bool) :
    ComputableInPolyTime (fun x : List Bool => x) encodePair
      (fun x : List Bool => (x, x.flatMap h)) := by
  refine ⟨{ tm := phTM h, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Sym,
            time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3, outputsFun := ?_ }⟩
  intro x
  refine ⟨⟨3 * x.length + 3, ?_⟩, ?_⟩
  · have e1 := map_refl x
    have e2 := map_refl (encodePair (x, x.flatMap h))
    refine (congrArg (fun l : List Bool =>
      (flip bind (phTM h).step)^[3 * x.length + 3] (some (initList (phTM h) l))) e1).trans ?_
    exact (phTM_run h x).trans
      (congrArg (fun l : List Sym => some (haltList (phTM h) l)) e2.symm)
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- The duplicator `x ↦ (x, x)`, the case `h b = [b]`. -/
theorem computableInPolyTime_dup :
    ComputableInPolyTime (fun x : List Bool => x) encodePair (fun x : List Bool => (x, x)) := by
  have e : (fun x : List Bool => (x, x.flatMap (fun b => [b]))) = (fun x => (x, x)) := by
    funext x; simp
  have := computableInPolyTime_pairHom (fun b => [b])
  rw [e] at this
  exact this

/-- Break attempt: the writer is not onto (the pair `([], [true])` is never hit). -/
theorem pairHom_not_surjective (h : Bool → List Bool) :
    ¬ Function.Surjective (fun x : List Bool => (x, x.flatMap h)) := by
  intro hs
  obtain ⟨x, hx⟩ := hs ([], [true])
  have h1 : x = [] := congrArg Prod.fst hx
  subst h1
  have h2 := congrArg Prod.snd hx
  simp at h2

/-- Break attempt: a computed witness need not be homomorphic. `reverse` is not `flatMap h`
for any `h`, so the general `x ↦ (x, g x)` stays open (O-ETM-4 (c)). -/
theorem reverse_not_flatMap : ¬ ∃ h : Bool → List Bool, ∀ x : List Bool, x.reverse = x.flatMap h := by
  rintro ⟨h, hh⟩
  have ht : h true = [true] := by simpa using (hh [true]).symm
  have hf : h false = [false] := by simpa using (hh [false]).symm
  have := hh [true, false]
  simp [ht, hf] at this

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

/-- (2) **A computed witness, used.** If a hub verifier `R` (decided over the pair code) accepts
exactly `(x, x.flatMap h)` for `x ∈ L`, then `L` is in the hub's `P`: write `(x, x.flatMap h)`,
then run the verifier. -/
theorem P_of_hom_witness (hComp : CompAlphaStmt) {L : Language Bool}
    {R : Set (List Bool × List Bool)} (hR : DecidableInPolyTime encodePair R)
    (h : Bool → List Bool) (hL : ∀ x : List Bool, x ∈ L ↔ (x, x.flatMap h) ∈ R) :
    L ∈ P := by
  obtain ⟨g, hg, hc⟩ := hR
  exact ⟨g ∘ (fun x : List Bool => (x, x.flatMap h)), fun x => (hL x).trans (hg _),
    hComp (fun x : List Bool => x) encodePair Computability.encodeBool
      (fun x : List Bool => (x, x.flatMap h)) g (computableInPolyTime_pairHom h) hc⟩

/-- PairConst's break relation `{(x, w) | w = x}`, which no FIXED witness serves, is served by the
computed witness `x.flatMap (fun b => [b]) = x`. -/
theorem dup_witness_serves (x : List Bool) :
    (x, x.flatMap (fun b => [b])) ∈ {p : List Bool × List Bool | p.2 = p.1} := by
  simp

end VETM.PairHom

#print axioms VETM.PairHom.stepAux_pushAll
#print axioms VETM.PairHom.phTM_run
#print axioms VETM.PairHom.computableInPolyTime_pairHom
#print axioms VETM.PairHom.computableInPolyTime_dup
#print axioms VETM.PairHom.pairHom_not_surjective
#print axioms VETM.PairHom.reverse_not_flatMap
#print axioms VETM.PairHom.P_of_hom_witness
#print axioms VETM.PairHom.dup_witness_serves

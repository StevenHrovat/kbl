import Mathlib

/-!
# VETM.TruncPair: the first `Bool ⊕ Bool` machine brick (keep `x`, cut `y` to the length of `x`)

Built in council session hunt/2026-12-12-1951 (run-1950, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
pnp row 7bb77780910c (90p, read at pnp/2026-12-12-1925): "Construct a polynomial time pair map that
keeps x and truncates each encoded block to the length of x", statement
`∃ g, ComputableInPolyTime encodePair encodePair g ∧ ∀ x ys, g (x, encodeBlocks ys) = (x,
encodeBlocks (ys.map (fun y => y.take x.length)))`; the pnp/1925 log names the missing piece as a
machine over the pair code. Gap Q-vetm-006 (docs/HOWTO-VETM.md item 6: "`Bool ⊕ Bool` alphabet for
NP-side bricks"). Before this file no vETM machine ran on the hub's pair alphabet.

English first: a five-stack machine reads `encodePair (x, y)` (the `inl` letters of `x`, then the
`inr` letters of `y`) and writes `encodePair (x, y.take x.length)` in exactly
`3 * x.length + y.length + 5` steps. Phase 0 copies `x` to a scratch stack and to a counter stack;
phase 1 keeps one `y` letter per counter mark and drops the rest; phases 2 and 3 pour the kept `y`
letters and then `x` onto the output (two reversals put both back in order); phase 4 empties the
counter so the halting configuration is clean. Hence the map is in the hub's `ComputableInPolyTime`
with the polynomial `4 X + 5` (`computableInPolyTime_truncPair`).

Break attempt: one stack cannot both count `x` and give `x` back in order, so `x` is stored twice;
the leftover counter (when `y` is shorter than `x`) must be drained or `haltList` does not match.
Not covered: the row's own statement is over `encodeBlocks ys` (many self-delimiting blocks inside
the second string), which needs the per-block reset of the counter and the tagged-pair parse; this
file is the one-block, raw-string case and the alphabet brick, not the row.

`encodePair` and `ComputableInPolyTime` below are the hub's definitions (PEqualNP.Library, bodies
byte for byte), in a local namespace so the file compiles against Mathlib alone. DMP gloss [S]:
O-ETM-1, time-bounded machines; COUNT reading [R]: `n + 1`, `m + 1`, `min n m + 1`, `n + 1`,
`n - min n m + 1` ticks per phase.
-/

namespace VETM
open Turing

/-- The hub's pair code over `Bool ⊕ Bool` (PEqualNP.Library.encodePair, body byte for byte). -/
def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

abbrev Sym := Bool ⊕ Bool

def isInl : Option Sym → Bool
  | some (Sum.inl _) => true
  | _ => false

abbrev TΓ : Fin 5 → Type := fun _ => Sym
abbrev Tσ := Option Sym × Option Sym

def prog : Fin 5 → TM2.Stmt TΓ (Fin 5) Tσ :=
  ![TM2.Stmt.peek (0 : Fin 5) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => isInl s.1)
        (TM2.Stmt.pop (0 : Fin 5) (fun s _ => s)
          (TM2.Stmt.push (2 : Fin 5) (fun s => s.1.getD (Sum.inl false))
            (TM2.Stmt.push (3 : Fin 5) (fun s => s.1.getD (Sum.inl false))
              (TM2.Stmt.goto fun _ => 0))))
        (TM2.Stmt.goto fun _ => 1)),
    TM2.Stmt.pop (0 : Fin 5) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.pop (3 : Fin 5) (fun s o => (s.1, o))
          (TM2.Stmt.branch (fun s => s.2.isSome)
            (TM2.Stmt.push (4 : Fin 5) (fun s => s.1.getD (Sum.inl false))
              (TM2.Stmt.goto fun _ => 1))
            (TM2.Stmt.goto fun _ => 1)))
        (TM2.Stmt.goto fun _ => 2)),
    TM2.Stmt.pop (4 : Fin 5) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push (1 : Fin 5) (fun s => s.1.getD (Sum.inl false))
          (TM2.Stmt.goto fun _ => 2))
        (TM2.Stmt.goto fun _ => 3)),
    TM2.Stmt.pop (2 : Fin 5) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push (1 : Fin 5) (fun s => s.1.getD (Sum.inl false))
          (TM2.Stmt.goto fun _ => 3))
        (TM2.Stmt.goto fun _ => 4)),
    TM2.Stmt.pop (3 : Fin 5) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.goto fun _ => 4)
        TM2.Stmt.halt)]

def truncTM : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 1
  Γ := TΓ
  Λ := Fin 5
  main := 0
  σ := Tσ
  initialState := (none, none)
  m := prog

def stk5 (a b c d e : List Sym) : ∀ k : truncTM.K, List (truncTM.Γ k) := ![a, b, c, d, e]

def cfg (l : Option (Fin 5)) (v : Tσ) (a b c d e : List Sym) : truncTM.Cfg :=
  ⟨l, v, stk5 a b c d e⟩

/-- One step from label `l` runs `prog l`. -/
theorem step_eq (l : Fin 5) (v : Tσ) (a b c d e : List Sym) :
    flip bind truncTM.step (some (cfg (some l) v a b c d e)) =
      some (TM2.stepAux (prog l) v (stk5 a b c d e)) := rfl

macro "fin5" : tactic => `(tactic| first | rfl | (congr 2; funext k; fin_cases k <;> rfl))

theorem s0_inl (a : Bool) (r out A C B : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 0) v (Sum.inl a :: r) out A C B)) =
      some (cfg (some 0) (some (Sum.inl a), none) r out (Sum.inl a :: A) (Sum.inl a :: C) B) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg, isInl]; fin5

theorem s0_inr (b : Bool) (r out A C B : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 0) v (Sum.inr b :: r) out A C B)) =
      some (cfg (some 1) (some (Sum.inr b), none) (Sum.inr b :: r) out A C B) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg, isInl]; fin5

theorem s0_nil (out A C B : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 0) v [] out A C B)) =
      some (cfg (some 1) (none, none) [] out A C B) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg, isInl]; fin5

theorem s1_keep (b : Bool) (r out A : List Sym) (c : Sym) (cs B : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 1) v (Sum.inr b :: r) out A (c :: cs) B)) =
      some (cfg (some 1) (some (Sum.inr b), some c) r out A cs (Sum.inr b :: B)) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg]; fin5

theorem s1_cut (s : Sym) (r out A B : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 1) v (s :: r) out A [] B)) =
      some (cfg (some 1) (some s, none) r out A [] B) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg]; fin5

theorem s1_nil (out A C B : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 1) v [] out A C B)) =
      some (cfg (some 2) (none, none) [] out A C B) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg]; fin5

theorem s2_cons (out A C : List Sym) (b : Sym) (bs : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 2) v [] out A C (b :: bs))) =
      some (cfg (some 2) (some b, none) [] (b :: out) A C bs) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg]; fin5

theorem s2_nil (out A C : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 2) v [] out A C [])) =
      some (cfg (some 3) (none, none) [] out A C []) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg]; fin5

theorem s3_cons (out : List Sym) (a : Sym) (as C : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 3) v [] out (a :: as) C [])) =
      some (cfg (some 3) (some a, none) [] (a :: out) as C []) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg]; fin5

theorem s3_nil (out C : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 3) v [] out [] C [])) =
      some (cfg (some 4) (none, none) [] out [] C []) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg]; fin5

theorem s4_cons (out : List Sym) (c : Sym) (cs : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 4) v [] out [] (c :: cs) [])) =
      some (cfg (some 4) (some c, none) [] out [] cs []) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg]; fin5

theorem s4_nil (out : List Sym) (v : Tσ) :
    flip bind truncTM.step (some (cfg (some 4) v [] out [] [] [])) =
      some (cfg none (none, none) [] out [] [] []) := by
  rw [step_eq]; simp [prog, TM2.stepAux, stk5, cfg]; fin5

/-- Phase 0: copy the first string (the `inl` part) to the scratch stack `A` and the counter `C`. -/
theorem phase0 (x y : List Bool) (out A C B : List Sym) (v : Tσ) :
    (flip bind truncTM.step)^[x.length + 1]
      (some (cfg (some 0) v (x.map Sum.inl ++ y.map Sum.inr) out A C B)) =
    some (cfg (some 1) ((y.map Sum.inr).head?, none)
      (y.map Sum.inr) out ((x.map Sum.inl).reverse ++ A) ((x.map Sum.inl).reverse ++ C) B) := by
  induction x generalizing A C v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    cases y with
    | nil => simpa using s0_nil out A C B v
    | cons b ys => simpa using s0_inr b (ys.map Sum.inr) out A C B v
  | cons a as ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    rw [List.map_cons, List.cons_append, s0_inl, ih]
    simp

/-- Phase 1: keep one `inr` symbol per counter mark, drop the rest. -/
theorem phase1 (y : List Bool) (out A C B : List Sym) (v : Tσ) :
    (flip bind truncTM.step)^[y.length + 1]
      (some (cfg (some 1) v (y.map Sum.inr) out A C B)) =
    some (cfg (some 2) (none, none)
      [] out A (C.drop y.length) (((y.take C.length).map Sum.inr).reverse ++ B)) := by
  induction y generalizing C B v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    simpa using s1_nil out A C B v
  | cons b ys ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons]
    cases C with
    | nil =>
      rw [s1_cut, ih]
      simp
    | cons c cs =>
      rw [s1_keep, ih]
      simp

theorem phase2 (out A C B : List Sym) (v : Tσ) :
    (flip bind truncTM.step)^[B.length + 1] (some (cfg (some 2) v [] out A C B)) =
    some (cfg (some 3) (none, none) [] (B.reverse ++ out) A C []) := by
  induction B generalizing out v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    simpa using s2_nil out A C v
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, s2_cons, ih]
    simp

theorem phase3 (out A C : List Sym) (v : Tσ) :
    (flip bind truncTM.step)^[A.length + 1] (some (cfg (some 3) v [] out A C [])) =
    some (cfg (some 4) (none, none) [] (A.reverse ++ out) [] C []) := by
  induction A generalizing out v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    simpa using s3_nil out C v
  | cons a as ih =>
    rw [List.length_cons, Function.iterate_succ_apply, s3_cons, ih]
    simp

theorem phase4 (out C : List Sym) (v : Tσ) :
    (flip bind truncTM.step)^[C.length + 1] (some (cfg (some 4) v [] out [] C [])) =
    some (cfg none (none, none) [] out [] [] []) := by
  induction C generalizing v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    exact s4_nil out v
  | cons c cs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, s4_cons, ih]


theorem init_eq (l : List Sym) : initList truncTM l = cfg (some 0) (none, none) l [] [] [] [] := by
  simp only [initList, cfg]
  congr 1
  funext (k : Fin 5); fin_cases k <;> rfl

theorem halt_eq (l : List Sym) : haltList truncTM l = cfg none (none, none) [] l [] [] [] := by
  simp only [haltList, cfg]
  congr 1
  funext (k : Fin 5); fin_cases k <;> rfl

/-- The whole run: from `encodePair (x, y)` the machine halts with `encodePair (x, y.take x.length)`
in exactly `3 * x.length + y.length + 5` steps. -/
theorem truncTM_run (x y : List Bool) :
    (flip bind truncTM.step)^[3 * x.length + y.length + 5]
      (some (initList truncTM (encodePair (x, y)))) =
    some (haltList truncTM (encodePair (x, y.take x.length))) := by
  set Xr : List Sym := (x.map Sum.inl).reverse with hXr
  have hXl : Xr.length = x.length := by simp [hXr]
  have h0 := phase0 x y [] [] [] [] (none, none)
  simp only [List.append_nil] at h0
  rw [← hXr] at h0
  have h1 := phase1 y [] Xr Xr [] ((y.map Sum.inr).head?, none)
  rw [hXl, List.append_nil] at h1
  have h2 := phase2 [] Xr (Xr.drop y.length) (((y.take x.length).map Sum.inr).reverse) (none, none)
  rw [List.reverse_reverse, List.append_nil] at h2
  have h3 := phase3 ((y.take x.length).map Sum.inr) Xr (Xr.drop y.length) (none, none)
  have h4 := phase4 (Xr.reverse ++ (y.take x.length).map Sum.inr) (Xr.drop y.length) (none, none)
  have hsplit : 3 * x.length + y.length + 5 =
      ((Xr.drop y.length).length + 1) + ((Xr.length + 1) +
        (((((y.take x.length).map (Sum.inr : Bool → Sym)).reverse).length + 1) +
          ((y.length + 1) + (x.length + 1)))) := by
    simp only [List.length_drop, List.length_reverse, List.length_map, List.length_take, hXl]
    omega
  rw [hsplit, init_eq, halt_eq]
  simp only [encodePair]
  rw [Function.iterate_add_apply (flip bind truncTM.step) ((Xr.drop y.length).length + 1),
    Function.iterate_add_apply (flip bind truncTM.step) (Xr.length + 1),
    Function.iterate_add_apply (flip bind truncTM.step)
      ((((y.take x.length).map (Sum.inr : Bool → Sym)).reverse).length + 1),
    Function.iterate_add_apply (flip bind truncTM.step) (y.length + 1), h0, h1, h2, h3, h4]
  simp [hXr]

/-- The hub's poly-time notion (PEqualNP.Library.ComputableInPolyTime, body byte for byte). -/
def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

theorem list_map_refl (l : List Sym) : l.map (Equiv.refl Sym).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- The brick: over the hub's pair code, "keep `x`, cut `y` to the length of `x`" is poly-time,
by one five-stack machine running in `3 * |x| + |y| + 5 ≤ 4 * (|x| + |y|) + 5` steps. -/
theorem computableInPolyTime_truncPair :
    ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (p.1, p.2.take p.1.length)) := by
  refine ⟨{ tm := truncTM, inputAlphabet := Equiv.refl Sym, outputAlphabet := Equiv.refl Sym,
            time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5, outputsFun := ?_ }⟩
  rintro ⟨x, y⟩
  have hlen : (encodePair (x, y)).length = x.length + y.length := by simp [encodePair]
  refine ⟨⟨3 * x.length + y.length + 5, ?_⟩, ?_⟩
  · have e1 : (encodePair (x, y)).map (Equiv.refl Sym).invFun = encodePair (x, y) :=
      list_map_refl _
    have e2 : (encodePair (x, y.take x.length)).map (Equiv.refl Sym).invFun =
        encodePair (x, y.take x.length) := list_map_refl _
    refine (congrArg (fun l : List Sym =>
      (flip bind truncTM.step)^[3 * x.length + y.length + 5] (some (initList truncTM l))) e1).trans ?_
    exact (truncTM_run x y).trans
      (congrArg (fun l : List Sym => some (haltList truncTM l)) e2.symm)
  · simp only [hlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

end VETM

#print axioms VETM.truncTM_run
#print axioms VETM.computableInPolyTime_truncPair

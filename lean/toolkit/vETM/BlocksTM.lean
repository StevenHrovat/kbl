import Mathlib

/-!
# VETM.BlocksTM: the per-block machine for pnp row 7bb77780910c (keep `x`, cut every block to `|x|`)

Built in council session pnp/2026-12-12-2153 (run-2152, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
pnp row 7bb77780910c (90p; og show 21:58 CET: answered on another seat, so this is a toolkit brick,
not a hand-in), statement `∃ g, ComputableInPolyTime encodePair encodePair g ∧ ∀ x ys,
g (x, encodeBlocks ys) = (x, encodeBlocks (ys.map (fun y => y.take x.length)))`.
`vETM/TruncPair.lean` (hunt/1951) is the machine for one raw block, `vETM/TruncBlocks.lean`
(pnp/2010) the function half; both name the open step as "the TM2 machine computing
`fun p => (p.1, truncBlocks p.1.length p.2)` on `encodePair`, i.e. the per-block counter refill"
(gap Q-vetm-006). This file is that machine, and with it the row's statement is proved here
(`row_7bb77780910c`), [Lean]+PASS.

English first: a six-stack machine (stacks: input, output, `X`, counter `C`, output buffer `T`,
used marks `U`). Phase 0 copies the `inl` letters of `x` to `X` and puts one mark per letter on `C`.
Phase 1 follows the one-pass transducer `run |x|` of TruncBlocks letter by letter, its state held in
the machine label (top / in a block / a bit follows): a kept bit moves one mark from `C` to `U`, and
when a block closes, the used marks are poured back from `U` onto `C` (the per-block refill: `C` is
full again, with no copy of `x` needed). So the invariant is |C| + |U| = |x| at every step. At the
end, `C` and `U` are drained and `T` and then `X` are poured onto the output (two reversals put both
back in order). At most `|x| + 2` steps per input letter of the second string, so the run takes at
most `N^2 + 3N + 8` steps, `N` the input length (`blocksTM_run`), and the map is in the hub's
`ComputableInPolyTime` with the polynomial `X^2 + 3X + 8` (`computableInPolyTime_blocks`).

Break attempt: (1) drop the refill (label 4 going straight back to top level): the machine then
computes TruncBlocks' `runNoReset`, which fails the row's equation (`no_reset_breaks` there).
(2) Inputs that are not a block code: the map is total (any `List Bool` second string), which
`ComputableInPolyTime` needs, since `encodePair` reaches every pair; the row says "Malformed tapes
may map anywhere". (3) An input that ends inside a block: the drain phase empties `C` and `U`
whatever their split, so `haltList` still matches (`drainC`, `drainU`).

`encodePair`, `ComputableInPolyTime` and `encodeBlocks` are the hub's definitions
(PEqualNP.Library / PEqualNP.Defs.PolynomialHierarchy, bodies byte for byte as copied in TruncPair
and TruncBlocks), `run` and `truncBlocks` are TruncBlocks' transducer, all in a local namespace so
the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded machines; COUNT
reading [R]: one counter split over two stacks, |C| + |U| = |x|, refilled per block in |U| + 1 ticks.
Not covered: the stack combinator O-ETM-4 (this machine uses a fixed set of stacks instead).
-/

namespace VETM.BlocksTM
open Turing

def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

def encodeBlocks (ys : List (List Bool)) : List Bool :=
  ys.flatMap (fun y : List Bool =>
    true :: (y.flatMap (fun b : Bool => [true, b]) ++ [false])) ++ [false]

inductive St
  | top
  | blk (c : ℕ)
  | bit (c : ℕ)

def run (n : ℕ) : St → List Bool → List Bool
  | _, [] => []
  | .top, true :: r => true :: run n (.blk n) r
  | .top, false :: r => false :: run n .top r
  | .blk c, true :: r => run n (.bit c) r
  | .blk _, false :: r => false :: run n .top r
  | .bit (c+1), b :: r => true :: b :: run n (.blk c) r
  | .bit 0, _ :: r => run n (.blk 0) r

def truncBlocks (n : ℕ) (w : List Bool) : List Bool := run n .top w

abbrev Sym := Bool ⊕ Bool

/-- The counter mark. -/
abbrev mk : Sym := Sum.inl false

def isInl : Option Sym → Bool
  | some (Sum.inl _) => true
  | _ => false

def isT : Option Sym → Bool
  | some (Sum.inr true) => true
  | _ => false

abbrev TΓ : Fin 6 → Type := fun _ => Sym
abbrev Tσ := Option Sym × Option Sym

def prog : Fin 9 → TM2.Stmt TΓ (Fin 9) Tσ :=
  ![-- 0: copy the `inl` part to X (stack 2) and one counter mark per letter to C (stack 3)
    TM2.Stmt.peek (0 : Fin 6) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => isInl s.1)
        (TM2.Stmt.pop (0 : Fin 6) (fun s _ => s)
          (TM2.Stmt.push (2 : Fin 6) (fun s => s.1.getD mk)
            (TM2.Stmt.push (3 : Fin 6) (fun _ => mk)
              (TM2.Stmt.goto fun _ => 0))))
        (TM2.Stmt.goto fun _ => 1)),
    -- 1: top level
    TM2.Stmt.pop (0 : Fin 6) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.branch (fun s => isT s.1)
          (TM2.Stmt.push (4 : Fin 6) (fun _ => Sum.inr true) (TM2.Stmt.goto fun _ => 2))
          (TM2.Stmt.push (4 : Fin 6) (fun _ => Sum.inr false) (TM2.Stmt.goto fun _ => 1)))
        (TM2.Stmt.goto fun _ => 5)),
    -- 2: inside a block
    TM2.Stmt.pop (0 : Fin 6) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.branch (fun s => isT s.1)
          (TM2.Stmt.goto fun _ => 3)
          (TM2.Stmt.push (4 : Fin 6) (fun _ => Sum.inr false) (TM2.Stmt.goto fun _ => 4)))
        (TM2.Stmt.goto fun _ => 5)),
    -- 3: a bit follows: keep it while the counter C has a mark (move the mark to U)
    TM2.Stmt.pop (0 : Fin 6) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.pop (3 : Fin 6) (fun s o => (s.1, o))
          (TM2.Stmt.branch (fun s => s.2.isSome)
            (TM2.Stmt.push (5 : Fin 6) (fun _ => mk)
              (TM2.Stmt.push (4 : Fin 6) (fun _ => Sum.inr true)
                (TM2.Stmt.push (4 : Fin 6) (fun s => s.1.getD mk)
                  (TM2.Stmt.goto fun _ => 2))))
            (TM2.Stmt.goto fun _ => 2)))
        (TM2.Stmt.goto fun _ => 5)),
    -- 4: block closed: pour the used marks U back into C (the per-block refill)
    TM2.Stmt.pop (5 : Fin 6) (fun s o => (s.1, o))
      (TM2.Stmt.branch (fun s => s.2.isSome)
        (TM2.Stmt.push (3 : Fin 6) (fun _ => mk) (TM2.Stmt.goto fun _ => 4))
        (TM2.Stmt.goto fun _ => 1)),
    -- 5: drain C
    TM2.Stmt.pop (3 : Fin 6) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome) (TM2.Stmt.goto fun _ => 5) (TM2.Stmt.goto fun _ => 6)),
    -- 6: drain U
    TM2.Stmt.pop (5 : Fin 6) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome) (TM2.Stmt.goto fun _ => 6) (TM2.Stmt.goto fun _ => 7)),
    -- 7: pour T onto the output
    TM2.Stmt.pop (4 : Fin 6) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push (1 : Fin 6) (fun s => s.1.getD mk) (TM2.Stmt.goto fun _ => 7))
        (TM2.Stmt.goto fun _ => 8)),
    -- 8: pour X onto the output, then halt
    TM2.Stmt.pop (2 : Fin 6) (fun _ o => (o, none))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push (1 : Fin 6) (fun s => s.1.getD mk) (TM2.Stmt.goto fun _ => 8))
        TM2.Stmt.halt)]

def blocksTM : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 1
  Γ := TΓ
  Λ := Fin 9
  main := 0
  σ := Tσ
  initialState := (none, none)
  m := prog

def stk (i o X C T U : List Sym) : ∀ k : blocksTM.K, List (blocksTM.Γ k) := ![i, o, X, C, T, U]

def cfg (l : Option (Fin 9)) (v : Tσ) (i o X C T U : List Sym) : blocksTM.Cfg :=
  ⟨l, v, stk i o X C T U⟩

abbrev F := flip bind blocksTM.step

theorem step_eq (l : Fin 9) (v : Tσ) (i o X C T U : List Sym) :
    F (some (cfg (some l) v i o X C T U)) = some (TM2.stepAux (prog l) v (stk i o X C T U)) := rfl

macro "fin6" : tactic => `(tactic| first | rfl | (congr 2; funext k; fin_cases k <;> rfl))
macro "stp" : tactic => `(tactic| (rw [step_eq]; simp [prog, TM2.stepAux, stk, cfg, isInl, isT]; fin6))

theorem s0_inl (a : Bool) (r o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 0) v (Sum.inl a :: r) o X C T U)) =
      some (cfg (some 0) (some (Sum.inl a), none) r o (Sum.inl a :: X) (mk :: C) T U) := by stp
theorem s0_inr (b : Bool) (r o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 0) v (Sum.inr b :: r) o X C T U)) =
      some (cfg (some 1) (some (Sum.inr b), none) (Sum.inr b :: r) o X C T U) := by stp
theorem s0_nil (o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 0) v [] o X C T U)) = some (cfg (some 1) (none, none) [] o X C T U) := by stp
theorem s1_nil (o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 1) v [] o X C T U)) = some (cfg (some 5) (none, none) [] o X C T U) := by stp
theorem s1_true (r o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 1) v (Sum.inr true :: r) o X C T U)) =
      some (cfg (some 2) (some (Sum.inr true), none) r o X C (Sum.inr true :: T) U) := by stp
theorem s1_false (r o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 1) v (Sum.inr false :: r) o X C T U)) =
      some (cfg (some 1) (some (Sum.inr false), none) r o X C (Sum.inr false :: T) U) := by stp
theorem s2_nil (o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 2) v [] o X C T U)) = some (cfg (some 5) (none, none) [] o X C T U) := by stp
theorem s2_true (r o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 2) v (Sum.inr true :: r) o X C T U)) =
      some (cfg (some 3) (some (Sum.inr true), none) r o X C T U) := by stp
theorem s2_false (r o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 2) v (Sum.inr false :: r) o X C T U)) =
      some (cfg (some 4) (some (Sum.inr false), none) r o X C (Sum.inr false :: T) U) := by stp
theorem s3_nil (o X C T U : List Sym) (v : Tσ) :
    F (some (cfg (some 3) v [] o X C T U)) = some (cfg (some 5) (none, none) [] o X C T U) := by stp
theorem s3_keep (b : Bool) (r o X : List Sym) (c : Sym) (cs T U : List Sym) (v : Tσ) :
    F (some (cfg (some 3) v (Sum.inr b :: r) o X (c :: cs) T U)) =
      some (cfg (some 2) (some (Sum.inr b), some c) r o X cs
        (Sum.inr b :: Sum.inr true :: T) (mk :: U)) := by stp
theorem s3_skip (s : Sym) (r o X T U : List Sym) (v : Tσ) :
    F (some (cfg (some 3) v (s :: r) o X [] T U)) =
      some (cfg (some 2) (some s, none) r o X [] T U) := by stp
theorem s4_cons (o X C T : List Sym) (u : Sym) (us : List Sym) (v : Tσ) :
    F (some (cfg (some 4) v [] o X C T (u :: us))) =
      some (cfg (some 4) (v.1, some u) [] o X (mk :: C) T us) := by stp
theorem s4_nil (r o X C T : List Sym) (v : Tσ) :
    F (some (cfg (some 4) v r o X C T [])) = some (cfg (some 1) (v.1, none) r o X C T []) := by stp
theorem s4_cons' (r o X C T : List Sym) (u : Sym) (us : List Sym) (v : Tσ) :
    F (some (cfg (some 4) v r o X C T (u :: us))) =
      some (cfg (some 4) (v.1, some u) r o X (mk :: C) T us) := by stp
theorem s5_cons (o X : List Sym) (c : Sym) (cs T U : List Sym) (v : Tσ) :
    F (some (cfg (some 5) v [] o X (c :: cs) T U)) =
      some (cfg (some 5) (some c, none) [] o X cs T U) := by stp
theorem s5_nil (o X T U : List Sym) (v : Tσ) :
    F (some (cfg (some 5) v [] o X [] T U)) = some (cfg (some 6) (none, none) [] o X [] T U) := by stp
theorem s6_cons (o X T : List Sym) (u : Sym) (us : List Sym) (v : Tσ) :
    F (some (cfg (some 6) v [] o X [] T (u :: us))) =
      some (cfg (some 6) (some u, none) [] o X [] T us) := by stp
theorem s6_nil (o X T : List Sym) (v : Tσ) :
    F (some (cfg (some 6) v [] o X [] T [])) = some (cfg (some 7) (none, none) [] o X [] T []) := by stp
theorem s7_cons (o X : List Sym) (t : Sym) (ts : List Sym) (v : Tσ) :
    F (some (cfg (some 7) v [] o X [] (t :: ts) [])) =
      some (cfg (some 7) (some t, none) [] (t :: o) X [] ts []) := by stp
theorem s7_nil (o X : List Sym) (v : Tσ) :
    F (some (cfg (some 7) v [] o X [] [] [])) = some (cfg (some 8) (none, none) [] o X [] [] []) := by stp
theorem s8_cons (o : List Sym) (a : Sym) (as : List Sym) (v : Tσ) :
    F (some (cfg (some 8) v [] o (a :: as) [] [] [])) =
      some (cfg (some 8) (some a, none) [] (a :: o) as [] [] []) := by stp
theorem s8_nil (o : List Sym) (v : Tσ) :
    F (some (cfg (some 8) v [] o [] [] [] [])) = some (cfg none (none, none) [] o [] [] [] []) := by stp


theorem chain {k1 k2 : ℕ} {a b c : Option blocksTM.Cfg} (h1 : F^[k1] a = b) (h2 : F^[k2] b = c) :
    F^[k2 + k1] a = c := by
  rw [Function.iterate_add_apply, h1, h2]

theorem phase0 (x w : List Bool) (o X C T U : List Sym) (v : Tσ) : ∃ v',
    F^[x.length + 1] (some (cfg (some 0) v (x.map Sum.inl ++ w.map Sum.inr) o X C T U)) =
      some (cfg (some 1) v' (w.map Sum.inr) o ((x.map Sum.inl).reverse ++ X)
        (List.replicate x.length mk ++ C) T U) := by
  induction x generalizing X C v with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one, List.map_nil, List.nil_append,
      List.reverse_nil, List.replicate_zero]
    cases w with
    | nil => exact ⟨_, s0_nil o X C T U v⟩
    | cons b ws => exact ⟨_, s0_inr b (ws.map Sum.inr) o X C T U v⟩
  | cons a as ih =>
    obtain ⟨v', h⟩ := ih (Sum.inl a :: X) (mk :: C) (some (Sum.inl a), none)
    refine ⟨v', ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, List.cons_append, s0_inl, h]
    simp [List.replicate_succ', List.append_assoc]

theorem rep_comm (d : ℕ) (C : List Sym) :
    List.replicate d mk ++ mk :: C = mk :: (List.replicate d mk ++ C) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- The per-block refill: pour the `d` used marks back from `U` onto the counter `C`. -/
theorem back (d : ℕ) (r o X C T : List Sym) (v : Tσ) : ∃ v',
    F^[d + 1] (some (cfg (some 4) v r o X C T (List.replicate d mk))) =
      some (cfg (some 1) v' r o X (List.replicate d mk ++ C) T []) := by
  induction d generalizing C v with
  | zero => exact ⟨_, s4_nil r o X C T v⟩
  | succ d ih =>
    obtain ⟨v', h⟩ := ih (mk :: C) (v.1, some mk)
    refine ⟨v', ?_⟩
    rw [Function.iterate_succ_apply, List.replicate_succ, s4_cons', h, rep_comm]
    rfl

/-- Which stack contents stand for a transducer state: the budget is the number of marks on `C`,
the used marks wait on `U`, and together they are always `n`. -/
def inv (n : ℕ) : St → List Sym → List Sym → Prop
  | .top, C, U => C = List.replicate n mk ∧ U = []
  | .blk c, C, U => ∃ d, c + d = n ∧ C = List.replicate c mk ∧ U = List.replicate d mk
  | .bit c, C, U => ∃ d, c + d = n ∧ C = List.replicate c mk ∧ U = List.replicate d mk

def lab : St → Fin 9
  | .top => 1
  | .blk _ => 2
  | .bit _ => 3

/-- Phase 1: the machine follows the transducer `run n` letter by letter; at most `n + 2` steps per
input letter (one step, plus the refill of at most `n` marks when a block closes). -/
theorem phase1 (n : ℕ) (w : List Bool) : ∀ (s : St) (o X C T U : List Sym) (v : Tσ), inv n s C U →
    ∃ k, k ≤ (n + 2) * w.length + 1 ∧ ∃ v' C' U', C'.length + U'.length = n ∧
      F^[k] (some (cfg (some (lab s)) v (w.map Sum.inr) o X C T U)) =
        some (cfg (some 5) v' [] o X C' (((run n s w).map Sum.inr).reverse ++ T) U') := by
  induction w with
  | nil =>
    intro s o X C T U v hinv
    refine ⟨1, by omega, ?_⟩
    cases s with
    | top =>
      obtain ⟨rfl, rfl⟩ := hinv
      exact ⟨(none, none), List.replicate n mk, [], by simp,
        by simpa [lab, run] using s1_nil o X (List.replicate n mk) T [] v⟩
    | blk c =>
      obtain ⟨d, hd, rfl, rfl⟩ := hinv
      exact ⟨(none, none), List.replicate c mk, List.replicate d mk, by simp [hd],
        by simpa [lab, run] using s2_nil o X (List.replicate c mk) T (List.replicate d mk) v⟩
    | bit c =>
      obtain ⟨d, hd, rfl, rfl⟩ := hinv
      exact ⟨(none, none), List.replicate c mk, List.replicate d mk, by simp [hd],
        by simpa [lab, run] using s3_nil o X (List.replicate c mk) T (List.replicate d mk) v⟩
  | cons b r ih =>
    intro s o X C T U v hinv
    cases s with
    | top =>
      obtain ⟨rfl, rfl⟩ := hinv
      cases b with
      | true =>
        obtain ⟨k, hk, v', C', U', hl, h⟩ :=
          ih (.blk n) o X (List.replicate n mk) (Sum.inr true :: T) [] (some (Sum.inr true), none)
            ⟨0, by simp, rfl, rfl⟩
        refine ⟨k + 1, by simp only [List.length_cons]; nlinarith [hk], v', C', U', hl, ?_⟩
        rw [Function.iterate_succ_apply, List.map_cons]
        simp only [lab] at h ⊢
        rw [s1_true, h]
        simp [run, List.append_assoc]
      | false =>
        obtain ⟨k, hk, v', C', U', hl, h⟩ :=
          ih .top o X (List.replicate n mk) (Sum.inr false :: T) [] (some (Sum.inr false), none)
            ⟨rfl, rfl⟩
        refine ⟨k + 1, by simp only [List.length_cons]; nlinarith [hk], v', C', U', hl, ?_⟩
        rw [Function.iterate_succ_apply, List.map_cons]
        simp only [lab] at h ⊢
        rw [s1_false, h]
        simp [run, List.append_assoc]
    | blk c =>
      obtain ⟨d, hd, rfl, rfl⟩ := hinv
      cases b with
      | true =>
        obtain ⟨k, hk, v', C', U', hl, h⟩ :=
          ih (.bit c) o X (List.replicate c mk) T (List.replicate d mk) (some (Sum.inr true), none)
            ⟨d, hd, rfl, rfl⟩
        refine ⟨k + 1, by simp only [List.length_cons]; nlinarith [hk], v', C', U', hl, ?_⟩
        rw [Function.iterate_succ_apply, List.map_cons]
        simp only [lab] at h ⊢
        rw [s2_true, h]
        simp [run]
      | false =>
        obtain ⟨vb, hb⟩ := back d (r.map Sum.inr) o X (List.replicate c mk) (Sum.inr false :: T)
          (some (Sum.inr false), none)
        have hrep : List.replicate d mk ++ List.replicate c mk = List.replicate n mk := by
          rw [List.replicate_append_replicate]; congr 1; omega
        rw [hrep] at hb
        obtain ⟨k, hk, v', C', U', hl, h⟩ :=
          ih .top o X (List.replicate n mk) (Sum.inr false :: T) [] vb ⟨rfl, rfl⟩
        refine ⟨k + (d + 1) + 1, by simp only [List.length_cons]; nlinarith [hk, hd], v', C', U', hl, ?_⟩
        rw [Function.iterate_succ_apply, List.map_cons]
        simp only [lab] at h ⊢
        rw [s2_false, Function.iterate_add_apply, hb, h]
        simp [run, List.append_assoc]
    | bit c =>
      obtain ⟨d, hd, rfl, rfl⟩ := hinv
      cases c with
      | zero =>
        obtain ⟨k, hk, v', C', U', hl, h⟩ :=
          ih (.blk 0) o X [] T (List.replicate d mk) (some (Sum.inr b), none) ⟨d, hd, rfl, rfl⟩
        refine ⟨k + 1, by simp only [List.length_cons]; nlinarith [hk], v', C', U', hl, ?_⟩
        rw [Function.iterate_succ_apply, List.map_cons]
        simp only [lab, List.replicate_zero] at h ⊢
        rw [s3_skip, h]
        simp [run]
      | succ c =>
        obtain ⟨k, hk, v', C', U', hl, h⟩ :=
          ih (.blk c) o X (List.replicate c mk) (Sum.inr b :: Sum.inr true :: T)
            (mk :: List.replicate d mk) (some (Sum.inr b), some mk) ⟨d + 1, by omega, rfl, rfl⟩
        refine ⟨k + 1, by simp only [List.length_cons]; nlinarith [hk], v', C', U', hl, ?_⟩
        rw [Function.iterate_succ_apply, List.map_cons]
        simp only [lab, List.replicate_succ] at h ⊢
        rw [s3_keep, h]
        simp [run, List.append_assoc]

theorem drainC (A o X T U : List Sym) (v : Tσ) :
    F^[A.length + 1] (some (cfg (some 5) v [] o X A T U)) =
      some (cfg (some 6) (none, none) [] o X [] T U) := by
  induction A generalizing v with
  | nil => exact s5_nil o X T U v
  | cons a as ih => rw [List.length_cons, Function.iterate_succ_apply, s5_cons, ih]

theorem drainU (B o X T : List Sym) (v : Tσ) :
    F^[B.length + 1] (some (cfg (some 6) v [] o X [] T B)) =
      some (cfg (some 7) (none, none) [] o X [] T []) := by
  induction B generalizing v with
  | nil => exact s6_nil o X T v
  | cons a as ih => rw [List.length_cons, Function.iterate_succ_apply, s6_cons, ih]

theorem pourT (T o X : List Sym) (v : Tσ) :
    F^[T.length + 1] (some (cfg (some 7) v [] o X [] T [])) =
      some (cfg (some 8) (none, none) [] (T.reverse ++ o) X [] [] []) := by
  induction T generalizing o v with
  | nil => exact s7_nil o X v
  | cons a as ih => rw [List.length_cons, Function.iterate_succ_apply, s7_cons, ih]; simp

theorem pourX (X o : List Sym) (v : Tσ) :
    F^[X.length + 1] (some (cfg (some 8) v [] o X [] [] [])) =
      some (cfg none (none, none) [] (X.reverse ++ o) [] [] [] []) := by
  induction X generalizing o v with
  | nil => exact s8_nil o v
  | cons a as ih => rw [List.length_cons, Function.iterate_succ_apply, s8_cons, ih]; simp

theorem init_eq (l : List Sym) :
    initList blocksTM l = cfg (some 0) (none, none) l [] [] [] [] [] := by
  simp only [initList, cfg]
  congr 1
  funext (k : Fin 6); fin_cases k <;> rfl

theorem halt_eq (l : List Sym) : haltList blocksTM l = cfg none (none, none) [] l [] [] [] [] := by
  simp only [haltList, cfg]
  congr 1
  funext (k : Fin 6); fin_cases k <;> rfl

def bonus : St → ℕ
  | .bit (_+1) => 1
  | _ => 0

theorem length_run_le (n : ℕ) : ∀ (s : St) (w : List Bool), (run n s w).length ≤ w.length + bonus s
  | .top, [] => by simp [run]
  | .blk _, [] => by simp [run]
  | .bit _, [] => by simp [run]
  | .top, true :: r => by
    have := length_run_le n (.blk n) r; simp only [run, List.length_cons, bonus] at *; omega
  | .top, false :: r => by
    have := length_run_le n .top r; simp only [run, List.length_cons, bonus] at *; omega
  | .blk c, true :: r => by
    have := length_run_le n (.bit c) r
    have hb : bonus (.bit c) ≤ 1 := by cases c <;> simp [bonus]
    simp only [run, List.length_cons, bonus] at *; omega
  | .blk _, false :: r => by
    have := length_run_le n .top r; simp only [run, List.length_cons, bonus] at *; omega
  | .bit (c+1), b :: r => by
    have := length_run_le n (.blk c) r; simp only [run, List.length_cons, bonus] at *; omega
  | .bit 0, _ :: r => by
    have := length_run_le n (.blk 0) r; simp only [run, List.length_cons, bonus] at *; omega

/-- The whole run: from `encodePair (x, w)` the machine halts with
`encodePair (x, truncBlocks x.length w)` within `N^2 + 3N + 8` steps, `N = |x| + |w|`. -/
theorem blocksTM_run (x w : List Bool) : ∃ k, k ≤ (x.length + w.length) ^ 2 + 3 * (x.length + w.length) + 8 ∧
    F^[k] (some (initList blocksTM (encodePair (x, w)))) =
      some (haltList blocksTM (encodePair (x, truncBlocks x.length w))) := by
  obtain ⟨v0, h0⟩ := phase0 x w [] [] [] [] [] (none, none)
  simp only [List.append_nil] at h0
  obtain ⟨k1, hk1, v1, C', U', hl, h1⟩ := phase1 x.length w .top [] ((x.map Sum.inl).reverse)
    (List.replicate x.length mk) [] [] v0 ⟨rfl, rfl⟩
  simp only [List.append_nil, lab] at h1
  have h2 := drainC C' [] ((x.map Sum.inl).reverse) (((run x.length .top w).map Sum.inr).reverse) U' v1
  have h3 := drainU U' [] ((x.map Sum.inl).reverse) (((run x.length .top w).map Sum.inr).reverse)
    (none, none)
  have h4 := pourT (((run x.length .top w).map Sum.inr).reverse) [] ((x.map Sum.inl).reverse) (none, none)
  have h5 := pourX ((x.map Sum.inl).reverse)
    ((((run x.length .top w).map Sum.inr).reverse).reverse ++ []) (none, none)
  have hall := chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5
  have hlen := length_run_le x.length .top w
  simp only [bonus, add_zero] at hlen
  rw [init_eq, halt_eq]
  simp only [encodePair] at hall ⊢
  refine ⟨_, ?_, hall.trans ?_⟩
  · simp only [List.length_reverse, List.length_map]
    nlinarith [hk1, hl, hlen]
  · simp [truncBlocks]

/-- The brick: the per-block truncation `truncBlocks |x|` on the second string, keeping `x`, is in the
hub's `ComputableInPolyTime` over the pair code, by one six-stack machine with a per-block refill. -/
theorem computableInPolyTime_blocks :
    ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (p.1, truncBlocks p.1.length p.2)) := by
  refine ⟨{ tm := blocksTM, inputAlphabet := Equiv.refl Sym, outputAlphabet := Equiv.refl Sym,
            time := Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 8,
            outputsFun := ?_ }⟩
  rintro ⟨x, w⟩
  have hr := blocksTM_run x w
  have hlen : (encodePair (x, w)).length = x.length + w.length := by simp [encodePair]
  have e : ∀ l : List Sym, l.map (Equiv.refl Sym).invFun = l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, ih]; rfl
  refine ⟨⟨hr.choose, ?_⟩, ?_⟩
  · have e1 := e (encodePair (x, w))
    have e2 := e (encodePair (x, truncBlocks x.length w))
    refine (congrArg (fun l : List Sym =>
      (flip bind blocksTM.step)^[hr.choose] (some (initList blocksTM l))) e1).trans ?_
    exact hr.choose_spec.2.trans
      (congrArg (fun l : List Sym => some (haltList blocksTM l)) e2.symm)
  · simp only [hlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    exact_mod_cast hr.choose_spec.1


theorem run_blk (n c : ℕ) (y rest : List Bool) :
    run n (.blk c) (y.flatMap (fun b : Bool => [true, b]) ++ [false] ++ rest) =
      (y.take c).flatMap (fun b : Bool => [true, b]) ++ [false] ++ run n .top rest := by
  induction y generalizing c with
  | nil => simp [run]
  | cons b y ih =>
    cases c with
    | zero =>
      have := ih 0
      simp only [List.flatMap_cons, List.take_zero, List.flatMap_nil, List.nil_append] at this ⊢
      simp only [List.cons_append, List.nil_append, run]
      simpa using this
    | succ c =>
      have := ih c
      simp only [List.flatMap_cons, List.take_succ_cons, List.cons_append, List.nil_append,
        List.append_assoc] at this ⊢
      simp only [run]
      simpa [List.append_assoc] using this

theorem truncBlocks_encodeBlocks (n : ℕ) (ys : List (List Bool)) :
    truncBlocks n (encodeBlocks ys) = encodeBlocks (ys.map (fun y => y.take n)) := by
  unfold truncBlocks encodeBlocks
  induction ys with
  | nil => simp [run]
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.append_assoc]
    simp only [run]
    have h := run_blk n n y (List.flatMap (fun y : List Bool =>
      true :: (y.flatMap (fun b : Bool => [true, b]) ++ [false])) ys ++ [false])
    simp only [List.append_assoc, List.singleton_append] at h
    simp only [List.nil_append]
    rw [h, ih]

/-- Row 7bb77780910c, statement as og show prints it (over the local byte-for-byte copies of the
hub's definitions): a poly-time pair map that keeps `x` and cuts each encoded block to `|x|`. -/
theorem row_7bb77780910c :
    ∃ g : (List Bool × List Bool) → (List Bool × List Bool), ComputableInPolyTime encodePair encodePair g ∧
      ∀ x ys, g (x, encodeBlocks ys) = (x, encodeBlocks (ys.map (fun y : List Bool => y.take x.length))) :=
  ⟨fun p => (p.1, truncBlocks p.1.length p.2), computableInPolyTime_blocks,
    fun x ys => by simp [truncBlocks_encodeBlocks]⟩

end VETM.BlocksTM

#print axioms VETM.BlocksTM.blocksTM_run
#print axioms VETM.BlocksTM.computableInPolyTime_blocks
#print axioms VETM.BlocksTM.row_7bb77780910c

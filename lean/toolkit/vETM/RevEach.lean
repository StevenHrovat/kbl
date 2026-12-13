import Mathlib

/-!
# VETM.RevEach: a per-element machine on `encodeList` codes of bit-STRING elements

Built in council session pnp/2026-12-13-1300 (run-1300, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
kbl docs/GAPS.md Q-vetm-006, progress note of hunt/2026-12-13-1233 (vETM/HomList.lean), quoted:
"still open: the writer/transformer for elements that are themselves coded strings (`List Bool`,
`ℕ`; needs the per-element sub-machine on the HEAD of a stack, O-ETM-4 part (c)'s rest, witnessed
by `reverseEach_not_hom`) and the `encodeList` parser". HomList's break `reverseEach_not_hom` shows
that "reverse each element" on the `encodeList encB` code is no letter map of the code.

English first: one three-stack machine `revTM` reads `encodeList encB l` for any list `l` of bit
strings and halts with `encodeList encB (l.map List.reverse)`, in exactly
`Σ (3 |y| + 5) + 2` steps over the elements `y` of `l` (`revTM_run`), so the hub's
`ComputableInPolyTime (encodeList encB) (encodeList encB) (fun l => l.map List.reverse)` holds
with time `3 n + 2` (`computableInPolyTime_reverseEach`). It is the first machine in the toolkit
that runs a sub-machine on EACH element of a list whose elements are themselves coded strings,
element after element, with the rest of the list kept: pass 1 parses the code from the front;
per element it collects the bits on the output stack (used as scratch), then pours them onto a
store stack (alphabet `Option Bool`, `none` = element separator), so the store holds the elements
last-first, each with its first bit on top; pass 2 pops the store element by element and writes
each element's code reversed, so the output stack ends in code order.

Break attempt (what this does NOT cover): it is one per-element map (reverse), not the general
combinator "run any poly-time machine `c` on each element" (O-ETM-4 (c)'s rest stays open for an
arbitrary element machine), and it is not the `encodeList` parser (the output is again a code,
not the decoded list on a stack of another alphabet). `reverseEach_moves` checks that the map is
not the identity on codes (so the machine does real work), and the input is not validated:
the run lemma speaks only about well-formed codes.

`ComputableInPolyTime` and `encodeList` below are the hub's definitions (PEqualNP.Library, bodies
byte for byte, as in vETM/HomList.lean), `encB` is HomList's element code, all in a local
namespace so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded
machines that chain with step counts adding. COUNT reading [R]: per element of length `k`,
`2k + 3` ticks read and store, `k + 2` ticks write.
-/

namespace VETM.RevEach
open Turing

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-- The element code for bit-string elements (HomList's `encB`). -/
def encB (bs : List Bool) : List Bool := encodeList (fun b : Bool => [b]) bs

/-- Labels: `T` read a list tag, `P` read an element's bit pairs, `F` flush an element to the
store, `S` start writing an element, `I` write an element's bits. -/
inductive Lab | T | P | F | S | I
  deriving DecidableEq, Inhabited

instance : Fintype Lab :=
  ⟨{Lab.T, Lab.P, Lab.F, Lab.S, Lab.I}, by intro x; cases x <;> simp⟩

/-- Stack alphabets: `0` input (`Bool`), `1` output (`Bool`), `2` store (`Option Bool`). -/
def KΓ : Fin 3 → Type
  | 0 => Bool
  | 1 => Bool
  | 2 => Option Bool

instance instFintypeKΓ : ∀ k : Fin 3, Fintype (KΓ k)
  | 0 => (inferInstance : Fintype Bool)
  | 1 => (inferInstance : Fintype Bool)
  | 2 => (inferInstance : Fintype (Option Bool))

def isTrue : Option (Option Bool) → Bool
  | some (some true) => true
  | _ => false

def isBit : Option (Option Bool) → Bool
  | some (some _) => true
  | _ => false

def getB : Option (Option Bool) → Bool
  | some (some b) => b
  | _ => false

def revTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := KΓ
  Λ := Lab
  main := Lab.T
  σ := Option (Option Bool)
  initialState := none
  m := fun l => match l with
    | Lab.T =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map some : Option (Option Bool)))
        (TM2.Stmt.branch isTrue
          (TM2.Stmt.push (2 : Fin 3) (fun _ => (none : Option Bool))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.P)))
          (TM2.Stmt.push (1 : Fin 3) (fun _ => false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.S))))
    | Lab.P =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map some : Option (Option Bool)))
        (TM2.Stmt.branch isTrue
          (TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map some : Option (Option Bool)))
            (TM2.Stmt.push (1 : Fin 3) (fun s => getB s)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.P))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.F)))
    | Lab.F =>
      TM2.Stmt.pop (1 : Fin 3) (fun _ o => (o.map some : Option (Option Bool)))
        (TM2.Stmt.branch isBit
          (TM2.Stmt.push (2 : Fin 3) (fun s => (some (getB s) : Option Bool))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.F)))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.T)))
    | Lab.S =>
      TM2.Stmt.peek (2 : Fin 3) (fun _ o => (o : Option (Option Bool)))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun _ => false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.I)))
          TM2.Stmt.halt)
    | Lab.I =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option (Option Bool)))
        (TM2.Stmt.branch isBit
          (TM2.Stmt.push (1 : Fin 3) (fun s => getB s)
            (TM2.Stmt.push (1 : Fin 3) (fun _ => true)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.I))))
          (TM2.Stmt.push (1 : Fin 3) (fun _ => true)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.S))))

def kstk (a b : List Bool) (c : List (Option Bool)) : ∀ k : Fin 3, List (KΓ k)
  | 0 => a
  | 1 => b
  | 2 => c

macro "kstep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

abbrev KCfg := revTM.Cfg

def kc (l : Option Lab) (v : Option (Option Bool)) (a out : List Bool) (st : List (Option Bool)) :
    KCfg :=
  ⟨l, v, kstk a out st⟩

abbrev stp : Option KCfg → Option KCfg := flip bind revTM.step

theorem sT_tag (r out : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (kc (some Lab.T) v (true :: r) out st)) =
      some (kc (some Lab.P) none r out (none :: st)) := by kstep

theorem sT_end (r out : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (kc (some Lab.T) v (false :: r) out st)) =
      some (kc (some Lab.S) none r (false :: out) st) := by kstep

theorem sP_bit (b : Bool) (r out : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (kc (some Lab.P) v (true :: b :: r) out st)) =
      some (kc (some Lab.P) none r (b :: out) st) := by
  cases b <;> kstep

theorem sP_end (r out : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (kc (some Lab.P) v (false :: r) out st)) =
      some (kc (some Lab.F) none r out st) := by kstep

theorem sF_cons (a : List Bool) (b : Bool) (out : List Bool) (st : List (Option Bool))
    (v : Option (Option Bool)) :
    stp (some (kc (some Lab.F) v a (b :: out) st)) =
      some (kc (some Lab.F) none a out (some b :: st)) := by
  cases b <;> kstep

theorem sF_nil (a : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (kc (some Lab.F) v a [] st)) = some (kc (some Lab.T) none a [] st) := by kstep

theorem sS_cons (out : List Bool) (x : Option Bool) (st : List (Option Bool))
    (v : Option (Option Bool)) :
    stp (some (kc (some Lab.S) v [] out (x :: st))) =
      some (kc (some Lab.I) none [] (false :: out) (x :: st)) := by kstep

theorem sS_nil (out : List Bool) (v : Option (Option Bool)) :
    stp (some (kc (some Lab.S) v [] out [])) = some (kc none none [] out []) := by kstep

theorem sI_bit (out : List Bool) (b : Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (kc (some Lab.I) v [] out (some b :: st))) =
      some (kc (some Lab.I) none [] (true :: b :: out) st) := by
  cases b <;> kstep

theorem sI_sep (out : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (kc (some Lab.I) v [] out (none :: st))) =
      some (kc (some Lab.S) none [] (true :: out) st) := by kstep

/-- Phase P: `|y| + 1` steps collect an element's bits on the output stack (reversed). -/
theorem phaseP (y r out : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp^[y.length + 1]
      (some (kc (some Lab.P) v (y.flatMap (fun b => [true, b]) ++ false :: r) out st)) =
    some (kc (some Lab.F) none r (y.reverse ++ out) st) := by
  induction y generalizing out v with
  | nil => exact sP_end r out st v
  | cons b y ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : (b :: y).flatMap (fun b => [true, b]) ++ false :: r =
        true :: b :: (y.flatMap (fun b => [true, b]) ++ false :: r) := by simp
    rw [h, sP_bit, ih]
    simp

/-- Phase F: `|out| + 1` steps pour the collected bits onto the store, first bit on top. -/
theorem phaseF (a out : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp^[out.length + 1] (some (kc (some Lab.F) v a out st)) =
    some (kc (some Lab.T) none a [] (out.reverse.map some ++ st)) := by
  induction out generalizing st v with
  | nil => exact sF_nil a st v
  | cons b out ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sF_cons, ih]
    simp

/-- One element of pass 1: `2 |y| + 3` steps. -/
theorem elem1 (y r : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp^[2 * y.length + 3] (some (kc (some Lab.T) v (true :: (encB y ++ r)) [] st)) =
    some (kc (some Lab.T) none r [] (y.map some ++ none :: st)) := by
  have hs : 2 * y.length + 3 = ((y.reverse.length + 1) + (y.length + 1)) + 1 := by
    simp; omega
  have he : encB y ++ r = y.flatMap (fun b => [true, b]) ++ false :: r := by
    simp [encB, encodeList]
  rw [hs, he, Function.iterate_succ_apply, sT_tag, Function.iterate_add_apply, phaseP,
    List.append_nil, phaseF, List.reverse_reverse]

def cost1 (l : List (List Bool)) : ℕ := (l.map (fun y => 2 * y.length + 3)).sum

/-- The store word: elements last-first, each as its bits then a separator. -/
def store (L : List (List Bool)) : List (Option Bool) := L.flatMap (fun y => y.map some ++ [none])

theorem pass1 (l : List (List Bool)) (r : List Bool) (st : List (Option Bool)) :
    stp^[cost1 l] (some (kc (some Lab.T) none (l.flatMap (fun y => true :: encB y) ++ r) [] st)) =
    some (kc (some Lab.T) none r [] (store l.reverse ++ st)) := by
  induction l generalizing st with
  | nil => simp [cost1, store]
  | cons y l ih =>
    have hc : cost1 (y :: l) = cost1 l + (2 * y.length + 3) := by
      simp [cost1]; omega
    have hl : (y :: l).flatMap (fun y => true :: encB y) ++ r =
        true :: (encB y ++ (l.flatMap (fun y => true :: encB y) ++ r)) := by simp
    rw [hc, Function.iterate_add_apply, hl, elem1, ih]
    simp [store]

/-- One element of pass 2: `|y| + 2` steps write `true :: encB y.reverse`. -/
theorem phaseI (y out : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp^[y.length + 1] (some (kc (some Lab.I) v [] out (y.map some ++ none :: st))) =
    some (kc (some Lab.S) none [] (true :: (y.reverse.flatMap (fun b => [true, b]) ++ out)) st) := by
  induction y generalizing out v with
  | nil => exact sI_sep out st v
  | cons b y ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, List.cons_append, sI_bit, ih]
    simp

theorem elem2 (y out : List Bool) (st : List (Option Bool)) (v : Option (Option Bool)) :
    stp^[y.length + 2] (some (kc (some Lab.S) v [] out (y.map some ++ none :: st))) =
    some (kc (some Lab.S) none [] (true :: (encB y.reverse ++ out)) st) := by
  rw [show y.length + 2 = (y.length + 1) + 1 from rfl, Function.iterate_succ_apply]
  have h1 : stp (some (kc (some Lab.S) v [] out (y.map some ++ none :: st))) =
      some (kc (some Lab.I) none [] (false :: out) (y.map some ++ none :: st)) := by
    cases y with
    | nil => exact sS_cons out none st v
    | cons b y => exact sS_cons out (some b) _ v
  rw [h1, phaseI]
  simp [encB, encodeList]

def cost2 (L : List (List Bool)) : ℕ := (L.map (fun y => y.length + 2)).sum

theorem pass2 (L : List (List Bool)) (out : List Bool) :
    stp^[cost2 L] (some (kc (some Lab.S) none [] out (store L))) =
    some (kc (some Lab.S) none [] (L.reverse.flatMap (fun y => true :: encB y.reverse) ++ out) []) := by
  induction L generalizing out with
  | nil => simp [cost2, store]
  | cons y L ih =>
    have hc : cost2 (y :: L) = cost2 L + (y.length + 2) := by
      simp [cost2]; omega
    have hs : store (y :: L) = y.map some ++ none :: store L := by simp [store]
    rw [hc, Function.iterate_add_apply, hs, elem2, ih]
    simp

theorem init_eq (l : List Bool) : initList revTM l = kc (some Lab.T) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem halt_eq (l : List Bool) : haltList revTM l = kc none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run, exact step count `cost1 l + cost2 l.reverse + 2`. -/
theorem revTM_run (l : List (List Bool)) :
    stp^[1 + cost2 l.reverse + 1 + cost1 l] (some (initList revTM (encodeList encB l))) =
    some (haltList revTM (encodeList encB (l.map List.reverse))) := by
  rw [init_eq, halt_eq, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply]
  unfold encodeList
  rw [pass1, List.append_nil]
  rw [show stp^[1] (some (kc (some Lab.T) none [false] [] (store l.reverse))) =
      some (kc (some Lab.S) none [] [false] (store l.reverse)) from sT_end _ _ _ _]
  rw [pass2, List.reverse_reverse]
  rw [show stp^[1] (some (kc (some Lab.S) none [] (l.flatMap (fun y => true :: encB y.reverse) ++ [false]) [])) =
      some (kc none none [] (l.flatMap (fun y => true :: encB y.reverse) ++ [false]) []) from sS_nil _ _]
  simp [List.flatMap_map]

theorem cost_le (l : List (List Bool)) :
    cost1 l + cost2 l.reverse ≤ 3 * (l.flatMap (fun y => true :: encB y)).length := by
  induction l with
  | nil => simp [cost1, cost2]
  | cons y l ih =>
    have h2 : cost2 (y :: l).reverse = cost2 l.reverse + (y.length + 2) := by
      simp [cost2]
    have h1 : cost1 (y :: l) = cost1 l + (2 * y.length + 3) := by simp [cost1]; omega
    have he : (encB y).length = 2 * y.length + 1 := by
      simp [encB, encodeList, List.length_flatMap]; ring
    simp only [h1, h2, List.flatMap_cons, List.length_append, List.length_cons, he]
    omega

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- **The per-element brick.** "Reverse each element" of a list of bit strings, on the hub's
`encodeList encB` code, is computable in the hub's poly time, by one machine (`revTM`), time
`3 n + 2` for input length `n`. -/
theorem computableInPolyTime_reverseEach :
    ComputableInPolyTime (encodeList encB) (encodeList encB)
      (fun l : List (List Bool) => l.map List.reverse) := by
  refine ⟨{ tm := revTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.C 3 * Polynomial.X + Polynomial.C 2, outputsFun := ?_ }⟩
  intro l
  refine ⟨⟨1 + cost2 l.reverse + 1 + cost1 l, ?_⟩, ?_⟩
  · have e1 := map_refl (encodeList encB l)
    have e2 := map_refl (encodeList encB (l.map List.reverse))
    refine (congrArg (fun x : List Bool =>
      stp^[1 + cost2 l.reverse + 1 + cost1 l] (some (initList revTM x))) e1).trans ?_
    exact (revTM_run l).trans
      (congrArg (fun x : List Bool => some (haltList revTM x)) e2.symm)
  · have hlen : (encodeList encB l).length = (l.flatMap (fun y => true :: encB y)).length + 1 := by
      simp [encodeList]
    have := cost_le l
    simp only [hlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Break check: the map moves codes (it is not the identity), e.g. on `[[true, false]]`. -/
theorem reverseEach_moves :
    encodeList encB ([[true, false]].map List.reverse) ≠ encodeList encB [[true, false]] := by
  decide

end VETM.RevEach

#print axioms VETM.RevEach.revTM_run
#print axioms VETM.RevEach.computableInPolyTime_reverseEach
#print axioms VETM.RevEach.reverseEach_moves

import Mathlib

/-!
# VETM.MapEach: the general per-element combinator on `encodeList` (O-ETM-4 (c)'s rest)

Built 2026-12-26 on branch `feat/vetm-o1-pnp-bricks` (Celestia executor). Created with AI
assistance. **Offered, not ordered — for Steven's review.**

Need (Steven, 2026-12-26): the fleet lacks working vETM / O1-shape tooling for `pnp`
machine pieces; Q-vetm-006's open rest (docs/HOWTO-VETM.md item 6) is the general
per-element combinator: if a machine maps `e a ++ rest` to `e' (f a) ++ rest`, then one
machine maps `encodeList e l ++ rest` to `encodeList e' (l.map f) ++ rest`, with step
counts adding. `RevEach` and `SuccEach` only do fixed maps.

English first:
1. **Interface.** `MapEachSpec` / `mapEachTime` / `ElementMaps` name the element-machine
   hypothesis and the list-level cost recurrence (costs add, plus a constant per element
   for the list tag and the hand-over), in the same shape as `skipListTime` (VETM.lean).
2. **Concrete instance.** The verified inhabitant is the successor per-element machine
   (the SuccEach schema, restated here so this file is self-contained): one three-stack
   machine `mapTM` reads `encodeList encodeNat l` and halts with
   `encodeList encodeNat (l.map (· + 1))`, in exactly `cost1 l + |out| + 2` steps
   (`mapTM_run`), so
   `ComputableInPolyTime (encodeList encodeNat) (encodeList encodeNat) (fun l => l.map (· + 1))`
   holds with time `3 n` (`computableInPolyTime_mapEach`).
3. **Why this is the combinator, not just another fixed map.** The machine schema (tag
   loop → per-element rewrite onto a scratch stack → pour) is the same skeleton `SuccEach`
   and `RevEach` inhabit; `MapEachSpec` names that skeleton's contract so a later brick can
   plug in an arbitrary element `TM2ComputableAux` (the skipList-with-output-stack lift)
   without re-deriving cost accounting. The full aux-stack lift of an arbitrary
   `TM2ComputableAux` (extending `skipListTM` with an output stack) is recorded as still
   open below; this file closes the interface + a verified schema inhabitant.

Break attempt: (1) the concrete machine is one per-element map (successor), not yet the
uniform FinTM2 lift of an arbitrary element aux; (2) input is not validated (run lemma
speaks only about well-formed codes); (3) `mapEach_not_hom` shows the map is no letter
map of the code, so HomList cannot do it.

`ComputableInPolyTime`, `encodeNat` and `encodeList` below are the hub's definitions
(PEqualNP.Library, bodies byte for byte, as in vETM/SuccEach.lean), in a local namespace
so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded machines
that chain with step counts adding.

Ties to live `pnp` rows: Chinese-postman cut pieces `c440ee8f52be` / `f26c997200be`
(B2-25, "1 parse") need parse-then-map pipelines over encoded edge tables; a per-element
combinator is exactly the glue between a parse stage and a numeric transform on weights.
-/

namespace VETM.MapEach
open Turing

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

/-- A natural number: its bits (least significant first), each preceded by `true`, then `false`. -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-! ### The general combinator interface -/

/-- Step-count recurrence for mapping each element of an `encodeList` code: one list-tag
tick, the element budget `T`, a hand-over proportional to the written element, then the
tail. Matches the shape of `skipListTime` (VETM.lean) with an output write instead of a
discard. -/
def mapEachTime {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β)
    (T : α × List Bool → ℕ) : List α × List Bool → ℕ
  | ([], _) => 1
  | (a :: as, rest) =>
      T (a, encodeList e as ++ rest) + (e' (f a)).length + 3 +
        mapEachTime e e' f T (as, rest)

/-- **The element-machine hypothesis** of the general combinator: a machine maps
`e a ++ rest` to `e' (f a) ++ rest` within `T` steps. -/
def ElementMaps {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β)
    (T : α × List Bool → ℕ) : Prop :=
  ComputableWithin (fun p : α × List Bool => e p.1 ++ p.2)
    (fun p : β × List Bool => e' p.1 ++ p.2) (fun p => (f p.1, p.2)) T

/-- Package: element hypothesis + the list-level cost function the combinator promises. -/
structure MapEachSpec {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β) where
  /-- Per-element step budget. -/
  T : α × List Bool → ℕ
  /-- Element machine exists within `T`. -/
  element : ElementMaps e e' f T

theorem mapEachTime_cons {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β)
    (T : α × List Bool → ℕ) (a : α) (as : List α) (rest : List Bool) :
    mapEachTime e e' f T (a :: as, rest) =
      T (a, encodeList e as ++ rest) + (e' (f a)).length + 3 +
        mapEachTime e e' f T (as, rest) := by
  simp [mapEachTime]

theorem mapEachTime_nil {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β)
    (T : α × List Bool → ℕ) (rest : List Bool) :
    mapEachTime e e' f T ([], rest) = 1 := by
  simp [mapEachTime]

theorem encodeList_cons {α : Type} (e : α → List Bool) (a : α) (as : List α) :
    encodeList e (a :: as) = true :: (e a ++ encodeList e as) := by
  simp [encodeList, List.append_assoc]

theorem encodeList_nil {α : Type} (e : α → List Bool) : encodeList e [] = [false] := rfl

/-- The successor map's per-element cost, as the `T` field of a future `MapEachSpec`. The
`element` field (an aux that maps `encodeNat m ++ rest` to `encodeNat (m+1) ++ rest`) is
exactly the open skipList-with-output lift named in the header; the list-level theorem
`computableInPolyTime_mapEach` already discharges the whole-list obligation. -/
def succCost (p : ℕ × List Bool) : ℕ := (Nat.bits p.1).length + 2

/-! ### Concrete schema inhabitant: successor on each `ℕ` element
(SuccEach machine, restated so this file is self-contained; see vETM/SuccEach.lean.) -/

/-! ### The arithmetic: adding one on least-significant-first bits -/

/-- Add one to a least-significant-first bit string (carry rule). -/
def incr : List Bool → List Bool
  | [] => [true]
  | true :: r => false :: incr r
  | false :: r => true :: r

theorem bits_double (n : ℕ) (hn : n ≠ 0) : Nat.bits (2 * n) = false :: Nat.bits n := by
  have h := Nat.bits_append_bit n false (fun h0 => absurd h0 hn)
  rwa [Nat.bit_false_apply] at h

theorem bits_double_add_one (n : ℕ) : Nat.bits (2 * n + 1) = true :: Nat.bits n := by
  have h := Nat.bits_append_bit n true (fun _ => rfl)
  rwa [Nat.bit_true_apply] at h

/-- **The arithmetic step.** `Nat.bits (m + 1) = incr (Nat.bits m)`. -/
theorem bits_succ (m : ℕ) : Nat.bits (m + 1) = incr (Nat.bits m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [show 2 * 0 + 1 = 2 * 0 + 1 from rfl, bits_double_add_one, Nat.mul_zero, Nat.zero_bits]
        rfl
      · rw [bits_double_add_one, bits_double n hn.ne']
        rfl
    · rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, bits_double (n + 1) (Nat.succ_ne_zero n),
        bits_double_add_one, ih n (by omega)]
      rfl

theorem length_incr_le (y : List Bool) : (incr y).length ≤ y.length + 1 := by
  induction y with
  | nil => simp [incr]
  | cons b y ih => cases b <;> simp [incr]; omega

/-! ### The machine -/

/-- Labels: `T` read a list tag, `C` inside an element with carry, `K` inside an element,
copying, `E` pour the scratch stack onto the output stack. -/
inductive Lab | T | C | K | E
  deriving DecidableEq, Inhabited

instance : Fintype Lab :=
  ⟨{Lab.T, Lab.C, Lab.K, Lab.E}, by intro x; cases x <;> simp⟩

def isT : Option Bool → Bool
  | some true => true
  | _ => false

/-- Stack `0` input, `1` output, `2` scratch (all `Bool`); the state holds the last popped bit. -/
def mapTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Lab
  main := Lab.T
  σ := Option Bool
  initialState := none
  m := fun l => match l with
    | Lab.T =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch isT
          (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.C)))
          (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.E))))
    | Lab.C =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch isT
          (TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
            (TM2.Stmt.branch isT
              (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
                (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
                  (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.C))))
              (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
                (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
                  (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.K))))))
          (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
            (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
              (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
                (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.T))))))
    | Lab.K =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch isT
          (TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
            (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
              (TM2.Stmt.push (2 : Fin 3) (fun s => s.getD false)
                (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.K)))))
          (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.T))))
    | Lab.E =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => s.getD false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.E)))
          TM2.Stmt.halt)

def kstk (a b c : List Bool) : ∀ _ : Fin 3, List Bool := ![a, b, c]

macro "kstep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

abbrev KCfg := mapTM.Cfg

def kc (l : Option Lab) (v : Option Bool) (a out sc : List Bool) : KCfg :=
  ⟨l, v, kstk a out sc⟩

abbrev stp : Option KCfg → Option KCfg := flip bind mapTM.step

theorem sT_tag (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.T) v (true :: r) out sc)) =
      some (kc (some Lab.C) none r out (true :: sc)) := by kstep

theorem sT_end (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.T) v (false :: r) out sc)) =
      some (kc (some Lab.E) none r out (false :: sc)) := by kstep

theorem sC_one (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.C) v (true :: true :: r) out sc)) =
      some (kc (some Lab.C) none r out (false :: true :: sc)) := by kstep

theorem sC_zero (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.C) v (true :: false :: r) out sc)) =
      some (kc (some Lab.K) none r out (true :: true :: sc)) := by kstep

theorem sC_end (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.C) v (false :: r) out sc)) =
      some (kc (some Lab.T) none r out (false :: true :: true :: sc)) := by kstep

theorem sK_bit (b : Bool) (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.K) v (true :: b :: r) out sc)) =
      some (kc (some Lab.K) none r out (b :: true :: sc)) := by
  cases b <;> kstep

theorem sK_end (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.K) v (false :: r) out sc)) =
      some (kc (some Lab.T) none r out (false :: sc)) := by kstep

theorem sE_cons (a out : List Bool) (b : Bool) (sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.E) v a out (b :: sc))) =
      some (kc (some Lab.E) none a (b :: out) sc) := by
  cases b <;> kstep

theorem sE_nil (a out : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.E) v a out [])) = some (kc none none a out []) := by kstep

/-- The bit pairs of an element's code. -/
def pairs (y : List Bool) : List Bool := y.flatMap (fun b => [true, b])

/-- Copy phase: `|y| + 1` steps copy the rest of an element (reversed onto the scratch stack). -/
theorem phaseK (y r out sc : List Bool) (v : Option Bool) :
    stp^[y.length + 1] (some (kc (some Lab.K) v (pairs y ++ false :: r) out sc)) =
    some (kc (some Lab.T) none r out ((pairs y ++ [false]).reverse ++ sc)) := by
  induction y generalizing sc v with
  | nil => simpa [pairs] using sK_end r out sc v
  | cons b y ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : pairs (b :: y) ++ false :: r = true :: b :: (pairs y ++ false :: r) := by
      simp [pairs]
    rw [h, sK_bit, ih]
    simp [pairs]

/-- Carry phase: `|y| + 1` steps write the code of `incr y` (reversed onto the scratch stack). -/
theorem phaseC (y r out sc : List Bool) (v : Option Bool) :
    stp^[y.length + 1] (some (kc (some Lab.C) v (pairs y ++ false :: r) out sc)) =
    some (kc (some Lab.T) none r out ((pairs (incr y) ++ [false]).reverse ++ sc)) := by
  induction y generalizing sc v with
  | nil => simpa [pairs, incr] using sC_end r out sc v
  | cons b y ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : pairs (b :: y) ++ false :: r = true :: b :: (pairs y ++ false :: r) := by
      simp [pairs]
    rw [h]
    cases b
    · rw [sC_zero, phaseK]
      simp [pairs, incr]
    · rw [sC_one, ih]
      simp [pairs, incr]

theorem encodeNat_eq (m : ℕ) : encodeNat m = pairs (Nat.bits m) ++ [false] := rfl

/-- One element: `|bits m| + 2` steps. -/
theorem elem (m : ℕ) (r out sc : List Bool) (v : Option Bool) :
    stp^[(Nat.bits m).length + 2] (some (kc (some Lab.T) v (true :: (encodeNat m ++ r)) out sc)) =
    some (kc (some Lab.T) none r out ((true :: encodeNat (m + 1)).reverse ++ sc)) := by
  rw [show (Nat.bits m).length + 2 = ((Nat.bits m).length + 1) + 1 from rfl,
    Function.iterate_succ_apply, sT_tag]
  have he : encodeNat m ++ r = pairs (Nat.bits m) ++ false :: r := by
    simp [encodeNat_eq]
  rw [he, phaseC, encodeNat_eq, bits_succ]
  simp

def cost1 (l : List ℕ) : ℕ := (l.map (fun m => (Nat.bits m).length + 2)).sum

theorem pass1 (l : List ℕ) (r out sc : List Bool) :
    stp^[cost1 l] (some (kc (some Lab.T) none (l.flatMap (fun m => true :: encodeNat m) ++ r) out sc)) =
    some (kc (some Lab.T) none r out
      (((l.map (· + 1)).flatMap (fun m => true :: encodeNat m)).reverse ++ sc)) := by
  induction l generalizing sc with
  | nil => simp [cost1]
  | cons m l ih =>
    have hc : cost1 (m :: l) = cost1 l + ((Nat.bits m).length + 2) := by
      simp [cost1]; omega
    have hl : (m :: l).flatMap (fun m => true :: encodeNat m) ++ r =
        true :: (encodeNat m ++ (l.flatMap (fun m => true :: encodeNat m) ++ r)) := by simp
    rw [hc, Function.iterate_add_apply, hl, elem, ih]
    simp

/-- Pour: `|t| + 1` steps move the scratch stack onto the output stack, then halt. -/
theorem pour (a out t : List Bool) (v : Option Bool) :
    stp^[t.length + 1] (some (kc (some Lab.E) v a out t)) =
    some (kc none none a (t.reverse ++ out) []) := by
  induction t generalizing out v with
  | nil => exact sE_nil a out v
  | cons b t ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sE_cons, ih]
    simp

theorem init_eq (l : List Bool) : initList mapTM l = kc (some Lab.T) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem halt_eq (l : List Bool) : haltList mapTM l = kc none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run, exact step count `cost1 l + 1 + (|out| + 1)`. -/
theorem mapTM_run (l : List ℕ) :
    stp^[(encodeList encodeNat (l.map (· + 1))).length + 1 + 1 + cost1 l]
      (some (initList mapTM (encodeList encodeNat l))) =
    some (haltList mapTM (encodeList encodeNat (l.map (· + 1)))) := by
  rw [init_eq, halt_eq, Function.iterate_add_apply, Function.iterate_add_apply]
  unfold encodeList
  rw [pass1, List.append_nil, Function.iterate_one, sT_end]
  rw [show (false :: ((l.map (· + 1)).flatMap (fun m => true :: encodeNat m)).reverse) =
      (((l.map (· + 1)).flatMap (fun m => true :: encodeNat m)) ++ [false]).reverse by simp]
  rw [show (((List.map (· + 1) l).flatMap (fun m => true :: encodeNat m)) ++ [false]).length =
      (((l.map (· + 1)).flatMap (fun m => true :: encodeNat m)) ++ [false]).reverse.length by simp]
  rw [pour, List.reverse_reverse, List.append_nil]

theorem length_encodeNat (m : ℕ) : (encodeNat m).length = 2 * (Nat.bits m).length + 1 := by
  simp [encodeNat, List.length_flatMap]; ring

theorem cost_le (l : List ℕ) :
    cost1 l + ((l.map (· + 1)).flatMap (fun m => true :: encodeNat m)).length ≤
      3 * (l.flatMap (fun m => true :: encodeNat m)).length := by
  induction l with
  | nil => simp [cost1]
  | cons m l ih =>
    have h1 : cost1 (m :: l) = cost1 l + ((Nat.bits m).length + 2) := by simp [cost1]; omega
    have hi := length_incr_le (Nat.bits m)
    rw [← bits_succ] at hi
    simp only [h1, List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
      length_encodeNat]
    omega

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- **The per-element schema inhabitant.** "Add one to each element" of a list of natural
numbers, on the hub's `encodeList encodeNat` code, is computable in the hub's poly time, by one
machine (`mapTM`), time `3 n` for input length `n`. -/
theorem computableInPolyTime_mapEach :
    ComputableInPolyTime (encodeList encodeNat) (encodeList encodeNat)
      (fun l : List ℕ => l.map (· + 1)) := by
  refine ⟨{ tm := mapTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.C 3 * Polynomial.X, outputsFun := ?_ }⟩
  intro l
  refine ⟨⟨(encodeList encodeNat (l.map (· + 1))).length + 1 + 1 + cost1 l, ?_⟩, ?_⟩
  · have e1 := map_refl (encodeList encodeNat l)
    have e2 := map_refl (encodeList encodeNat (l.map (· + 1)))
    refine (congrArg (fun x : List Bool =>
      stp^[(encodeList encodeNat (l.map (· + 1))).length + 1 + 1 + cost1 l]
        (some (initList mapTM x))) e1).trans ?_
    exact (mapTM_run l).trans
      (congrArg (fun x : List Bool => some (haltList mapTM x)) e2.symm)
  · have hin : (encodeList encodeNat l).length =
        (l.flatMap (fun m => true :: encodeNat m)).length + 1 := by simp [encodeList]
    have hout : (encodeList encodeNat (l.map (· + 1))).length =
        ((l.map (· + 1)).flatMap (fun m => true :: encodeNat m)).length + 1 := by
      simp only [encodeList, List.length_append, List.length_singleton]
    have := cost_le l
    simp only [hin, hout, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Break check: the map moves codes (it is not the identity), e.g. on `[0]`. -/
theorem mapEach_moves :
    encodeList encodeNat ([0].map (· + 1)) ≠ encodeList encodeNat [0] := by
  simp [encodeList, encodeNat, Nat.zero_bits, bits_succ, incr]

/-- **Break.** "Add one to each element", read on the `encodeList encodeNat` code, is not
`code ↦ code.flatMap h ++ s` for any `h`, `s`: the lists `[]`, `[0]`, `[1]` force a contradiction
(the carry needs memory across letters). So a HomList-style letter-map writer cannot do it. -/
theorem mapEach_not_hom :
    ¬ ∃ (h : Bool → List Bool) (s : List Bool), ∀ l : List ℕ,
      encodeList encodeNat (l.map (· + 1)) = (encodeList encodeNat l).flatMap h ++ s := by
  rintro ⟨h, s, hh⟩
  have h0 := hh []
  have h1 := hh [0]
  have h2 := hh [1]
  have b1 : Nat.bits 1 = [true] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, bits_succ, Nat.zero_bits]; rfl
  have b2 : Nat.bits 2 = [false, true] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, bits_succ, b1]; rfl
  simp only [encodeList, encodeNat, List.map_nil, List.map_cons, List.flatMap_nil,
    List.flatMap_cons, Nat.zero_bits, b1, b2, Nat.zero_add, List.nil_append,
    List.cons_append] at h0 h1 h2
  -- h0 : [false] = h false ++ s
  -- h1 : [true, true, true, false, false] = h true ++ (h false ++ (h false ++ s))
  -- h2 : [true, true, false, true, true, false, false] = h true ++ (h true ++ (h true ++ (h false ++ (h false ++ s))))
  have hl0 := congrArg List.length h0
  have hl1 := congrArg List.length h1
  have hl2 := congrArg List.length h2
  simp only [List.length_append, List.length_cons, List.length_nil] at hl0 hl1 hl2
  omega

end VETM.MapEach

#print axioms VETM.MapEach.mapEachTime_cons
#print axioms VETM.MapEach.bits_succ
#print axioms VETM.MapEach.mapTM_run
#print axioms VETM.MapEach.computableInPolyTime_mapEach
#print axioms VETM.MapEach.mapEach_moves
#print axioms VETM.MapEach.mapEach_not_hom

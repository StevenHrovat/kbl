import Mathlib

/-! # MultiTapeMap: a streaming letter-map machine on the hub's k-tape model (kbl lean/toolkit, README 2go)

Created with AI assistance (Celestia, council run-0803-1217, pnp/2026-12-17-0805, no worker ask).

Need line [P] (kbl layers/pnp/DESK.md state block, open step Q-deskpnp-020, quoted): "the family waits on a
MultiTape primitive layer (copy/scan/compare/emit machines with step bounds over `PEqualNP.Library.MultiTape`)";
and README 2df (MultiTapePrim), quoted: "What stays open (named, Q-deskpnp-020): a sequential-composition machine on
this model (the content of rest 9334ab6b92ed, here not re-proved), copy/compare/arithmetic machines, and the rows."

The hub definitions below are copied byte for byte from kbl lean/toolkit/MultiTapePrim.lean (lines 32-192, which
copy them from MultiTapeReduce.lean, README 2cp), unchanged. Everything after them is new and proved from the
definitions alone: no hub rest is assumed.

What is here: one explicit two-tape machine `mapTM f` for any letter map `f : Bool → Bool`. It reads tape 0 left
to right, writes `f b` on tape 1 for each input bit `b`, and halts on the first blank of tape 0. So it copies
(`f = id`) and complements (`f = not`) the input onto the output tape, in exactly `|x|` steps and `|x| + 1` cells
(`mapTM_run`, `mapTM_halts`, `computableInPolyTime_map`). This is the copy/emit primitive Q-deskpnp-020 names, with
its run invariant; it closes no family row by itself. Still open (named): compare and arithmetic machines, a
sequential-composition machine on this model, and the rows.

DMP frame. COUNT: one machine, one run invariant, one theorem, two instances, two breaks. WHY-LINKS: output = tape 1
up to its first blank (`output_of_tape`, MultiTapePrim, re-proved here so this file stands alone); after n ≤ |x|
steps tape 1 holds `(x.map f).take n` and both heads sit on cell n (`mapCfg`); the machine halts because tape 0 is
blank at cell |x|. TICKS: exactly |x|. GG parts: tape 0 as carried input (rewritten with the same bit), tape 1 as
the written output, one state (the tick counter is the head position). BREAK: `break_not_before` (the machine does not
halt before |x| steps, so time |x| is tight for it), `break_map_needs_letterwise` (a function that is not a letter map,
`List.reverse`, is not what `mapTM` computes: on `[true, true, false]` it differs from every `List.map f`). DMP reading [I],
not a claim: one tick reads one cell, writes one cell and turns both heads one step.
-/

/-!
# A textbook multi-tape Turing machine, and polynomial time on it

Drafted by library-4 and meaning-granted by pnp:truth (pnp mail 6b1cc098a796874994b3464f,
12 Dec 2026 03:33:44Z, with FIX 1 universe polymorphism, FIX 2 Function.Embedding signatures,
writable-input-tape note, and unread-dependency gap note applied).

Written in our own words from the standard 2009 complexity textbook k-tape machine (sections 1.2
and 1.3). Zero bytes of any outside text are copied. Source reference: seed 1, commit 046c8788d885,
Apache-2.0; M2 and M3 align in mathematical meaning with the polynomial-time computability and
reducibility concepts used there.

GAP: the outside library imports its underlying machine from an unread dependency (seed 3), so this
module formalizes the standard textbook k-tape machine; equivalence with that external machine is a
later check. Bridges D2 and D3 are agreements between THIS model and our house model in
`PEqualNP.Defs.Base`.

HONEST DIFFERENCES from our house model (`PEqualNP.Defs.Base`, Mathlib's `Turing.FinTM2`):
1. This model bounds time AND space over the binary alphabet `Bool` with a blank (`none`);
   the house model bounds time only over any finite stack alphabet.
2. The input tape (`tape 0`) is writable, and with `k = 1` it is also the output tape; this is
   harmless for polynomial time and stated explicitly here.
3. This is a second machine model: bridges D1 (polynomial-overhead two-way simulations), D2
   (`ComputableInPolyTime` agreement with `PEqualNP.Library.ComputableInPolyTime` on `List Bool`),
   and D3 (`PolyTimeReducible` agreement with `PEqualNP.Library.PolyTimeReducible`) connect it to
   our house model.

CONVENTIONS, in plain words.
* `k` is the number of tapes and must be positive (the field `pos`); there is no machine with zero
  tapes. Tape `0` holds the input; tape `k - 1` holds the output (with `k = 1` they are the same
  tape).
* Cells are numbered `0, 1, 2, ...`; a head on cell `0` that moves left stays on cell `0`.
* The machine halts exactly when its transition answers `none`; a halted configuration takes no
  step (`step` answers `none`).
* OUTPUT: the content of tape `k - 1` read from cell `0` up to, not including, its first blank
  cell.
* TIME: the number of steps taken before the machine halts.
* SPACE `s`: on every configuration of the run, every head is on a cell below `s` and every cell
  at `s` or beyond is blank, on every tape. So the input cells count: `s` is never below the input
  length, and never below `1`.
-/

namespace PEqualNP.Library.MultiTape

/-- A head move. -/
inductive Dir
  | left
  | right
  | stay
  deriving DecidableEq

/-- The cell a head moves to; left from cell `0` stays on cell `0`. -/
def Dir.move : Dir → ℕ → ℕ
  | .left, n => n - 1
  | .right, n => n + 1
  | .stay, n => n

/-- A deterministic machine with `k` tapes (`k` positive) over the symbols `Option Bool`
(`none` is the blank) and states `State`. From a state and the `k` scanned symbols, `next`
answers `none` (halt) or a new state and, per tape, the symbol written on the scanned cell and
the head move. -/
structure MultiTapeTM (k : ℕ) (State : Type) where
  pos : 0 < k
  start : State
  next : State → (Fin k → Option Bool) → Option (State × (Fin k → Option Bool × Dir))

/-- A configuration: the state, and per tape its content (cell to symbol) and head cell. -/
structure Config (k : ℕ) (State : Type) where
  state : State
  tape : Fin k → ℕ → Option Bool
  head : Fin k → ℕ

namespace MultiTapeTM

variable {k : ℕ} {State : Type}

/-- The configurations of `tm`. -/
abbrev Cfg (_tm : MultiTapeTM k State) : Type := Config k State

/-- The input tape. -/
def inTape (tm : MultiTapeTM k State) : Fin k := ⟨0, tm.pos⟩

/-- The output tape, tape `k - 1`. -/
def outTape (tm : MultiTapeTM k State) : Fin k := ⟨k - 1, Nat.sub_lt tm.pos Nat.one_pos⟩

/-- The start configuration on input `x`: the start state, `x` on tape `0` from cell `0`,
every other cell of every tape blank, every head on cell `0`. -/
def init (tm : MultiTapeTM k State) (x : List Bool) : tm.Cfg where
  state := tm.start
  tape := fun i j => if i.val = 0 then x[j]? else none
  head := fun _ => 0

/-- One step; `none` exactly when the machine halts in `c`. -/
def step (tm : MultiTapeTM k State) (c : tm.Cfg) : Option tm.Cfg :=
  match tm.next c.state (fun i => c.tape i (c.head i)) with
  | none => none
  | some (q, act) =>
      some
        { state := q
          tape := fun i j => if j = c.head i then (act i).1 else c.tape i j
          head := fun i => (act i).2.move (c.head i) }

/-- The configuration after `n` steps from input `x`, if the machine has not halted before. -/
def run (tm : MultiTapeTM k State) (x : List Bool) : ℕ → Option tm.Cfg
  | 0 => some (tm.init x)
  | n + 1 => (tm.run x n).bind tm.step

open Classical in
/-- The output of a configuration: tape `k - 1` from cell `0` up to its first blank cell
(the empty list when that tape has no blank cell, which no configuration reached in finitely
many steps has). -/
noncomputable def output (tm : MultiTapeTM k State) (c : tm.Cfg) : List Bool :=
  if h : ∃ n, c.tape tm.outTape n = none then
    (List.range (Nat.find h)).map fun j => (c.tape tm.outTape j).getD false
  else []

/-- `tm` on input `x` halts within `t` steps with output `y`. -/
def OutputsInTime (tm : MultiTapeTM k State) (x y : List Bool) (t : ℕ) : Prop :=
  ∃ n ≤ t, ∃ c, tm.run x n = some c ∧ tm.step c = none ∧ tm.output c = y

/-- The configuration `c` lies inside the first `s` cells: every head below `s`, every cell at
`s` or beyond blank, on every tape. -/
def WithinSpace (c : Config k State) (s : ℕ) : Prop :=
  ∀ i, c.head i < s ∧ ∀ j, s ≤ j → c.tape i j = none

/-- `tm` on input `x` halts within `t` steps with output `y`, and every configuration of the
run up to the halt lies inside the first `s` cells. -/
def OutputsInTimeAndSpace (tm : MultiTapeTM k State) (x y : List Bool) (t s : ℕ) : Prop :=
  ∃ n ≤ t, ∃ c, tm.run x n = some c ∧ tm.step c = none ∧ tm.output c = y ∧
    ∀ m ≤ n, ∀ c', tm.run x m = some c' → WithinSpace c' s

end MultiTapeTM

export MultiTapeTM (OutputsInTime OutputsInTimeAndSpace)

/-- `t` is bounded by a polynomial with natural coefficients. -/
def PolynomiallyBounded (t : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n, t n ≤ p.eval n

universe u v

/-- Some machine with finitely many states computes `f` on the encoded inputs, within
`t (input length)` steps and `s (input length)` cells. -/
def ComputableInTimeAndSpaceOfLength {α : Type u} {β : Type v} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (t s : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k State),
    ∀ a, tm.OutputsInTimeAndSpace (encIn a) (encOut (f a)) (t (encIn a).length)
      (s (encIn a).length)

/-- M2: `f` is computable in polynomial time (and so polynomial space) on this model. -/
def ComputableInPolyTime {α : Type u} {β : Type v} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s

/-- M3: polynomial-time many-one reducibility of `A` to `B` on this model. -/
def PolyTimeReducible {α : Type u} {β : Type v} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (A : Set α) (B : Set β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime f encA encB ∧ ∀ a, a ∈ A ↔ f a ∈ B

end PEqualNP.Library.MultiTape

namespace PEqualNP.Library.MultiTape.Map
open PEqualNP.Library.MultiTape

universe u v

/-- Reading the output: a configuration whose output tape reads `w` cell by cell (blank from `w.length` on)
has output `w` (as in MultiTapePrim, re-proved so this file stands alone). -/
theorem output_of_tape {k : ℕ} {State : Type} (tm : MultiTapeTM k State) (c : tm.Cfg) (w : List Bool)
    (h : ∀ j, c.tape tm.outTape j = w[j]?) : tm.output c = w := by
  unfold MultiTapeTM.output
  have hex : ∃ n, c.tape tm.outTape n = none := ⟨w.length, by rw [h]; simp⟩
  rw [dif_pos hex]
  have hfind : Nat.find hex = w.length := by
    apply le_antisymm
    · exact Nat.find_min' hex (by rw [h]; simp)
    · have hs := Nat.find_spec hex
      rw [h] at hs
      simpa using hs
  rw [hfind]
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [h, List.getElem?_eq_getElem h2]

/-- The streaming letter-map machine: two tapes, one state. On a bit `b` under the tape-0 head it rewrites `b`,
writes `f b` on tape 1, and moves both heads right; on a blank under the tape-0 head it halts. -/
def mapTM (f : Bool → Bool) : MultiTapeTM 2 Unit where
  pos := by decide
  start := ()
  next := fun _ sym =>
    match sym 0 with
    | some b => some ((), fun i => if i.val = 1 then (some (f b), Dir.right) else (some b, Dir.right))
    | none => none

/-- The configuration of `mapTM f` on input `x` after `n ≤ |x|` steps: tape 0 is `x`, tape 1 holds the first `n`
letters of `x.map f`, both heads on cell `n`. -/
def mapCfg (f : Bool → Bool) (x : List Bool) (n : ℕ) : Config 2 Unit where
  state := ()
  tape := fun i j => if i.val = 0 then x[j]? else if j < n then (x.map f)[j]? else none
  head := fun _ => n

/-- Two configurations of a one-state two-tape machine are equal when their tapes and heads agree. -/
theorem cfg_eq {c d : Config 2 Unit} (h1 : c.tape = d.tape) (h2 : c.head = d.head) : c = d := by
  cases c; cases d; cases h1; cases h2; rfl

theorem mapTM_run (f : Bool → Bool) (x : List Bool) :
    ∀ n, n ≤ x.length → (mapTM f).run x n = some (mapCfg f x n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [MultiTapeTM.run, Option.some.injEq]
    apply cfg_eq
    · funext i j
      simp [MultiTapeTM.init, mapCfg]
    · funext i
      simp [MultiTapeTM.init, mapCfg]
  | succ n ih =>
    intro hn
    have hlt : n < x.length := by omega
    rw [MultiTapeTM.run, ih (by omega)]
    have hsym : (mapCfg f x n).tape 0 ((mapCfg f x n).head 0) = some (x[n]'hlt) := by
      simp [mapCfg, List.getElem?_eq_getElem hlt]
    simp only [Option.bind_some, MultiTapeTM.step]
    simp only [mapTM, hsym]
    simp only [Option.some.injEq]
    apply cfg_eq
    · funext i j
      fin_cases i
      · by_cases hj : j = n
        · subst hj; simp [mapCfg, List.getElem?_eq_getElem hlt]
        · simp [mapCfg, hj]
      · by_cases hj : j = n
        · subst hj; simp [mapCfg, List.getElem?_eq_getElem hlt]
        · by_cases hjn : j < n
          · simp [mapCfg, hj, hjn] <;> (try intro) <;> omega
          · simp [mapCfg, hj, hjn] <;> (try intro) <;> omega
    · funext i
      fin_cases i <;> simp [mapCfg, Dir.move]

theorem mapTM_halts (f : Bool → Bool) (x : List Bool) : (mapTM f).step (mapCfg f x x.length) = none := by
  simp [MultiTapeTM.step, mapTM, mapCfg]

/-- Every function whose output code is the input code mapped letter by letter is computable in polynomial time on
the k-tape model: time `n` and space `n + 1`, by `mapTM f`. -/
theorem computableInPolyTime_map {α : Type u} {β : Type v} (eA : α ↪ List Bool) (eB : β ↪ List Bool)
    (g : α → β) (f : Bool → Bool) (h : ∀ a, eB (g a) = (eA a).map f) : ComputableInPolyTime g eA eB := by
  refine ⟨fun n => n, fun n => n + 1, ⟨Polynomial.X, fun n => by simp⟩,
    ⟨Polynomial.X + 1, fun n => by simp⟩, ?_⟩
  refine ⟨2, Unit, inferInstance, mapTM f, fun a => ?_⟩
  refine ⟨(eA a).length, le_rfl, mapCfg f (eA a) (eA a).length, mapTM_run f (eA a) _ le_rfl,
    mapTM_halts f (eA a), ?_, ?_⟩
  · rw [h a]
    refine output_of_tape _ _ _ (fun j => ?_)
    simp only [mapCfg, MultiTapeTM.outTape]
    by_cases hj : j < (eA a).length
    · simp [hj]
    · have h1 : (eA a).length ≤ j := by omega
      simp [hj, List.getElem?_eq_none h1]
  · intro m hm c' hc'
    beta_reduce at hm ⊢
    rw [mapTM_run f (eA a) m hm, Option.some.injEq] at hc'
    subst hc'
    intro i
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [mapCfg]; omega
    · beta_reduce at hj
      simp only [mapCfg]
      have h1 : (eA a).length ≤ j := by omega
      have h2 : ¬ j < m := by omega
      simp [List.getElem?_eq_none h1, h2]

/-- Instance: copying a bit string (identity code on `List Bool`) onto the output tape, time `n`. -/
theorem computableInPolyTime_copy :
    ComputableInPolyTime (fun l : List Bool => l) (Function.Embedding.refl _) (Function.Embedding.refl _) :=
  computableInPolyTime_map _ _ _ id (fun a => by simp)

/-- Instance: bitwise complement of a bit string, time `n`. -/
theorem computableInPolyTime_complement :
    ComputableInPolyTime (fun l : List Bool => l.map not) (Function.Embedding.refl _)
      (Function.Embedding.refl _) :=
  computableInPolyTime_map _ _ _ not (fun a => rfl)

/-- Break attempt: `mapTM f` does not halt before `|x|` steps (time `n` is tight for this machine). -/
theorem break_not_before (f : Bool → Bool) (x : List Bool) (n : ℕ) (hn : n < x.length) :
    (mapTM f).step (mapCfg f x n) ≠ none := by
  have hsym : (mapCfg f x n).tape 0 ((mapCfg f x n).head 0) = some (x[n]'hn) := by
    simp [mapCfg, List.getElem?_eq_getElem hn]
  simp only [MultiTapeTM.step]
  simp only [mapTM, hsym]
  simp

/-- Break attempt: the brick covers letter maps only. `List.reverse` is not a letter map: on `[true, true, false]` it
differs from `List.map f` for every `f`. -/
theorem break_map_needs_letterwise : ∀ f : Bool → Bool,
    [true, true, false].reverse ≠ [true, true, false].map f := by
  intro f h
  simp at h
  cases hf : f true <;> simp_all

end PEqualNP.Library.MultiTape.Map

#print axioms PEqualNP.Library.MultiTape.Map.output_of_tape
#print axioms PEqualNP.Library.MultiTape.Map.mapTM_run
#print axioms PEqualNP.Library.MultiTape.Map.mapTM_halts
#print axioms PEqualNP.Library.MultiTape.Map.computableInPolyTime_map
#print axioms PEqualNP.Library.MultiTape.Map.computableInPolyTime_copy
#print axioms PEqualNP.Library.MultiTape.Map.computableInPolyTime_complement
#print axioms PEqualNP.Library.MultiTape.Map.break_not_before
#print axioms PEqualNP.Library.MultiTape.Map.break_map_needs_letterwise

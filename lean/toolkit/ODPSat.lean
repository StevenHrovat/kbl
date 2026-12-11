import Init
import ODP

/-!
# L-alg-001 for SAT: Levin search-to-decision as an ODP run

`ODP.lean` is the prelude (Layer 1: `Pressing`, `Pressing.pressed`, `Minting`,
`L_alg_001`). This module does not change it and does not import Mathlib.
It instantiates that pressing for SAT.

Levin's search-to-decision reduction is one press run. A decider is one CHECK
(the quarter-turn) of the PIQ `Satisfiable φ`: given a partial assignment, it
reports whether that prefix still extends to a satisfying assignment. One tick
pins the next unassigned variable to the phase consistent with that CHECK
(`+` if the decider accepts the positive phase, `−` otherwise). The
configuration hash is the count of unassigned variables, so it drops by one on
every unpassed step. Minting reads a passed CHECK as the satisfying assignment,
a list of signed LINKs (the GG ANSWER).

`L_alg_001` then says: when the PIQ holds, a satisfying assignment is reached
in at most `n` ticks, `n` the number of Boolean variables.
-/

open ODP (Minting SignedLink)

namespace ODPSat

/-! ## SAT: a CNF over finitely many Boolean variables -/

/-- A Boolean variable, one of `n`. -/
abbrev Var (n : Nat) := Fin n

/-- A literal. `phase = true` is the signed phase `+`; `phase = false` is `−`. -/
structure Literal (n : Nat) where
  var : Var n
  phase : Bool

/-- A clause is a finite disjunction of literals. -/
abbrev Clause (n : Nat) := List (Literal n)

/-- A CNF formula: a finite conjunction of clauses over `n` Boolean variables.
The variable set is finite (`Fin n`), which is what the pressing's hash counts. -/
structure CNF (n : Nat) where
  clauses : List (Clause n)

/-- Whether literal `l` holds in assignment `a`. The literal's phase is a signed LINK. -/
def litHolds {n : Nat} (a : Var n → Bool) (l : Literal n) : Bool :=
  a l.var == l.phase

/-- A clause holds when some literal in it holds. The empty clause holds in no assignment. -/
def clauseHolds {n : Nat} (a : Var n → Bool) : Clause n → Bool
  | [] => false
  | l :: ls => litHolds a l || clauseHolds a ls

/-- Every clause of a list holds. The empty list holds: an empty conjunction is true. -/
def clausesHold {n : Nat} (a : Var n → Bool) : List (Clause n) → Bool
  | [] => true
  | c :: cs => clauseHolds a c && clausesHold a cs

/-- The CNF holds in `a` when every clause holds. -/
def cnfHolds {n : Nat} (a : Var n → Bool) (φ : CNF n) : Bool :=
  clausesHold a φ.clauses

/-- The PIQ of this problem: `φ` is satisfiable. Fixed in truth value, collapsed
by a CHECK into a signed LINK only once a pressing passes. -/
def Satisfiable {n : Nat} (φ : CNF n) : Prop :=
  ∃ a : Var n → Bool, cnfHolds a φ = true

/-! ## Prefixes: the assigned variables, in order `0, 1, …` -/

/-- Read bit `i` of a prefix. Past the end reads as `false`; a complete prefix
never asks past the end. -/
def readAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i + 1 => readAt bs i

/-- The assignment named by a prefix. Unassigned indices read as `false`. -/
def read {n : Nat} (bits : List Bool) : Var n → Bool :=
  fun i => readAt bits i.val

/-- `a` agrees with the prefix `bits` on every assigned variable. -/
def Agrees {n : Nat} (a : Var n → Bool) (bits : List Bool) : Prop :=
  ∀ i : Var n, i.val < bits.length → a i = readAt bits i.val

theorem length_append_singleton {α : Type} (l : List α) (a : α) :
    (l ++ [a]).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons _ tl ih =>
    -- `(hd :: tl) ++ [a]` is `hd :: (tl ++ [a])`, so both sides grow by one.
    change (tl ++ [a]).length + 1 = tl.length + 1 + 1
    rw [ih]

theorem readAt_append_lt (bits : List Bool) (b : Bool) (i : Nat) (hi : i < bits.length) :
    readAt (bits ++ [b]) i = readAt bits i := by
  induction bits generalizing i with
  | nil => cases hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j =>
      exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem readAt_append_last (bits : List Bool) (b : Bool) :
    readAt (bits ++ [b]) bits.length = b := by
  induction bits with
  | nil => rfl
  | cons _ tl ih =>
    change readAt (tl ++ [b]) tl.length = b
    exact ih

/-- Pinning phase `b` onto a prefix keeps every previously agreed bit, and the
new bit is `b`. -/
theorem agrees_append {n : Nat} {a : Var n → Bool} {bits : List Bool} {b : Bool}
    (hlen : bits.length < n) (h : Agrees a bits)
    (hb : a ⟨bits.length, hlen⟩ = b) :
    Agrees a (bits ++ [b]) := by
  intro i hi
  have hlenA : (bits ++ [b]).length = bits.length + 1 := length_append_singleton bits b
  have hi' : i.val < bits.length + 1 := by
    rw [← hlenA]
    exact hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt | heq
  · rw [readAt_append_lt bits b i.val hlt]
    exact h i hlt
  · -- `i` is the newly pinned variable.
    have hiFin : i = ⟨bits.length, hlen⟩ := Fin.ext heq
    rw [hiFin, hb]
    exact (readAt_append_last bits b).symm

theorem pin_length_le {n : Nat} {bits : List Bool} (b : Bool) (h : bits.length < n) :
    (bits ++ [b]).length ≤ n := by
  rw [length_append_singleton]
  exact Nat.succ_le_of_lt h

/-! ## The decider: one CHECK of the PIQ -/

/-- A decider for the PIQ `Satisfiable`.

`sat? φ bits` is one CHECK (the quarter-turn) of "does this prefix still extend
to a satisfying assignment?". `correct` says the CHECK reports `true` exactly
then. Levin's search does not look inside the decider. It only pins, at each
tick, the phase the decider's CHECK accepts.
-/
structure Decider (n : Nat) where
  sat? : CNF n → List Bool → Bool
  correct :
    ∀ (φ : CNF n) (bits : List Bool),
      bits.length ≤ n →
      (sat? φ bits = true ↔ ∃ a : Var n → Bool, Agrees a bits ∧ cnfHolds a φ = true)

/-- The phase the decider assigns to the next variable.

This is Levin's query. Extend the prefix by the positive phase `+` (`true`) and
CHECK. If the decider reports yes, pin `+`. If it reports no, the soundness
proof below shows the negative phase `−` is the one that stays viable. The
pinned Bool is a signed LINK: `true` is `+`, `false` is `−`.
-/
def Decider.phase (D : Decider n) (φ : CNF n) (bits : List Bool) : Bool :=
  D.sat? φ (bits ++ [true])

/-- The phase `D.phase` reports is consistent with the PIQ: a satisfiable prefix
that still has an unassigned variable stays satisfiable after the pin. -/
theorem phase_sound {n : Nat} (D : Decider n) (φ : CNF n) (bits : List Bool)
    (hlen : bits.length < n)
    (hext : ∃ a : Var n → Bool, Agrees a bits ∧ cnfHolds a φ = true) :
    ∃ a : Var n → Bool,
      Agrees a (bits ++ [D.phase φ bits]) ∧ cnfHolds a φ = true := by
  have hpin : (bits ++ [true]).length ≤ n := pin_length_le true hlen
  cases hp : D.phase φ bits with
  | true =>
    -- `cases` has already rewritten the pinned phase to `+`.
    have hsat : D.sat? φ (bits ++ [true]) = true := by
      unfold Decider.phase at hp
      exact hp
    exact (D.correct φ (bits ++ [true]) hpin).mp hsat
  | false =>
    rcases hext with ⟨a, hagree, hholds⟩
    have ha : a ⟨bits.length, hlen⟩ = false := by
      cases hai : a ⟨bits.length, hlen⟩ with
      | false => rfl
      | true =>
        -- The witness itself takes phase `+`, so the decider's CHECK must
        -- accept `+`. That contradicts the branch, where the phase is `−`.
        have hsat : D.sat? φ (bits ++ [true]) = true :=
          (D.correct φ (bits ++ [true]) hpin).mpr
            ⟨a, agrees_append hlen hagree hai, hholds⟩
        have hphase : D.phase φ bits = true := by
          unfold Decider.phase
          exact hsat
        have : true = false := hphase.symm.trans hp
        cases this
    exact ⟨a, agrees_append hlen hagree ha, hholds⟩

/-! ## The pressing -/

/-- One configuration of the SAT pressing: the formula is fixed (the PIQ instance)
and `bits` is the prefix pinned so far. `ext` is the invariant that the prefix
still extends to a satisfying assignment, which is what the decider's CHECK
maintains. -/
structure SearchCfg (n : Nat) (φ : CNF n) where
  bits : List Bool
  length_le : bits.length ≤ n
  ext : ∃ a : Var n → Bool, Agrees a bits ∧ cnfHolds a φ = true

/-- The rehearsal starts from the empty prefix. It is a legal configuration
exactly when the PIQ `Satisfiable φ` holds. -/
def SearchCfg.empty {n : Nat} (φ : CNF n) (hφ : Satisfiable φ) : SearchCfg n φ where
  bits := []
  length_le := Nat.zero_le n
  ext := by
    rcases hφ with ⟨a, ha⟩
    exact ⟨a, (fun i hi => absurd hi (Nat.not_lt_zero i.val)), ha⟩

/-- The CHECK of a configuration (the quarter-turn).

It passes when the prefix is complete and the decider reports that this complete
assignment satisfies `φ`. Under the pressing invariant that report is exactly
"these bits are a satisfying assignment". A budget that runs out with the CHECK
still false is `ODP.SearchedHitsZero`, never a signed negative LINK.
-/
def check {n : Nat} (D : Decider n) (φ : CNF n) (s : SearchCfg n φ) : Bool :=
  decide (s.bits.length = n) && D.sat? φ s.bits

/-- One rehearsal step. If a variable is still unassigned, pin the next one
(`bits.length`) to the phase the decider reports. A complete configuration stays. -/
def step {n : Nat} (D : Decider n) (φ : CNF n) (s : SearchCfg n φ) : SearchCfg n φ :=
  if h : s.bits.length < n then
    { bits := s.bits ++ [D.phase φ s.bits]
      length_le := pin_length_le (D.phase φ s.bits) h
      ext := phase_sound D φ s.bits h s.ext }
  else
    s

theorem step_bits_of_lt {n : Nat} (D : Decider n) (φ : CNF n)
    (s : SearchCfg n φ) (h : s.bits.length < n) :
    (step D φ s).bits = s.bits ++ [D.phase φ s.bits] := by
  unfold step
  split
  · rfl
  · rename_i hnot
    exact absurd h hnot

theorem step_length_of_lt {n : Nat} (D : Decider n) (φ : CNF n)
    (s : SearchCfg n φ) (h : s.bits.length < n) :
    (step D φ s).bits.length = s.bits.length + 1 := by
  rw [step_bits_of_lt D φ s h]
  exact length_append_singleton _ _

/-- Configuration hash: the number of variables still unassigned. -/
def unassigned {n : Nat} {φ : CNF n} (s : SearchCfg n φ) : Nat :=
  n - s.bits.length

/-- `n - (m + 1) < n - m` whenever `m < n`. One pin removes one unassigned variable. -/
theorem sub_succ_lt {n m : Nat} (h : m < n) : n - (m + 1) < n - m := by
  induction n generalizing m with
  | zero =>
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    cases m with
    | zero =>
      rw [Nat.sub_succ, Nat.sub_zero, Nat.pred_succ]
      exact Nat.lt_succ_self n
    | succ m =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact ih (Nat.lt_of_succ_lt_succ h)

/-- An unpassed step drops the hash. While the CHECK has not passed, some
variable is still unassigned, and the step pins exactly one, so the count of
unassigned variables falls by one. -/
theorem levin_press_desc {n : Nat} (D : Decider n) (φ : CNF n) :
    ∀ s : SearchCfg n φ, check D φ s = false → unassigned (step D φ s) < unassigned s := by
  intro s hc
  rcases Nat.lt_or_eq_of_le s.length_le with hlt | hlen
  · unfold unassigned
    rw [step_length_of_lt D φ s hlt]
    exact sub_succ_lt hlt
  · exfalso
    rcases s.ext with ⟨a, hagree, hholds⟩
    have hsat : D.sat? φ s.bits = true :=
      (D.correct φ s.bits s.length_le).mpr ⟨a, hagree, hholds⟩
    have hc' : check D φ s = true := by
      show (decide (s.bits.length = n) && D.sat? φ s.bits) = true
      rw [decide_eq_true hlen, hsat]
      rfl
    rw [hc'] at hc
    cases hc

/-- The Levin pressing. `step` pins one phase, `hash` counts unassigned
variables, `check` is the decider's report of a complete satisfying assignment,
and `press_desc` is the drop proved above. -/
def levinPressing {n : Nat} (D : Decider n) (φ : CNF n) : ODP.Pressing (SearchCfg n φ) where
  step := step D φ
  hash := unassigned
  check := check D φ
  press_desc := levin_press_desc D φ

theorem hash_empty {n : Nat} (D : Decider n) (φ : CNF n) (hφ : Satisfiable φ) :
    (levinPressing D φ).hash (SearchCfg.empty φ hφ) = n := rfl

/-! ## Reading a complete prefix back as an assignment -/

theorem litHolds_congr {n : Nat} {a b : Var n → Bool} (h : ∀ i, a i = b i) (l : Literal n) :
    litHolds a l = litHolds b l := by
  rw [litHolds, litHolds, h l.var]

theorem clauseHolds_congr {n : Nat} {a b : Var n → Bool} (h : ∀ i, a i = b i) :
    ∀ c : Clause n, clauseHolds a c = clauseHolds b c
  | [] => rfl
  | l :: ls => by
    rw [clauseHolds, clauseHolds, litHolds_congr h l, clauseHolds_congr h ls]

theorem clausesHold_congr {n : Nat} {a b : Var n → Bool} (h : ∀ i, a i = b i) :
    ∀ cs : List (Clause n), clausesHold a cs = clausesHold b cs
  | [] => rfl
  | c :: cs => by
    rw [clausesHold, clausesHold, clauseHolds_congr h c, clausesHold_congr h cs]

theorem cnfHolds_congr {n : Nat} {a b : Var n → Bool} (h : ∀ i, a i = b i) (φ : CNF n) :
    cnfHolds a φ = cnfHolds b φ :=
  clausesHold_congr h φ.clauses

theorem agrees_complete {n : Nat} {a : Var n → Bool} {bits : List Bool}
    (h : Agrees a bits) (hlen : bits.length = n) :
    ∀ i, a i = read bits i := by
  intro i
  have hi : i.val < bits.length := by
    rw [hlen]
    exact i.isLt
  exact h i hi

/-- A pressed configuration is a witness when every variable has been pinned and
the bits satisfy the CNF. That assignment is what minting reads off the CHECK. -/
def IsWitness {n : Nat} (φ : CNF n) (s : SearchCfg n φ) : Prop :=
  s.bits.length = n ∧ cnfHolds (read s.bits) φ = true

/-- Minting: a passed CHECK is already the satisfying assignment. No second search. -/
theorem levin_minting {n : Nat} (D : Decider n) (φ : CNF n) :
    Minting (levinPressing D φ) (IsWitness φ) := by
  intro s hc
  -- The pressing's CHECK is the completeness test conjoined with the decider's report.
  -- Parentheses matter: `&&` binds looser than `=`.
  have hred : (levinPressing D φ).check s =
      (decide (s.bits.length = n) && D.sat? φ s.bits) := rfl
  rw [hred] at hc
  cases hdec : decide (s.bits.length = n) with
  | false =>
    rw [hdec] at hc
    cases hsatb : D.sat? φ s.bits with
    | false =>
      rw [hsatb] at hc
      cases hc
    | true =>
      rw [hsatb] at hc
      cases hc
  | true =>
    rw [hdec] at hc
    -- `true && sat?` is `sat?`, so the passed CHECK is the decider's report.
    have hlen : s.bits.length = n := of_decide_eq_true hdec
    rcases (D.correct φ s.bits s.length_le).mp hc with ⟨a, hagree, hholds⟩
    refine ⟨hlen, ?_⟩
    rw [← cnfHolds_congr (agrees_complete hagree hlen)]
    exact hholds

/-- The configuration after `t` presses, starting from the empty prefix. -/
def pressed {n : Nat} (D : Decider n) (φ : CNF n) (hφ : Satisfiable φ) (t : Nat) :
    SearchCfg n φ :=
  (levinPressing D φ).press^[t] (SearchCfg.empty φ hφ)

/-- **Levin search-to-decision, as an ODP run (L-alg-001).**

Given a decider, and the PIQ `Satisfiable φ`, pressing reaches a complete
satisfying assignment in at most `n` ticks, where `n` is the number of Boolean
variables.

One tick is one press: one CHECK (the quarter-turn) of the decider, then one pin
of the phase it reports. The bound is the starting configuration hash, the count
of unassigned variables. The proof is `L_alg_001`: `Pressing.pressed` supplies
the passing CHECK, and minting reads it as the assignment (the GG ANSWER).
-/
theorem levin_search_to_decision
    {n : Nat} (D : Decider n) (φ : CNF n) (hφ : Satisfiable φ) :
    ∃ t, t ≤ n ∧
      (levinPressing D φ).check (pressed D φ hφ t) = true ∧
      (pressed D φ hφ t).bits.length = n ∧
      cnfHolds (read (pressed D φ hφ t).bits) φ = true := by
  obtain ⟨t, ht, hc, hw⟩ :=
    ODP.L_alg_001 (levinPressing D φ) (levin_minting D φ) (SearchCfg.empty φ hφ)
  have ht' : t ≤ n := by
    rw [hash_empty D φ hφ] at ht
    exact ht
  exact ⟨t, ht', hc, hw.1, hw.2⟩

/-! ## Signed LINKs: the minted assignment -/

/-- The signed LINK of one pinned phase. `true` is `+` (`SignedLink.pos`);
`false` is `−` (`SignedLink.neg`). -/
def signedLink (b : Bool) : SignedLink :=
  if b then SignedLink.pos else SignedLink.neg

/-- The GG ANSWER minted from a prefix: one signed LINK per pinned variable,
in variable order. -/
def mintedLinks : List Bool → List SignedLink
  | [] => []
  | b :: bs => signedLink b :: mintedLinks bs

theorem length_mintedLinks : ∀ bits : List Bool, (mintedLinks bits).length = bits.length
  | [] => rfl
  | _ :: bs => by
    show (mintedLinks bs).length + 1 = bs.length + 1
    rw [length_mintedLinks bs]

/-- Minting writes `n` signed LINKs, and those bits satisfy the CNF. -/
theorem levin_mints_signed_links
    {n : Nat} (D : Decider n) (φ : CNF n) (hφ : Satisfiable φ) :
    ∃ t, t ≤ n ∧
      (mintedLinks (pressed D φ hφ t).bits).length = n ∧
      cnfHolds (read (pressed D φ hφ t).bits) φ = true := by
  obtain ⟨t, ht, _, hlen, hsat⟩ := levin_search_to_decision D φ hφ
  refine ⟨t, ht, ?_, hsat⟩
  rw [length_mintedLinks, hlen]

/-! ## PolyPressingSAT: the polynomial tick account of this pressing

Concrete for the Levin instance. Not an inhabitant of `ODP.PolyPressingSAT`,
which is the unconstructed Layer-2 schema in the prelude, and not a proof that
SAT is decidable in polynomial time. See the TODO below.
-/

/-- Number of literal occurrences. -/
def occs {n : Nat} : List (Clause n) → Nat
  | [] => 0
  | c :: cs => c.length + occs cs

/-- Input size of a CNF: the variable count, plus the literal occurrences, plus one.
The configuration hash is a separate measure. This is the size the tick budget
is taken in. -/
def CNF.inputSize {n : Nat} (φ : CNF n) : Nat :=
  n + occs φ.clauses + 1

theorem n_le_inputSize {n : Nat} (φ : CNF n) : n ≤ φ.inputSize :=
  Nat.le_add_right n (occs φ.clauses + 1)

theorem unassigned_le (n m : Nat) : n - m ≤ n := by
  induction m with
  | zero =>
    rw [Nat.sub_zero]
    exact Nat.le_refl n
  | succ m ih =>
    rw [Nat.sub_succ]
    exact Nat.le_trans (Nat.pred_le (n - m)) ih

/-- `a ^ 1 = a`, from `Nat.pow_succ`, `Nat.pow_zero`, and `Nat.one_mul`. -/
theorem pow_one_self (a : Nat) : a ^ 1 = a := by
  rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

/-- Ticks charged for one step: one pass over the input (the CHECK reads the
formula) plus one tick to pin the phase. A constant in the configuration, a
polynomial in the input size. -/
def stepTicks {n : Nat} (φ : CNF n) : Nat :=
  φ.inputSize + 1

theorem stepTicks_poly {n : Nat} (φ : CNF n) :
    stepTicks φ ≤ 1 * (φ.inputSize + 1) ^ 1 := by
  rw [stepTicks, pow_one_self, Nat.one_mul]
  exact Nat.le_refl _

theorem hash_poly_bound {n : Nat} (φ : CNF n) (m : Nat) :
    n - m ≤ 1 * (φ.inputSize + 1) ^ 1 := by
  rw [pow_one_self, Nat.one_mul]
  exact Nat.le_trans (unassigned_le n m)
    (Nat.le_trans (n_le_inputSize φ) (Nat.le_add_right (φ.inputSize) 1))

/-- **PolyPressingSAT**, for the Levin pressing.

`stepCost` is the per-step tick budget, polynomial in the input size.
`hash` — the count of unassigned variables, starting at `n` on the empty
prefix — is polynomially bounded in the input size. `Pressing.pressed` therefore
reaches a passing CHECK within polynomially many of these ticks, as an ODP
account. The decider is an oracle of that account: this structure does not
identify the charge with the decider's Turing-machine time.
-/
structure PolyPressingSAT (n : Nat) (φ : CNF n) where
  D : Decider n
  stepCost : SearchCfg n φ → Nat
  step_poly : ∃ c k : Nat, ∀ s, stepCost s ≤ c * (φ.inputSize + 1) ^ k
  hash_poly : ∃ c k : Nat, ∀ s, (levinPressing D φ).hash s ≤ c * (φ.inputSize + 1) ^ k

/-- The concrete polynomial charge of the Levin pressing. -/
def levinPoly {n : Nat} (D : Decider n) (φ : CNF n) : PolyPressingSAT n φ where
  D := D
  stepCost := fun _ => stepTicks φ
  step_poly := ⟨1, 1, fun _ => stepTicks_poly φ⟩
  hash_poly := ⟨1, 1, fun s => hash_poly_bound φ s.bits.length⟩

/-
TODO (open conjecture, not a theorem):

  PolyPressingSAT → (SAT decidable in polynomial time)

`levinPoly` only charges this pressing: each step has a polynomial tick budget,
and the starting hash is polynomially bounded, so `Pressing.pressed` reaches a
passing CHECK in polynomially many such ticks. Reading that charge as a
polynomial-time Turing machine, the decider's own running time included, is not
proved here.
-/

end ODPSat

#print axioms ODPSat.levin_search_to_decision
#print axioms ODPSat.levin_minting
#print axioms ODPSat.levin_press_desc
#print axioms ODPSat.levinPressing
#print axioms ODPSat.levin_mints_signed_links
#print axioms ODPSat.PolyPressingSAT
#print axioms ODPSat.levinPoly
#print axioms ODPSat.phase_sound

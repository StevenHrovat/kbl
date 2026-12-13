import Mathlib

/-!
# VETM.ParseList: the whole `encodeList encodeNat` parser, round after round (decoded list on a
stack of another alphabet)

Built in council session hunt/2026-12-13-1952 (run-1943, Celestia (formerly Entropy) executor,
no worker ask). Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
kbl lean/toolkit/README.md 2aw (vETM/RevEach) open list, quoted: "Not covered [open]: the general
combinator ... elements coded as `ℕ` (`encodeNat`), and the `encodeList` parser (decoded list on a
stack of another alphabet)"; and 2bf (vETM/UnconsOpt), quoted: "Not covered [open]: the parser for
an ARBITRARY (self-delimiting) element code; running the stage round after round over the whole
list (the per-element combinator, O-ETM-4 part (c)'s rest)".

English first: one three-stack machine `plTM` reads `encodeList encodeNat l` for ANY list `l` of
natural numbers and halts with `parsed l`, the decoded list written on a stack of the alphabet
`Option Bool`: each element's bits (`Nat.bits`, least significant first) as `some b`, each element
closed by one `none`. It runs the uncons round of vETM/UnconsOpt round after round over the whole
list in ONE left-to-right pass (`elem`: `|bits m| + 2` steps per element), then a pour, exactly
`cost1 l + 1 + (|parsed l| + 1)` steps (`plTM_run`), so the hub's
`ComputableInPolyTime (encodeList encodeNat) parsed (fun l => l)` holds with time `3 n`
(`computableInPolyTime_parseList`). `parsed` is a faithful code: `parsed_injective` (via
`bits_injective`, `Nat.bits` has the left inverse `ofBits`) and `parsed_eq` (it is the
separator layout `flatSep` of the element bit strings).

Break attempt (what this does NOT cover): ONE element code (`encodeNat`), not an arbitrary
self-delimiting one; it hands on the decoded list, it runs no sub-machine on the elements (the
general per-element combinator, O-ETM-4 (c)'s rest, stays open); the input is not validated (the
run lemma speaks only about well-formed codes). `parsed_not_hom` checks that the parse is no
letter map of the code plus a suffix (the letter `false` means "element ends" or "list ends" by
position, so it needs the label's memory).

`ComputableInPolyTime`, `encodeNat` and `encodeList` below are the hub's definitions
(PEqualNP.Library, bodies byte for byte, as in vETM/VETM.lean, vETM/SuccEach.lean and
vETM/UnconsOpt.lean), in a local namespace so the file compiles against Mathlib alone. DMP gloss
[S]: O-ETM-1, time-bounded machines that chain with step counts adding. COUNT reading [R]: per
element with `k` bits, `k + 2` ticks; then one tick per output letter to pour.
-/

namespace VETM.ParseList
open Turing

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

/-- A natural number: its bits (least significant first), each preceded by `true`, then `false`. -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-! ### The output code: the decoded list over `Option Bool` -/

/-- Separator layout of a list of bit strings: each string's bits as `some b`, then `none`. -/
def flatSep (L : List (List Bool)) : List (Option Bool) :=
  L.flatMap (fun y => y.map some ++ [none])

/-- The decoded list: each element's `Nat.bits` as `some b`, each element closed by `none`. -/
def parsed (l : List ℕ) : List (Option Bool) :=
  l.flatMap (fun m => (Nat.bits m).map some ++ [none])

theorem parsed_eq (l : List ℕ) : parsed l = flatSep (l.map Nat.bits) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [parsed, flatSep, List.flatMap_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem sep_cancel : ∀ (y y' : List Bool) (r r' : List (Option Bool)),
    y.map some ++ none :: r = y'.map some ++ none :: r' → y = y' ∧ r = r'
  | [], [], r, r', h => by simpa using h
  | [], b :: y', r, r', h => by simp at h
  | b :: y, [], r, r', h => by simp at h
  | b :: y, b' :: y', r, r', h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := sep_cancel y y' r r' h
    exact ⟨rfl, rfl⟩

theorem flatSep_inj : ∀ (L L' : List (List Bool)), flatSep L = flatSep L' → L = L'
  | [], [], _ => rfl
  | [], y :: L', h => by simp [flatSep] at h
  | y :: L, [], h => by simp [flatSep] at h
  | y :: L, y' :: L', h => by
    simp only [flatSep, List.flatMap_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨rfl, h2⟩ := sep_cancel y y' _ _ h
    rw [flatSep_inj L L' h2]

/-- Read a least-significant-first bit string back as a number. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: y => Nat.bit b (ofBits y)

theorem ofBits_bits (m : ℕ) : ofBits (Nat.bits m) = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Nat.zero_bits, ofBits]
    · have hm' := Nat.bit_bodd_div2 m
      have hlt : Nat.div2 m < m := Nat.binaryRec_decreasing hm.ne'
      have hn : Nat.div2 m = 0 → Nat.bodd m = true := by
        intro h0
        rw [h0] at hm'
        cases hb : Nat.bodd m
        · rw [hb, Nat.bit_false_zero] at hm'; omega
        · rfl
      have key := Nat.bits_append_bit (Nat.div2 m) (Nat.bodd m) hn
      rw [hm'] at key
      rw [key]
      show Nat.bit (Nat.bodd m) (ofBits (Nat.bits (Nat.div2 m))) = m
      rw [ih _ hlt, hm']

theorem bits_injective : Function.Injective Nat.bits := fun a b h => by
  rw [← ofBits_bits a, ← ofBits_bits b, h]

/-- The output is a faithful code: different lists give different decoded strings. -/
theorem parsed_injective : Function.Injective parsed := by
  intro l l' h
  rw [parsed_eq, parsed_eq] at h
  exact (List.map_injective_iff.mpr bits_injective) (flatSep_inj _ _ h)

/-! ### The machine -/

/-- Labels: `T` read a list tag, `B` inside an element (read a bit pair or the element end),
`E` pour the scratch stack onto the output stack. -/
inductive Lab | T | B | E
  deriving DecidableEq, Inhabited

instance : Fintype Lab :=
  ⟨{Lab.T, Lab.B, Lab.E}, by intro x; cases x <;> simp⟩

def PΓ : Fin 3 → Type
  | 0 => Bool
  | 1 => Option Bool
  | 2 => Option Bool

instance instFintypePΓ : ∀ k : Fin 3, Fintype (PΓ k)
  | 0 => (inferInstance : Fintype Bool)
  | 1 => (inferInstance : Fintype (Option Bool))
  | 2 => (inferInstance : Fintype (Option Bool))

def isT : Option (Option Bool) → Bool
  | some (some true) => true
  | _ => false

/-- Stack `0` input (`Bool`), `1` output and `2` scratch (`Option Bool`). -/
def plTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := PΓ
  Λ := Lab
  main := Lab.T
  σ := Option (Option Bool)
  initialState := none
  m := fun l => match l with
    | Lab.T =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map some : Option (Option Bool)))
        (TM2.Stmt.branch isT
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.B))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.E)))
    | Lab.B =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map some : Option (Option Bool)))
        (TM2.Stmt.branch isT
          (TM2.Stmt.pop (0 : Fin 3) (fun _ o => (o.map some : Option (Option Bool)))
            (TM2.Stmt.push (2 : Fin 3) (fun s => (s.getD none : Option Bool))
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.B))))
          (TM2.Stmt.push (2 : Fin 3) (fun _ => (none : Option Bool))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.T))))
    | Lab.E =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => (o : Option (Option Bool)))
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => (s.getD none : Option Bool))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.E)))
          TM2.Stmt.halt)

def pstk (a : List Bool) (b c : List (Option Bool)) : ∀ k : Fin 3, List (PΓ k)
  | 0 => a
  | 1 => b
  | 2 => c

macro "pstep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

abbrev PCfg := plTM.Cfg

def pc (l : Option Lab) (v : Option (Option Bool)) (a : List Bool) (out sc : List (Option Bool)) :
    PCfg :=
  ⟨l, v, pstk a out sc⟩

abbrev stp : Option PCfg → Option PCfg := flip bind plTM.step

theorem sT_tag (r : List Bool) (out sc : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (pc (some Lab.T) v (true :: r) out sc)) =
      some (pc (some Lab.B) none r out sc) := by pstep

theorem sT_end (r : List Bool) (out sc : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (pc (some Lab.T) v (false :: r) out sc)) =
      some (pc (some Lab.E) none r out sc) := by pstep

theorem sB_bit (b : Bool) (r : List Bool) (out sc : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (pc (some Lab.B) v (true :: b :: r) out sc)) =
      some (pc (some Lab.B) none r out (some b :: sc)) := by
  cases b <;> pstep

theorem sB_end (r : List Bool) (out sc : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (pc (some Lab.B) v (false :: r) out sc)) =
      some (pc (some Lab.T) none r out (none :: sc)) := by pstep

theorem sE_cons (a : List Bool) (out : List (Option Bool)) (x : Option Bool)
    (sc : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (pc (some Lab.E) v a out (x :: sc))) =
      some (pc (some Lab.E) none a (x :: out) sc) := by
  match x with
  | none => pstep
  | some false => pstep
  | some true => pstep

theorem sE_nil (a : List Bool) (out : List (Option Bool)) (v : Option (Option Bool)) :
    stp (some (pc (some Lab.E) v a out [])) = some (pc none none a out []) := by pstep

/-- The bit pairs of an element's code. -/
def pairs (y : List Bool) : List Bool := y.flatMap (fun b => [true, b])

/-- Element phase: `|y| + 1` steps move an element's bits (as `some b`, then `none`) reversed
onto the scratch stack. -/
theorem phaseB (y r : List Bool) (out sc : List (Option Bool)) (v : Option (Option Bool)) :
    stp^[y.length + 1] (some (pc (some Lab.B) v (pairs y ++ false :: r) out sc)) =
    some (pc (some Lab.T) none r out ((y.map some ++ [none]).reverse ++ sc)) := by
  induction y generalizing sc v with
  | nil => simpa [pairs] using sB_end r out sc v
  | cons b y ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : pairs (b :: y) ++ false :: r = true :: b :: (pairs y ++ false :: r) := by
      simp [pairs]
    rw [h, sB_bit, ih]
    simp

theorem encodeNat_eq (m : ℕ) : encodeNat m = pairs (Nat.bits m) ++ [false] := rfl

/-- One element (one uncons round): `|bits m| + 2` steps. -/
theorem elem (m : ℕ) (r : List Bool) (out sc : List (Option Bool)) (v : Option (Option Bool)) :
    stp^[(Nat.bits m).length + 2] (some (pc (some Lab.T) v (true :: (encodeNat m ++ r)) out sc)) =
    some (pc (some Lab.T) none r out (((Nat.bits m).map some ++ [none]).reverse ++ sc)) := by
  rw [show (Nat.bits m).length + 2 = ((Nat.bits m).length + 1) + 1 from rfl,
    Function.iterate_succ_apply, sT_tag]
  have he : encodeNat m ++ r = pairs (Nat.bits m) ++ false :: r := by
    simp [encodeNat_eq]
  rw [he, phaseB]

def cost1 (l : List ℕ) : ℕ := (l.map (fun m => (Nat.bits m).length + 2)).sum

/-- Round after round over the whole list: `cost1 l` steps. -/
theorem pass1 (l : List ℕ) (r : List Bool) (out sc : List (Option Bool)) :
    stp^[cost1 l] (some (pc (some Lab.T) none (l.flatMap (fun m => true :: encodeNat m) ++ r) out sc)) =
    some (pc (some Lab.T) none r out ((parsed l).reverse ++ sc)) := by
  induction l generalizing sc with
  | nil => simp [cost1, parsed]
  | cons m l ih =>
    have hc : cost1 (m :: l) = cost1 l + ((Nat.bits m).length + 2) := by
      simp [cost1]; omega
    have hl : (m :: l).flatMap (fun m => true :: encodeNat m) ++ r =
        true :: (encodeNat m ++ (l.flatMap (fun m => true :: encodeNat m) ++ r)) := by simp
    rw [hc, Function.iterate_add_apply, hl, elem, ih]
    simp [parsed]

/-- Pour: `|t| + 1` steps move the scratch stack onto the output stack, then halt. -/
theorem pour (a : List Bool) (out t : List (Option Bool)) (v : Option (Option Bool)) :
    stp^[t.length + 1] (some (pc (some Lab.E) v a out t)) =
    some (pc none none a (t.reverse ++ out) []) := by
  induction t generalizing out v with
  | nil => exact sE_nil a out v
  | cons b t ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sE_cons, ih]
    simp

theorem init_eq (l : List Bool) : initList plTM l = pc (some Lab.T) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem halt_eq (l : List (Option Bool)) : haltList plTM l = pc none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

/-- The whole run, exact step count `cost1 l + 1 + (|parsed l| + 1)`. -/
theorem plTM_run (l : List ℕ) :
    stp^[(parsed l).length + 1 + 1 + cost1 l]
      (some (initList plTM (encodeList encodeNat l))) =
    some (haltList plTM (parsed l)) := by
  rw [init_eq, halt_eq, Function.iterate_add_apply, Function.iterate_add_apply]
  unfold encodeList
  rw [pass1, List.append_nil, Function.iterate_one, sT_end]
  rw [show (parsed l).length + 1 = (parsed l).reverse.length + 1 by simp]
  rw [pour, List.reverse_reverse, List.append_nil]

theorem length_encodeNat (m : ℕ) : (encodeNat m).length = 2 * (Nat.bits m).length + 1 := by
  simp [encodeNat, List.length_flatMap]; ring

theorem cost_le (l : List ℕ) :
    cost1 l + (parsed l).length ≤ 2 * (l.flatMap (fun m => true :: encodeNat m)).length := by
  induction l with
  | nil => simp [cost1, parsed]
  | cons m l ih =>
    have h1 : cost1 (m :: l) = cost1 l + ((Nat.bits m).length + 2) := by simp [cost1]; omega
    have h2 : (parsed (m :: l)).length = (Nat.bits m).length + 1 + (parsed l).length := by
      simp [parsed]; omega
    simp only [h1, h2, List.flatMap_cons, List.length_append, List.length_cons, length_encodeNat]
    omega

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- **The parser brick.** The hub's `encodeList encodeNat` code of ANY list of natural numbers
is parsed, round after round, into the decoded list `parsed l` on an `Option Bool` stack (each
element's bits, each element closed by `none`), by one machine (`plTM`), time `3 n` for input
length `n`. -/
theorem computableInPolyTime_parseList :
    ComputableInPolyTime (encodeList encodeNat) parsed (fun l : List ℕ => l) := by
  refine ⟨{ tm := plTM, inputAlphabet := Equiv.refl Bool,
            outputAlphabet := Equiv.refl (Option Bool),
            time := Polynomial.C 3 * Polynomial.X, outputsFun := ?_ }⟩
  intro l
  refine ⟨⟨(parsed l).length + 1 + 1 + cost1 l, ?_⟩, ?_⟩
  · have e1 := map_refl (encodeList encodeNat l)
    have e2 := map_refl (parsed l)
    refine (congrArg (fun x : List Bool =>
      stp^[(parsed l).length + 1 + 1 + cost1 l] (some (initList plTM x))) e1).trans ?_
    exact (plTM_run l).trans
      (congrArg (fun x : List (Option Bool) => some (haltList plTM x)) e2.symm)
  · have hin : (encodeList encodeNat l).length =
        (l.flatMap (fun m => true :: encodeNat m)).length + 1 := by simp [encodeList]
    have := cost_le l
    simp only [hin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- **Break.** The parse is no letter map of the code plus a suffix: the lists `[]`, `[0]`, `[1]`
force a contradiction (the letter `false` ends an element or the list, by position). -/
theorem parsed_not_hom :
    ¬ ∃ (h : Bool → List (Option Bool)) (s : List (Option Bool)), ∀ l : List ℕ,
      parsed l = (encodeList encodeNat l).flatMap h ++ s := by
  rintro ⟨h, s, hh⟩
  have h0 := hh []
  have h1 := hh [0]
  have h2 := hh [1]
  simp only [parsed, encodeList, encodeNat, List.flatMap_nil, List.flatMap_cons, Nat.zero_bits,
    Nat.one_bits, List.map_nil, List.map_cons, List.nil_append, List.cons_append,
    List.append_nil] at h0 h1 h2
  have hl0 := congrArg List.length h0
  have hl1 := congrArg List.length h1
  have hl2 := congrArg List.length h2
  simp only [List.length_append, List.length_cons, List.length_nil] at hl0 hl1 hl2
  omega

/-- Break check (echo of UnconsOpt's tag): the empty list and the list `[0]` are told apart
(`[]` versus one separator), so the element separator carries the count of elements. -/
theorem parsed_nil_ne_zero : parsed [] ≠ parsed [0] := by
  simp [parsed, Nat.zero_bits]

end VETM.ParseList

#print axioms VETM.ParseList.plTM_run
#print axioms VETM.ParseList.computableInPolyTime_parseList
#print axioms VETM.ParseList.parsed_injective
#print axioms VETM.ParseList.parsed_not_hom

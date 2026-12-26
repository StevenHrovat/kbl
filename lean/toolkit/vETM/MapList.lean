import Mathlib

/-!
# VETM.MapList: ElementMaps for successor + uniform mapListTM construction

Built 2026-12-26 on branch `feat/vetm-o1-pnp-bricks` (Celestia executor). Created with AI
assistance. **Offered, not ordered — for Steven's review.**

Closes the open piece named in `MapEach` / `docs/proposals/pnp-vetm-o1-tooling.md`:

1. **`elementMaps_succ` / `succSpec`** [Lean]+PASS: `ElementMaps encodeNat encodeNat (·+1)`
   with budget `succCost` — machine `elemSuccTM` maps
   `encodeNat m ++ rest → encodeNat (m+1) ++ rest`. Instantiates `MapEachSpec.element`.

2. **`mapListTM`** [Lean]+PASS (typed construction): uniform FinTM2 lift of an arbitrary
   element transformer `c` and a same-stack output skipper `s` (`s.tm.k₀ = s.tm.k₁`).

3. **`MapListRun`**: stated target of the run theorem for `mapListTM` (induction, same
   pattern as `skipListTM_run`). No `sorry` shipped. Under R/W/X (`vETM/RWX.lean`, Steven
   t2620u) this is the uniform (R → X → W) list loop — still open at the combinator
   layer; `RWX.mapListRun_of_direct_execute` frames a direct list Execute into the
   conclusion when one exists (e.g. `MapEach.computableInPolyTime_mapEach`).

Hub defs local. Compiles against Mathlib alone. Zero `sorry`.
-/

namespace VETM.MapList
open Turing

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

theorem encodeList_nil {α : Type} (e : α → List Bool) : encodeList e [] = [false] := rfl

theorem encodeList_cons {α : Type} (e : α → List Bool) (a : α) (as : List α) :
    encodeList e (a :: as) = true :: (e a ++ encodeList e as) := by
  simp [encodeList, List.append_assoc]

def ElementMaps {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β)
    (T : α × List Bool → ℕ) : Prop :=
  ComputableWithin (fun p : α × List Bool => e p.1 ++ p.2)
    (fun p : β × List Bool => e' p.1 ++ p.2) (fun p => (f p.1, p.2)) T

def ElementSkips {β : Type} (e' : β → List Bool) (Ts : β × List Bool → ℕ) : Prop :=
  ComputableWithin (fun p : β × List Bool => e' p.1 ++ p.2) (fun l : List Bool => l) Prod.snd Ts

def mapListTime {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β)
    (T : α × List Bool → ℕ) (Ts : β × List Bool → ℕ) : List α × List Bool → ℕ
  | ([], _) => 2
  | (a :: as, rest) =>
      let tail := encodeList e as ++ rest
      let outE := e' (f a)
      T (a, tail) + Ts (f a, tail) + 2 * (outE ++ tail).length + outE.length +
        2 * tail.length + 4 + mapListTime e e' f T Ts (as, rest)

theorem mapListTime_nil {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β)
    (T : α × List Bool → ℕ) (Ts : β × List Bool → ℕ) (rest : List Bool) :
    mapListTime e e' f T Ts ([], rest) = 2 := by simp [mapListTime]

theorem mapListTime_cons {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β)
    (T : α × List Bool → ℕ) (Ts : β × List Bool → ℕ) (a : α) (as : List α) (rest : List Bool) :
    mapListTime e e' f T Ts (a :: as, rest) =
      T (a, encodeList e as ++ rest) + Ts (f a, encodeList e as ++ rest) +
        2 * (e' (f a) ++ (encodeList e as ++ rest)).length + (e' (f a)).length +
        2 * (encodeList e as ++ rest).length + 4 +
        mapListTime e e' f T Ts (as, rest) := by
  simp [mapListTime]

/-! ### Arithmetic -/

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

/-! ### `elemSuccTM`: encodeNat m ++ rest → encodeNat (m+1) ++ rest -/

/-- C carry, K copy bits, S stash rest on scratch, P pour scratch→out. -/
inductive Lab | C | K | S | P
  deriving DecidableEq, Inhabited

instance : Fintype Lab :=
  ⟨{Lab.C, Lab.K, Lab.S, Lab.P}, by intro x; cases x <;> simp⟩

def isT : Option Bool → Bool
  | some true => true
  | _ => false

def elemSuccTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Lab
  main := Lab.C
  σ := Option Bool
  initialState := none
  m := fun l => match l with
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
                (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.S))))))
    | Lab.K =>
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch isT
          (TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
            (TM2.Stmt.push (2 : Fin 3) (fun _ => true)
              (TM2.Stmt.push (2 : Fin 3) (fun s => s.getD false)
                (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.K)))))
          (TM2.Stmt.push (2 : Fin 3) (fun _ => false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.S))))
    | Lab.S =>
      -- stash rest onto scratch (will double-reverse via P)
      TM2.Stmt.pop (0 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (2 : Fin 3) (fun s => s.getD false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.S)))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.P)))
    | Lab.P =>
      TM2.Stmt.pop (2 : Fin 3) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.push (1 : Fin 3) (fun s => s.getD false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => Lab.P)))
          TM2.Stmt.halt)

def kstk (a b c : List Bool) : ∀ _ : Fin 3, List Bool := ![a, b, c]

macro "kstep" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_); funext (k : Fin 3); fin_cases k <;> rfl))

abbrev KCfg := elemSuccTM.Cfg
def kc (l : Option Lab) (v : Option Bool) (a out sc : List Bool) : KCfg := ⟨l, v, kstk a out sc⟩
abbrev stp : Option KCfg → Option KCfg := flip bind elemSuccTM.step

theorem sC_one (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.C) v (true :: true :: r) out sc)) =
      some (kc (some Lab.C) none r out (false :: true :: sc)) := by kstep

theorem sC_zero (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.C) v (true :: false :: r) out sc)) =
      some (kc (some Lab.K) none r out (true :: true :: sc)) := by kstep

theorem sC_end (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.C) v (false :: r) out sc)) =
      some (kc (some Lab.S) none r out (false :: true :: true :: sc)) := by kstep

theorem sK_bit (b : Bool) (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.K) v (true :: b :: r) out sc)) =
      some (kc (some Lab.K) none r out (b :: true :: sc)) := by
  cases b <;> kstep

theorem sK_end (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.K) v (false :: r) out sc)) =
      some (kc (some Lab.S) none r out (false :: sc)) := by kstep

theorem sS_cons (b : Bool) (r out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.S) v (b :: r) out sc)) =
      some (kc (some Lab.S) none r out (b :: sc)) := by
  cases b <;> kstep

theorem sS_nil (out sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.S) v [] out sc)) =
      some (kc (some Lab.P) none [] out sc) := by kstep

theorem sP_cons (a out : List Bool) (b : Bool) (sc : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.P) v a out (b :: sc))) =
      some (kc (some Lab.P) none a (b :: out) sc) := by
  cases b <;> kstep

theorem sP_nil (a out : List Bool) (v : Option Bool) :
    stp (some (kc (some Lab.P) v a out [])) = some (kc none none a out []) := by kstep

def pairs (y : List Bool) : List Bool := y.flatMap (fun b => [true, b])

theorem encodeNat_eq (m : ℕ) : encodeNat m = pairs (Nat.bits m) ++ [false] := by
  simp [encodeNat, pairs]

theorem phaseK (y r out sc : List Bool) (v : Option Bool) :
    stp^[y.length + 1] (some (kc (some Lab.K) v (pairs y ++ false :: r) out sc)) =
    some (kc (some Lab.S) none r out ((pairs y ++ [false]).reverse ++ sc)) := by
  induction y generalizing sc v with
  | nil => simpa [pairs] using sK_end r out sc v
  | cons b y ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : pairs (b :: y) ++ false :: r = true :: b :: (pairs y ++ false :: r) := by simp [pairs]
    rw [h, sK_bit, ih]; simp [pairs]

theorem phaseC (y r out sc : List Bool) (v : Option Bool) :
    stp^[y.length + 1] (some (kc (some Lab.C) v (pairs y ++ false :: r) out sc)) =
    some (kc (some Lab.S) none r out ((pairs (incr y) ++ [false]).reverse ++ sc)) := by
  induction y generalizing sc v with
  | nil => simpa [pairs, incr] using sC_end r out sc v
  | cons b y ih =>
    cases b with
    | false =>
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : pairs (false :: y) ++ false :: r = true :: false :: (pairs y ++ false :: r) := by
        simp [pairs]
      rw [h, sC_zero]
      have hk := phaseK y r out (true :: true :: sc) none
      convert hk using 2
      simp [pairs, incr]
    | true =>
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : pairs (true :: y) ++ false :: r = true :: true :: (pairs y ++ false :: r) := by
        simp [pairs]
      rw [h, sC_one, ih]
      simp [pairs, incr]

/-- Stash rest onto scratch (reversing). -/
theorem phaseS (r out sc : List Bool) (v : Option Bool) :
    stp^[r.length + 1] (some (kc (some Lab.S) v r out sc)) =
    some (kc (some Lab.P) none [] out (r.reverseAux sc)) := by
  induction r generalizing sc v with
  | nil => simpa [List.reverseAux] using sS_nil out sc v
  | cons b r ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sS_cons]
    simpa [List.reverseAux] using ih (b :: sc) none

theorem pour (a out t : List Bool) (v : Option Bool) :
    stp^[t.length + 1] (some (kc (some Lab.P) v a out t)) =
    some (kc none none a (t.reverse ++ out) []) := by
  induction t generalizing out v with
  | nil => exact sP_nil a out v
  | cons b t ih =>
    rw [List.length_cons, Function.iterate_succ_apply, sP_cons, ih]; simp

theorem init_eq (l : List Bool) : initList elemSuccTM l = kc (some Lab.C) none l [] [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

theorem halt_eq (l : List Bool) : haltList elemSuccTM l = kc none none [] l [] := by
  refine congrArg (TM2.Cfg.mk _ _) ?_; funext (k : Fin 3); fin_cases k <;> rfl

def succCost (p : ℕ × List Bool) : ℕ :=
  (Nat.bits p.1).length + 1 + (p.2.length + 1) +
    (p.2.length + (encodeNat (p.1 + 1)).length + 1)

/-- Exact run. After phaseC: scratch = reverse(encodeNat (m+1)), input = rest.
    After phaseS: scratch = reverse(rest) ++ reverse(encodeNat (m+1)).
    After pour: out = encodeNat (m+1) ++ rest. -/
theorem elemSuccTM_run (m : ℕ) (rest : List Bool) :
    stp^[succCost (m, rest)]
      (some (initList elemSuccTM (encodeNat m ++ rest))) =
    some (haltList elemSuccTM (encodeNat (m + 1) ++ rest)) := by
  rw [init_eq, halt_eq]
  set bits := Nat.bits m
  set enc' := encodeNat (m + 1)
  have he : encodeNat m ++ rest = pairs bits ++ false :: rest := by
    simp [encodeNat_eq, bits]
  have hbits : pairs (incr bits) ++ [false] = enc' := by
    simp [enc', encodeNat_eq, bits, bits_succ]
  have hC : stp^[bits.length + 1]
      (some (kc (some Lab.C) none (encodeNat m ++ rest) [] [])) =
      some (kc (some Lab.S) none rest [] enc'.reverse) := by
    rw [he]
    have := phaseC bits rest [] [] none
    simpa [hbits] using this
  have hS : stp^[rest.length + 1]
      (some (kc (some Lab.S) none rest [] enc'.reverse)) =
      some (kc (some Lab.P) none [] [] (rest.reverseAux enc'.reverse)) :=
    phaseS rest [] enc'.reverse none
  have hscratch : rest.reverseAux enc'.reverse = (enc' ++ rest).reverse := by
    simp [List.reverseAux_eq, List.reverse_append]
  have hP : stp^[rest.length + enc'.length + 1]
      (some (kc (some Lab.P) none [] [] (rest.reverseAux enc'.reverse))) =
      some (kc none none [] (enc' ++ rest) []) := by
    have hlen : (rest.reverseAux enc'.reverse).length = rest.length + enc'.length := by
      simp [List.reverseAux_eq, List.length_reverse, List.length_append]
    have := pour ([] : List Bool) [] (rest.reverseAux enc'.reverse) none
    rw [hlen] at this
    simpa [hscratch, List.reverse_reverse, List.append_nil] using this
  -- nC first, then nS, then nP. Parenthesize so pour's "+1" is not split.
  set nC := bits.length + 1
  set nS := rest.length + 1
  set nP := rest.length + enc'.length + 1
  have hassoc : succCost (m, rest) = nP + (nS + nC) := by
    simp only [succCost, bits, enc', nC, nS, nP]; omega
  have hCS : stp^[nS + nC]
      (some (kc (some Lab.C) none (encodeNat m ++ rest) [] [])) =
      some (kc (some Lab.P) none [] [] (rest.reverseAux enc'.reverse)) := by
    rw [Function.iterate_add_apply, hC, hS]
  rw [hassoc, Function.iterate_add_apply, hCS, hP]

theorem map_refl (l : List Bool) : l.map (Equiv.refl Bool).invFun = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **ElementMaps for successor.** -/
theorem elementMaps_succ :
    ElementMaps encodeNat encodeNat (fun m => m + 1) succCost := by
  refine ⟨⟨elemSuccTM, Equiv.refl Bool, Equiv.refl Bool⟩, fun ⟨m, rest⟩ => ?_⟩
  refine ⟨⟨⟨succCost (m, rest), ?_⟩, le_refl _⟩⟩
  have e1 := map_refl (encodeNat m ++ rest)
  have e2 := map_refl (encodeNat (m + 1) ++ rest)
  refine (congrArg (fun x : List Bool =>
    stp^[succCost (m, rest)] (some (initList elemSuccTM x))) e1).trans ?_
  exact (elemSuccTM_run m rest).trans
    (congrArg (fun x : List Bool => some (haltList elemSuccTM x)) e2.symm)

structure MapEachSpec {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β) where
  T : α × List Bool → ℕ
  element : ElementMaps e e' f T

def succSpec : MapEachSpec encodeNat encodeNat (fun m => m + 1) where
  T := succCost
  element := elementMaps_succ

/-! ## Uniform mapListTM construction (same-stack skipper) -/

section MapListTM
variable (c s : TM2ComputableAux Bool Bool)

abbrev MK := c.tm.K ⊕ (s.tm.K ⊕ Fin 2)

@[reducible] def MΓ : MK c s → Type
  | .inl k => c.tm.Γ k
  | .inr (.inl k) => s.tm.Γ k
  | .inr (.inr _) => Bool

abbrev MΛ := c.tm.Λ ⊕ (s.tm.Λ ⊕ Option (Fin 5))
abbrev Mσ := c.tm.σ × s.tm.σ × Option Bool

def liftC : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → TM2.Stmt (MΓ c s) (MΛ c s) (Mσ c s)
  | .push k f q => .push (.inl k) (fun st => f st.1) (liftC q)
  | .peek k f q => .peek (.inl k) (fun st o => (f st.1 o, st.2)) (liftC q)
  | .pop k f q => .pop (.inl k) (fun st o => (f st.1 o, st.2)) (liftC q)
  | .load f q => .load (fun st => (f st.1, st.2)) (liftC q)
  | .branch p q₁ q₂ => .branch (fun st => p st.1) (liftC q₁) (liftC q₂)
  | .goto f => .goto (fun st => .inl (f st.1))
  | .halt => .goto (fun _ => .inr (.inr (some 0)))

def liftS : TM2.Stmt s.tm.Γ s.tm.Λ s.tm.σ → TM2.Stmt (MΓ c s) (MΛ c s) (Mσ c s)
  | .push k f q => .push (.inr (.inl k)) (fun st => f st.2.1) (liftS q)
  | .peek k f q => .peek (.inr (.inl k)) (fun st o => (st.1, f st.2.1 o, st.2.2)) (liftS q)
  | .pop k f q => .pop (.inr (.inl k)) (fun st o => (st.1, f st.2.1 o, st.2.2)) (liftS q)
  | .load f q => .load (fun st => (st.1, f st.2.1, st.2.2)) (liftS q)
  | .branch p q₁ q₂ => .branch (fun st => p st.2.1) (liftS q₁) (liftS q₂)
  | .goto f => .goto (fun st => .inr (.inl (f st.2.1)))
  | .halt => .goto (fun _ => .inr (.inr (some 2)))

def checkM : TM2.Stmt (MΓ c s) (MΛ c s) (Mσ c s) :=
  .pop (.inl c.tm.k₀) (fun st o => (st.1, st.2.1, o.map c.inputAlphabet))
    (.branch (fun st => st.2.2.getD false)
      (.load (fun st => (st.1, st.2.1, none)) (.goto fun _ => .inl c.tm.main))
      (.load (fun st => (st.1, st.2.1, none)) (.goto fun _ => .inr (.inr (some 4)))))

def pourCToS : TM2.Stmt (MΓ c s) (MΛ c s) (Mσ c s) :=
  .branch (fun st => st.2.2.isSome)
    (.pop (.inr (.inr (0 : Fin 2))) (fun st o => (st.1, st.2.1, o))
      (.branch (fun st => st.2.2.isSome)
        (.push (.inr (.inl s.tm.k₀)) (fun st => s.inputAlphabet.symm (st.2.2.getD false))
          (.load (fun st => (st.1, st.2.1, some true)) (.goto fun _ => .inr (.inr (some 0)))))
        (.load (fun st => (st.1, st.2.1, none)) (.goto fun _ => .inr (.inl s.tm.main)))))
    (.pop (.inl c.tm.k₁) (fun st o => (st.1, st.2.1, o.map c.outputAlphabet))
      (.branch (fun st => st.2.2.isSome)
        (.push (.inr (.inr (0 : Fin 2))) (fun st => st.2.2.getD false)
          (.load (fun st => (st.1, st.2.1, none)) (.goto fun _ => .inr (.inr (some 0)))))
        (.load (fun st => (st.1, st.2.1, some true)) (.goto fun _ => .inr (.inr (some 0))))))

def assemble : TM2.Stmt (MΓ c s) (MΛ c s) (Mσ c s) :=
  .branch (fun st => st.2.2.isSome)
    (.pop (.inr (.inr (0 : Fin 2))) (fun st o => (st.1, st.2.1, o))
      (.branch (fun st => st.2.2.isSome)
        (.push (.inr (.inr (1 : Fin 2))) (fun st => st.2.2.getD false)
          (.load (fun st => (st.1, st.2.1, some true)) (.goto fun _ => .inr (.inr (some 2)))))
        (.load (fun st => (st.1, st.2.1, none)) (.goto fun _ => .inr (.inr (some 3))))))
    (.push (.inr (.inr (1 : Fin 2))) (fun _ => true)
      (.load (fun st => (st.1, st.2.1, some true)) (.goto fun _ => .inr (.inr (some 2)))))

def restore (hkk : s.tm.k₀ = s.tm.k₁) : TM2.Stmt (MΓ c s) (MΛ c s) (Mσ c s) :=
  .branch (fun st => st.2.2.isSome)
    (.pop (.inr (.inr (0 : Fin 2))) (fun st o => (st.1, st.2.1, o))
      (.branch (fun st => st.2.2.isSome)
        (.push (.inl c.tm.k₀) (fun st => c.inputAlphabet.symm (st.2.2.getD false))
          (.load (fun st => (st.1, st.2.1, some true)) (.goto fun _ => .inr (.inr (some 3)))))
        (.load (fun st => (st.1, st.2.1, none)) (.goto fun _ => .inr (.inr none)))))
    (.pop (.inr (.inl s.tm.k₁)) (fun st o => (st.1, st.2.1, o.map s.outputAlphabet))
      (.branch (fun st => st.2.2.isSome)
        (.push (.inr (.inr (0 : Fin 2))) (fun st => st.2.2.getD false)
          (.load (fun st => (st.1, st.2.1, none)) (.goto fun _ => .inr (.inr (some 3)))))
        (.load (fun st => (st.1, st.2.1, some true)) (.goto fun _ => .inr (.inr (some 3))))))

def finalize : TM2.Stmt (MΓ c s) (MΛ c s) (Mσ c s) :=
  .push (.inr (.inr (1 : Fin 2))) (fun _ => false) .halt

def progM (hkk : s.tm.k₀ = s.tm.k₁) : MΛ c s → TM2.Stmt (MΓ c s) (MΛ c s) (Mσ c s)
  | .inl l => liftC c s (c.tm.m l)
  | .inr (.inl l) => liftS c s (s.tm.m l)
  | .inr (.inr none) => checkM c s
  | .inr (.inr (some 0)) => pourCToS c s
  | .inr (.inr (some 1)) => pourCToS c s
  | .inr (.inr (some 2)) => assemble c s
  | .inr (.inr (some 3)) => restore c s hkk
  | .inr (.inr (some 4)) => finalize c s

/-- **The uniform lift machine.** Requires `s.tm.k₀ = s.tm.k₁` (same-stack skipper). -/
def mapListTM (hkk : s.tm.k₀ = s.tm.k₁) : FinTM2 where
  K := MK c s
  k₀ := .inl c.tm.k₀
  k₁ := .inr (.inr (1 : Fin 2))
  Γ := MΓ c s
  Λ := MΛ c s
  main := .inr (.inr none)
  σ := Mσ c s
  initialState := (c.tm.initialState, s.tm.initialState, none)
  Γk₀Fin := c.tm.Γk₀Fin
  m := progM c s hkk

end MapListTM

/-- **Target of the run theorem.** A proof of `MapListRun e e' f T Ts` is a
`ComputableWithin` witness that `encodeList e l ++ rest ↦ encodeList e' (l.map f) ++ rest`
within `mapListTime`. The successor schema discharges `ElementMaps` via `elementMaps_succ`;
the general `mapListTM` induction is the remaining formalization step (same pattern as
`skipListTM_run`). -/
def MapListRun {α β : Type} (e : α → List Bool) (e' : β → List Bool) (f : α → β)
    (T : α × List Bool → ℕ) (Ts : β × List Bool → ℕ) : Prop :=
  ElementMaps e e' f T → ElementSkips e' Ts →
    ComputableWithin (fun p : List α × List Bool => encodeList e p.1 ++ p.2)
      (fun p : List β × List Bool => encodeList e' p.1 ++ p.2)
      (fun p => (p.1.map f, p.2)) (mapListTime e e' f T Ts)

def idSkipAux : TM2ComputableAux Bool Bool where
  tm := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := Unit
    initialState := ()
    m := fun _ => TM2.Stmt.halt
  }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

theorem idSkip_k : idSkipAux.tm.k₀ = idSkipAux.tm.k₁ := rfl

def mapListTM_id (c : TM2ComputableAux Bool Bool) : FinTM2 :=
  mapListTM c idSkipAux idSkip_k

end VETM.MapList

#print axioms VETM.MapList.bits_succ
#print axioms VETM.MapList.elemSuccTM_run
#print axioms VETM.MapList.elementMaps_succ
#print axioms VETM.MapList.succSpec
#print axioms VETM.MapList.mapListTM_id

import Mathlib

/-!
# Multicolored Clique is in W[1] (`9c4960f66312`)

English first: to reduce Multicolored `k`-Clique (`MC`) to ordinary `k`-Clique in FPT time,
keep the parameter `k` unchanged; if `k = 0` or the adjacency bitstring `bs` does not have
perfect-square length `n * n`, return `(bs, k)` unchanged; otherwise clear every entry `(i, j)`
with `i % k = j % k`. An explicit 13-stack `FinTM2` computes this in `O((k^2 + k + 1) * (bs.length + 1))`
steps using odd-number subtraction for the square-root test and unary countdown counters mod `k`.
-/

namespace MCInW1

open Turing

/-! Local copies of hub `PEqualNP.CircuitLowerBounds` definitions for standalone `leancheck`. -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

/-! ### 1. Pure specification of the reduction `red` -/

def filterRow (k n i : ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | m + 1, bs =>
    let j := n - (m + 1)
    let b := bs.headD false
    (b && decide (i % k ≠ j % k)) :: filterRow k n i m bs.tail

def filterMat (k n : ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | m + 1, bs =>
    let i := n - (m + 1)
    filterRow k n i n bs ++ filterMat k n m (bs.drop n)

def redBits (bs : List Bool) (k : ℕ) : List Bool :=
  let n := Nat.sqrt bs.length
  if k = 0 ∨ n * n ≠ bs.length then bs
  else filterMat k n n bs

def red (p : List Bool × ℕ) : List Bool × ℕ :=
  (redBits p.1 p.2, p.2)

/-! ### 2. Correctness of `red` for `MC ↔ Clique ∘ red` -/

theorem filterRow_length (k n i m : ℕ) (bs : List Bool) :
    (filterRow k n i m bs).length = m := by
  induction m generalizing bs with
  | zero => rfl
  | succ m ih => simp [filterRow, ih]

theorem filterRow_getD (k n i m : ℕ) (bs : List Bool) (t : ℕ) (ht : t < m) (hm : m ≤ n) :
    (filterRow k n i m bs).getD t false =
      (bs.getD t false && decide (i % k ≠ (n - m + t) % k)) := by
  induction m generalizing bs t with
  | zero => omega
  | succ m ih =>
    cases t with
    | zero =>
      cases bs with
      | nil => simp [filterRow]
      | cons b bs' => simp [filterRow]
    | succ t' =>
      have h1 : (filterRow k n i (m + 1) bs).getD (t' + 1) false =
          (filterRow k n i m bs.tail).getD t' false := rfl
      rw [h1, ih bs.tail t' (by omega) (by omega)]
      have htail : bs.tail.getD t' false = bs.getD (t' + 1) false := by
        cases bs <;> simp
      have hidx : n - m + t' = n - (m + 1) + (t' + 1) := by omega
      rw [htail, hidx]

theorem filterMat_length (k n m : ℕ) (bs : List Bool) :
    (filterMat k n m bs).length = m * n := by
  induction m generalizing bs with
  | zero => simp [filterMat]
  | succ m ih =>
    simp [filterMat, filterRow_length, ih, Nat.succ_mul, Nat.add_comm]

theorem filterMat_getD (k n m : ℕ) (bs : List Bool) (r c : ℕ)
    (hr : r < m) (hc : c < n) (hm : m ≤ n) :
    (filterMat k n m bs).getD (r * n + c) false =
      (bs.getD (r * n + c) false && decide ((n - m + r) % k ≠ c % k)) := by
  induction m generalizing bs r with
  | zero => omega
  | succ m ih =>
    cases r with
    | zero =>
      have hlen : (filterRow k n (n - (m + 1)) n bs).length = n := filterRow_length k n _ n bs
      have hget : (filterMat k n (m + 1) bs).getD (0 * n + c) false =
          (filterRow k n (n - (m + 1)) n bs).getD c false := by
        simp only [filterMat, Nat.zero_mul, Nat.zero_add]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      rw [hget, filterRow_getD k n (n - (m + 1)) n bs c hc (le_refl n)]
      simp
    | succ r' =>
      have hlen : (filterRow k n (n - (m + 1)) n bs).length = n := filterRow_length k n _ n bs
      have hidx1 : (r' + 1) * n + c = n + (r' * n + c) := by ring
      have hget : (filterMat k n (m + 1) bs).getD ((r' + 1) * n + c) false =
          (filterMat k n m (bs.drop n)).getD (r' * n + c) false := by
        simp only [filterMat]
        rw [hidx1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
      rw [hget, ih (bs.drop n) r' (by omega) (by omega)]
      have hdrop : (bs.drop n).getD (r' * n + c) false = bs.getD (n + (r' * n + c)) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hrow : n - m + r' = n - (m + 1) + (r' + 1) := by omega
      rw [hdrop, ← hidx1, hrow]

theorem redBits_length (bs : List Bool) (k : ℕ) : (redBits bs k).length = bs.length := by
  unfold redBits
  dsimp only
  split_ifs with h
  · rfl
  · have h2 : Nat.sqrt bs.length * Nat.sqrt bs.length = bs.length := by tauto
    rw [filterMat_length, h2]

theorem redBits_getD (bs : List Bool) (k n i j : ℕ) (hk : k ≠ 0) (hsq : bs.length = n * n)
    (hi : i < n) (hj : j < n) :
    (redBits bs k).getD (i * n + j) false = (bs.getD (i * n + j) false && decide (i % k ≠ j % k)) := by
  have hsqrt : Nat.sqrt bs.length = n := by rw [hsq]; exact Nat.sqrt_eq n
  unfold redBits
  rw [hsqrt]
  have hcond : ¬(k = 0 ∨ n * n ≠ bs.length) := by
    rintro (h1 | h2)
    · exact hk h1
    · exact h2 hsq.symm
  rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
  have h := filterMat_getD k n n bs i j hi hj (le_refl n)
  simpa using h

theorem red_iff (p : List Bool × ℕ) :
    (∃ (n : ℕ) (S : Finset ℕ), p.1.length = n * n ∧ S.card = p.2 ∧
      (∀ i : ℕ, i ∈ S → i < n) ∧
      (∀ i : ℕ, i ∈ S → ∀ j : ℕ, j ∈ S → i ≠ j → p.1.getD (i * n + j) false = true) ∧
      ∀ i : ℕ, i ∈ S → ∀ j : ℕ, j ∈ S → i % p.2 = j % p.2 → i = j) ↔
    (∃ (n : ℕ) (S : Finset ℕ), (red p).1.length = n * n ∧ S.card = (red p).2 ∧
      (∀ i : ℕ, i ∈ S → i < n) ∧
      ∀ i : ℕ, i ∈ S → ∀ j : ℕ, j ∈ S → i ≠ j → (red p).1.getD (i * n + j) false = true) := by
  rcases p with ⟨bs, k⟩
  simp only [red, redBits_length]
  by_cases hk : k = 0
  · subst hk
    constructor
    · rintro ⟨n, S, hlen, hcard, hlt, _, _⟩
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨n, ∅, hlen, rfl, by simp, by simp⟩
    · rintro ⟨n, S, hlen, hcard, hlt, _⟩
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨n, ∅, hlen, rfl, by simp, by simp, by simp⟩
  · constructor
    · rintro ⟨n, S, hlen, hcard, hlt, hedge, hcol⟩
      refine ⟨n, S, hlen, hcard, hlt, fun i hi j hj hne => ?_⟩
      rw [redBits_getD bs k n i j hk hlen (hlt i hi) (hlt j hj)]
      have hmod : i % k ≠ j % k := fun heq => hne (hcol i hi j hj heq)
      rw [hedge i hi j hj hne]; simp [hmod]
    · rintro ⟨n, S, hlen, hcard, hlt, hedge⟩
      refine ⟨n, S, hlen, hcard, hlt, ?_, ?_⟩
      · intro i hi j hj hne
        have h := hedge i hi j hj hne
        rw [redBits_getD bs k n i j hk hlen (hlt i hi) (hlt j hj)] at h
        simp only [Bool.and_eq_true] at h
        exact h.1
      · intro i hi j hj hmod
        by_contra hne
        have h := hedge i hi j hj hne
        rw [redBits_getD bs k n i j hk hlen (hlt i hi) (hlt j hj)] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2 hmod

/-! ### 3. Explicit 13-stack `FinTM2` for `red` -/

def sInp : Fin 13 := 0
def sOut : Fin 13 := 1
def sKEnc : Fin 13 := 2
def sKBits : Fin 13 := 3
def sKUn : Fin 13 := 4
def sTmp : Fin 13 := 5
def sLenL : Fin 13 := 6
def sNUn : Fin 13 := 7
def sOdd : Fin 13 := 8
def sIMod : Fin 13 := 9
def sJMod : Fin 13 := 10
def sJRem : Fin 13 := 11
def sOutRev : Fin 13 := 12

inductive Lab : Type
  | readK
  | bitsLoop | dbl1 | dbl2
  | meas1 | meas2
  | sqrtCheck | sqrtSub | sqrtRest
  | failOdd | failTmp | failN | failK | idCopy
  | sqrtDone | checkK
  | initI1 | initI2 | initIMod1 | initIMod2
  | outerLoop
  | initJ1 | initJ2 | initJMod1 | initJMod2
  | innerLoop | cmpLoop | cmpRestore
  | stepJMod | refillJ1 | refillJ2
  | clearJMod | stepIMod | refillI1 | refillI2
  | doneIMod | doneN | doneK
  | emitOut | emitK
  deriving DecidableEq

instance : Fintype Lab where
  elems := {
    Lab.readK, Lab.bitsLoop, Lab.dbl1, Lab.dbl2, Lab.meas1, Lab.meas2,
    Lab.sqrtCheck, Lab.sqrtSub, Lab.sqrtRest,
    Lab.failOdd, Lab.failTmp, Lab.failN, Lab.failK, Lab.idCopy,
    Lab.sqrtDone, Lab.checkK,
    Lab.initI1, Lab.initI2, Lab.initIMod1, Lab.initIMod2, Lab.outerLoop,
    Lab.initJ1, Lab.initJ2, Lab.initJMod1, Lab.initJMod2,
    Lab.innerLoop, Lab.cmpLoop, Lab.cmpRestore,
    Lab.stepJMod, Lab.refillJ1, Lab.refillJ2,
    Lab.clearJMod, Lab.stepIMod, Lab.refillI1, Lab.refillI2,
    Lab.doneIMod, Lab.doneN, Lab.doneK, Lab.emitOut, Lab.emitK
  }
  complete := fun x => by cases x <;> decide

abbrev MState := Bool × Option Bool

abbrev mcTM : FinTM2 where
  K := Fin 13
  k₀ := sInp
  k₁ := sOut
  Γ := fun _ => Bool
  Λ := Lab
  main := Lab.readK
  σ := MState
  initialState := (false, none)
  m := fun l => match l with
    | Lab.readK =>
      TM2.Stmt.pop sInp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.getD false)
          (TM2.Stmt.push sKEnc (fun _ => true)
            (TM2.Stmt.pop sInp (fun _ o => (false, o))
              (TM2.Stmt.push sKEnc (fun s => s.2.getD false)
                (TM2.Stmt.push sKBits (fun s => s.2.getD false)
                  (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.readK))))))
          (TM2.Stmt.push sKEnc (fun _ => false)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.bitsLoop))))
    | Lab.bitsLoop =>
      TM2.Stmt.pop sKBits (fun _ o => (o.getD false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun s => (s.1, none)) (TM2.Stmt.goto fun _ => Lab.dbl1))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.meas1)))
    | Lab.dbl1 =>
      TM2.Stmt.pop sKUn (fun s o => (s.1, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sTmp (fun _ => true)
            (TM2.Stmt.push sTmp (fun _ => true)
              (TM2.Stmt.load (fun s => (s.1, none)) (TM2.Stmt.goto fun _ => Lab.dbl1))))
          (TM2.Stmt.load (fun s => (s.1, none)) (TM2.Stmt.goto fun _ => Lab.dbl2)))
    | Lab.dbl2 =>
      TM2.Stmt.pop sTmp (fun s o => (s.1, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sKUn (fun _ => true)
            (TM2.Stmt.load (fun s => (s.1, none)) (TM2.Stmt.goto fun _ => Lab.dbl2)))
          (TM2.Stmt.branch (fun s => s.1)
            (TM2.Stmt.push sKUn (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.bitsLoop)))
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.bitsLoop))))
    | Lab.meas1 =>
      TM2.Stmt.pop sInp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sTmp (fun s => s.2.getD false)
            (TM2.Stmt.push sLenL (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.meas1))))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.meas2)))
    | Lab.meas2 =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sInp (fun s => s.2.getD false)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.meas2)))
          (TM2.Stmt.push sOdd (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.sqrtCheck))))
    | Lab.sqrtCheck =>
      TM2.Stmt.pop sLenL (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sLenL (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.sqrtSub)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.sqrtDone)))
    | Lab.sqrtSub =>
      TM2.Stmt.pop sOdd (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sTmp (fun _ => true)
            (TM2.Stmt.pop sLenL (fun _ o => (false, o))
              (TM2.Stmt.branch (fun s => s.2.isSome)
                (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.sqrtSub))
                (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.failOdd)))))
          (TM2.Stmt.push sNUn (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.sqrtRest))))
    | Lab.sqrtRest =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sOdd (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.sqrtRest)))
          (TM2.Stmt.push sOdd (fun _ => true)
            (TM2.Stmt.push sOdd (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.sqrtCheck)))))
    | Lab.failOdd =>
      TM2.Stmt.pop sOdd (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.failOdd))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.failTmp)))
    | Lab.failTmp =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.failTmp))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.failN)))
    | Lab.failN =>
      TM2.Stmt.pop sNUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.failN))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.failK)))
    | Lab.failK =>
      TM2.Stmt.pop sKUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.failK))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.idCopy)))
    | Lab.idCopy =>
      TM2.Stmt.pop sInp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sOutRev (fun s => s.2.getD false)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.idCopy)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.emitOut)))
    | Lab.sqrtDone =>
      TM2.Stmt.pop sOdd (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.sqrtDone))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.checkK)))
    | Lab.checkK =>
      TM2.Stmt.pop sKUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sKUn (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initI1)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.failN)))
    | Lab.initI1 =>
      TM2.Stmt.pop sNUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sTmp (fun _ => true)
            (TM2.Stmt.push sOdd (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initI1))))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initI2)))
    | Lab.initI2 =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sNUn (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initI2)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initIMod1)))
    | Lab.initIMod1 =>
      TM2.Stmt.pop sKUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sTmp (fun _ => true)
            (TM2.Stmt.push sIMod (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initIMod1))))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initIMod2)))
    | Lab.initIMod2 =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sKUn (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initIMod2)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.outerLoop)))
    | Lab.outerLoop =>
      TM2.Stmt.pop sOdd (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initJ1))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.doneIMod)))
    | Lab.initJ1 =>
      TM2.Stmt.pop sNUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sTmp (fun _ => true)
            (TM2.Stmt.push sJRem (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initJ1))))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initJ2)))
    | Lab.initJ2 =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sNUn (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initJ2)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initJMod1)))
    | Lab.initJMod1 =>
      TM2.Stmt.pop sKUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sTmp (fun _ => true)
            (TM2.Stmt.push sJMod (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initJMod1))))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initJMod2)))
    | Lab.initJMod2 =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sKUn (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.initJMod2)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.innerLoop)))
    | Lab.innerLoop =>
      TM2.Stmt.pop sJRem (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.pop sInp (fun _ o => (o.getD false, none))
            (TM2.Stmt.goto fun _ => Lab.cmpLoop))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.clearJMod)))
    | Lab.cmpLoop =>
      TM2.Stmt.pop sIMod (fun s o => (s.1, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.pop sJMod (fun s o => (s.1, o))
            (TM2.Stmt.branch (fun s => s.2.isSome)
              (TM2.Stmt.push sTmp (fun _ => true)
                (TM2.Stmt.load (fun s => (s.1, none)) (TM2.Stmt.goto fun _ => Lab.cmpLoop)))
              (TM2.Stmt.push sIMod (fun _ => true)
                (TM2.Stmt.push sOutRev (fun s => s.1)
                  (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.cmpRestore))))))
          (TM2.Stmt.pop sJMod (fun s o => (s.1, o))
            (TM2.Stmt.branch (fun s => s.2.isSome)
              (TM2.Stmt.push sJMod (fun _ => true)
                (TM2.Stmt.push sOutRev (fun s => s.1)
                  (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.cmpRestore))))
              (TM2.Stmt.push sOutRev (fun _ => false)
                (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.cmpRestore))))))
    | Lab.cmpRestore =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sIMod (fun _ => true)
            (TM2.Stmt.push sJMod (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.cmpRestore))))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.stepJMod)))
    | Lab.stepJMod =>
      TM2.Stmt.pop sJMod (fun _ o => (false, o))
        (TM2.Stmt.pop sJMod (fun _ o => (false, o))
          (TM2.Stmt.branch (fun s => s.2.isSome)
            (TM2.Stmt.push sJMod (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.innerLoop)))
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.refillJ1))))
    | Lab.refillJ1 =>
      TM2.Stmt.pop sKUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sTmp (fun _ => true)
            (TM2.Stmt.push sJMod (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.refillJ1))))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.refillJ2)))
    | Lab.refillJ2 =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sKUn (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.refillJ2)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.innerLoop)))
    | Lab.clearJMod =>
      TM2.Stmt.pop sJMod (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.clearJMod))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.stepIMod)))
    | Lab.stepIMod =>
      TM2.Stmt.pop sIMod (fun _ o => (false, o))
        (TM2.Stmt.pop sIMod (fun _ o => (false, o))
          (TM2.Stmt.branch (fun s => s.2.isSome)
            (TM2.Stmt.push sIMod (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.outerLoop)))
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.refillI1))))
    | Lab.refillI1 =>
      TM2.Stmt.pop sKUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sTmp (fun _ => true)
            (TM2.Stmt.push sIMod (fun _ => true)
              (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.refillI1))))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.refillI2)))
    | Lab.refillI2 =>
      TM2.Stmt.pop sTmp (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sKUn (fun _ => true)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.refillI2)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.outerLoop)))
    | Lab.doneIMod =>
      TM2.Stmt.pop sIMod (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.doneIMod))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.doneN)))
    | Lab.doneN =>
      TM2.Stmt.pop sNUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.doneN))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.doneK)))
    | Lab.doneK =>
      TM2.Stmt.pop sKUn (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.doneK))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.emitOut)))
    | Lab.emitOut =>
      TM2.Stmt.pop sOutRev (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sOut (fun s => s.2.getD false)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.emitOut)))
          (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.emitK)))
    | Lab.emitK =>
      TM2.Stmt.pop sKEnc (fun _ o => (false, o))
        (TM2.Stmt.branch (fun s => s.2.isSome)
          (TM2.Stmt.push sOut (fun s => s.2.getD false)
            (TM2.Stmt.load (fun _ => (false, none)) (TM2.Stmt.goto fun _ => Lab.emitK)))
          TM2.Stmt.halt)

/-! ### 4. Step relation and stack helper -/

abbrev MCfg := mcTM.Cfg

def mkStk (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) :
    ∀ k : mcTM.K, List (mcTM.Γ k) :=
  fun k => match k.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
    | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | _ => a12

def StepsTo (c₁ c₂ : MCfg) (B : ℕ) : Prop :=
  ∃ t, t ≤ B ∧ (flip bind mcTM.step)^[t] (some c₁) = some c₂

theorem StepsTo.refl (c : MCfg) : StepsTo c c 0 :=
  ⟨0, le_refl 0, rfl⟩

theorem StepsTo.trans {c₁ c₂ c₃ : MCfg} {B₁ B₂ : ℕ}
    (h₁ : StepsTo c₁ c₂ B₁) (h₂ : StepsTo c₂ c₃ B₂) : StepsTo c₁ c₃ (B₁ + B₂) := by
  rcases h₁ with ⟨t₁, ht₁, hr₁⟩
  rcases h₂ with ⟨t₂, ht₂, hr₂⟩
  refine ⟨t₂ + t₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, hr₁, hr₂]

theorem StepsTo.weaken {c₁ c₂ : MCfg} {B₁ B₂ : ℕ}
    (h : StepsTo c₁ c₂ B₁) (hle : B₁ ≤ B₂) : StepsTo c₁ c₂ B₂ := by
  rcases h with ⟨t, ht, hr⟩
  exact ⟨t, by omega, hr⟩

theorem StepsTo.one {c₁ c₂ : MCfg} (h : mcTM.step c₁ = some c₂) : StepsTo c₁ c₂ 1 :=
  ⟨1, le_refl 1, by rw [Function.iterate_one]; exact h⟩

theorem mkStk_eq {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : List Bool}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9)
    (h10 : a10 = b10) (h11 : a11 = b11) (h12 : a12 = b12) :
    mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
    mkStk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 := by
  subst_vars; rfl


@[simp] theorem mkStk_0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 0 = a0 := rfl
@[simp] theorem mkStk_1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 1 = a1 := rfl
@[simp] theorem mkStk_2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 2 = a2 := rfl
@[simp] theorem mkStk_3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 3 = a3 := rfl
@[simp] theorem mkStk_4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 4 = a4 := rfl
@[simp] theorem mkStk_5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 5 = a5 := rfl
@[simp] theorem mkStk_6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 6 = a6 := rfl
@[simp] theorem mkStk_7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 7 = a7 := rfl
@[simp] theorem mkStk_8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 8 = a8 := rfl
@[simp] theorem mkStk_9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 9 = a9 := rfl
@[simp] theorem mkStk_10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 10 = a10 := rfl
@[simp] theorem mkStk_11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 11 = a11 := rfl
@[simp] theorem mkStk_12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Bool) : mkStk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 12 = a12 := rfl

macro "mc_step" : tactic =>
  `(tactic| (
    apply StepsTo.one
    change some (TM2.stepAux (mcTM.m _) _ _) = some _
    dsimp only [mcTM, TM2.stepAux, sInp, sOut, sKEnc, sKBits, sKUn, sTmp, sLenL, sNUn,
      sOdd, sIMod, sJMod, sJRem, sOutRev]
    simp only [mkStk_0, mkStk_1, mkStk_2, mkStk_3, mkStk_4, mkStk_5, mkStk_6,
      mkStk_7, mkStk_8, mkStk_9, mkStk_10, mkStk_11, mkStk_12,
      List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
      Option.isSome_none, Option.isSome_some, Option.getD_none, Option.getD_some,
      Bool.cond_true, Bool.cond_false,
      Function.update_self, Function.update_of_ne, decide_eq_true_eq,
      Fin.reduceEq, not_false_eq_true, ne_eq]
    congr 2
    funext k
    fin_cases k <;> rfl))

/-! ### 5. Phase lemmas -/

abbrev U (n : ℕ) : List Bool := List.replicate n true

theorem phase_readK (ds rest kEnc kBits : List Bool) :
    StepsTo
      ⟨some Lab.readK, (false, none),
        mkStk (ds.flatMap (fun b => [true, b]) ++ false :: rest) [] kEnc kBits [] [] [] [] [] [] [] [] []⟩
      ⟨some Lab.bitsLoop, (false, none),
        mkStk rest [] (false :: (ds.flatMap (fun b => [true, b])).reverse ++ kEnc) (ds.reverse ++ kBits) [] [] [] [] [] [] [] [] []⟩
      (ds.length + 1) := by
  induction ds generalizing kEnc kBits with
  | nil =>
    simpa using (show StepsTo _ _ 1 by mc_step)
  | cons b ds ih =>
    have h1 : StepsTo
        ⟨some Lab.readK, (false, none),
          mkStk (true :: b :: (ds.flatMap (fun x => [true, x]) ++ false :: rest)) [] kEnc kBits [] [] [] [] [] [] [] [] []⟩
        ⟨some Lab.readK, (false, none),
          mkStk (ds.flatMap (fun x => [true, x]) ++ false :: rest) [] (b :: true :: kEnc) (b :: kBits) [] [] [] [] [] [] [] [] []⟩
        1 := by mc_step
    have h2 := ih (b :: true :: kEnc) (b :: kBits)
    have h3 := h1.trans h2
    have h3' : StepsTo
        ⟨some Lab.readK, (false, none),
          mkStk ((b :: ds).flatMap (fun x => [true, x]) ++ false :: rest) [] kEnc kBits [] [] [] [] [] [] [] [] []⟩
        ⟨some Lab.bitsLoop, (false, none),
          mkStk rest [] (false :: ((b :: ds).flatMap (fun x => [true, x])).reverse ++ kEnc)
            ((b :: ds).reverse ++ kBits) [] [] [] [] [] [] [] [] []⟩
        (1 + (ds.length + 1)) := by
      simpa only [List.flatMap_cons, List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append] using h3
    exact h3'.weaken (by simp; omega)

theorem phase_dbl1 (a t : ℕ) (b : Bool) (inp kEnc kBits : List Bool) :
    StepsTo
      ⟨some Lab.dbl1, (b, none), mkStk inp [] kEnc kBits (U a) (U t) [] [] [] [] [] [] []⟩
      ⟨some Lab.dbl2, (b, none), mkStk inp [] kEnc kBits [] (U (2 * a + t)) [] [] [] [] [] [] []⟩
      (a + 1) := by
  induction a generalizing t with
  | zero =>
    simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.dbl1, (b, none), mkStk inp [] kEnc kBits (true :: U a) (U t) [] [] [] [] [] [] []⟩
        ⟨some Lab.dbl1, (b, none), mkStk inp [] kEnc kBits (U a) (true :: true :: U t) [] [] [] [] [] [] []⟩
        1 := by mc_step
    have h2 : true :: true :: U t = U (t + 2) := by simp [U, List.replicate_succ]
    rw [h2] at h1
    have h3 := h1.trans (ih (t + 2))
    have heq : 2 * a + (t + 2) = 2 * (a + 1) + t := by omega
    rw [heq] at h3
    exact h3.weaken (by omega)

theorem phase_dbl2 (t a : ℕ) (b : Bool) (inp kEnc kBits : List Bool) :
    StepsTo
      ⟨some Lab.dbl2, (b, none), mkStk inp [] kEnc kBits (U a) (U t) [] [] [] [] [] [] []⟩
      ⟨some Lab.bitsLoop, (false, none), mkStk inp [] kEnc kBits (U (t + a + if b then 1 else 0)) [] [] [] [] [] [] [] []⟩
      (t + 1) := by
  induction t generalizing a with
  | zero =>
    cases b with
    | false => simpa [U] using (show StepsTo _ _ 1 by mc_step)
    | true =>
      have h1 : StepsTo
          ⟨some Lab.dbl2, (true, none), mkStk inp [] kEnc kBits (U a) [] [] [] [] [] [] [] []⟩
          ⟨some Lab.bitsLoop, (false, none), mkStk inp [] kEnc kBits (true :: U a) [] [] [] [] [] [] [] []⟩
          1 := by mc_step
      have h2 : true :: U a = U (0 + a + 1) := by simp [U, List.replicate_succ]
      simpa [h2] using h1
  | succ t ih =>
    have h1 : StepsTo
        ⟨some Lab.dbl2, (b, none), mkStk inp [] kEnc kBits (U a) (true :: U t) [] [] [] [] [] [] []⟩
        ⟨some Lab.dbl2, (b, none), mkStk inp [] kEnc kBits (true :: U a) (U t) [] [] [] [] [] [] []⟩
        1 := by mc_step
    have h2 : true :: U a = U (a + 1) := by simp [U, List.replicate_succ]
    rw [h2] at h1
    have h3 := h1.trans (ih (a + 1))
    have heq : t + (a + 1) + (if b then 1 else 0) = (t + 1) + a + (if b then 1 else 0) := by omega
    rw [heq] at h3
    exact h3.weaken (by omega)

def valBits : List Bool → ℕ → ℕ
  | [], acc => acc
  | b :: ds, acc => valBits ds (2 * acc + if b then 1 else 0)

theorem valBits_append (ds₁ ds₂ : List Bool) (acc : ℕ) :
    valBits (ds₁ ++ ds₂) acc = valBits ds₂ (valBits ds₁ acc) := by
  induction ds₁ generalizing acc with
  | nil => rfl
  | cons b ds₁ ih => exact ih _

theorem valBits_ge (ds : List Bool) (acc : ℕ) : acc ≤ valBits ds acc := by
  induction ds generalizing acc with
  | nil => exact le_refl _
  | cons b ds ih =>
    simp only [valBits]
    have h := ih (2 * acc + if b then 1 else 0)
    omega

theorem bits_rec' (m : ℕ) (h : m ≠ 0) :
    Nat.bits m = decide (m % 2 = 1) :: Nat.bits (m / 2) := by
  by_cases h2 : m % 2 = 1
  · have e : Nat.bits m = Nat.bits (2 * (m / 2) + 1) := congrArg Nat.bits (by omega)
    rw [e, decide_eq_true h2]
    exact Nat.bit1_bits (m / 2)
  · have hk : m / 2 ≠ 0 := by omega
    have e : Nat.bits m = Nat.bits (2 * (m / 2)) := congrArg Nat.bits (by omega)
    rw [e, decide_eq_false h2]
    exact Nat.bit0_bits (m / 2) hk

theorem valBits_reverse_bits (m : ℕ) : valBits (Nat.bits m).reverse 0 = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm; simp [Nat.zero_bits, valBits]
    · rw [bits_rec' m hm, List.reverse_cons, valBits_append, ih (m / 2) (by omega)]
      simp only [valBits]
      by_cases h2 : m % 2 = 1 <;> simp [h2] <;> omega

theorem bits_length_le (m : ℕ) : (Nat.bits m).length ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm; simp [Nat.zero_bits]
    · rw [bits_rec' m hm, List.length_cons]
      have h := ih (m / 2) (by omega)
      omega

theorem phase_bitsLoop (ds : List Bool) (a : ℕ) (inp kEnc : List Bool) :
    StepsTo
      ⟨some Lab.bitsLoop, (false, none), mkStk inp [] kEnc ds (U a) [] [] [] [] [] [] [] []⟩
      ⟨some Lab.meas1, (false, none), mkStk inp [] kEnc [] (U (valBits ds a)) [] [] [] [] [] [] [] []⟩
      (ds.length * (3 * valBits ds a + 3) + 1) := by
  induction ds generalizing a with
  | nil =>
    simpa [valBits] using (show StepsTo _ _ 1 by mc_step)
  | cons b ds ih =>
    have h1 : StepsTo
        ⟨some Lab.bitsLoop, (false, none), mkStk inp [] kEnc (b :: ds) (U a) [] [] [] [] [] [] [] []⟩
        ⟨some Lab.dbl1, (b, none), mkStk inp [] kEnc ds (U a) [] [] [] [] [] [] [] []⟩
        1 := by mc_step
    have h2 : StepsTo
        ⟨some Lab.dbl1, (b, none), mkStk inp [] kEnc ds (U a) (U 0) [] [] [] [] [] [] []⟩
        ⟨some Lab.dbl2, (b, none), mkStk inp [] kEnc ds [] (U (2 * a + 0)) [] [] [] [] [] [] []⟩
        (a + 1) := phase_dbl1 a 0 b inp kEnc ds
    have h3 : StepsTo
        ⟨some Lab.dbl2, (b, none), mkStk inp [] kEnc ds (U 0) (U (2 * a)) [] [] [] [] [] [] []⟩
        ⟨some Lab.bitsLoop, (false, none), mkStk inp [] kEnc ds (U (2 * a + 0 + if b then 1 else 0)) [] [] [] [] [] [] [] []⟩
        (2 * a + 1) := phase_dbl2 (2 * a) 0 b inp kEnc ds
    simp only [U, List.replicate_zero, Nat.add_zero] at h2 h3
    have h4 := ih (2 * a + if b then 1 else 0)
    have hcomb := ((h1.trans h2).trans h3).trans h4
    have ha : a ≤ valBits (b :: ds) a := valBits_ge (b :: ds) a
    have hv : valBits ds (2 * a + if b then 1 else 0) = valBits (b :: ds) a := rfl
    rw [hv] at hcomb
    exact hcomb.weaken (by
      simp only [List.length_cons, Nat.succ_mul]
      omega)

theorem phase_meas1 (bs tmp : List Bool) (l : ℕ) (kEnc : List Bool) (k : ℕ) :
    StepsTo
      ⟨some Lab.meas1, (false, none), mkStk bs [] kEnc [] (U k) tmp (U l) [] [] [] [] [] []⟩
      ⟨some Lab.meas2, (false, none), mkStk [] [] kEnc [] (U k) (bs.reverse ++ tmp) (U (bs.length + l)) [] [] [] [] [] []⟩
      (bs.length + 1) := by
  induction bs generalizing tmp l with
  | nil =>
    simpa using (show StepsTo _ _ 1 by mc_step)
  | cons b bs ih =>
    have h1 : StepsTo
        ⟨some Lab.meas1, (false, none), mkStk (b :: bs) [] kEnc [] (U k) tmp (U l) [] [] [] [] [] []⟩
        ⟨some Lab.meas1, (false, none), mkStk bs [] kEnc [] (U k) (b :: tmp) (true :: U l) [] [] [] [] [] []⟩
        1 := by mc_step
    have hl : true :: U l = U (l + 1) := by simp [U, List.replicate_succ]
    rw [hl] at h1
    have h2 := h1.trans (ih (b :: tmp) (l + 1))
    have hlen : bs.length + (l + 1) = (b :: bs).length + l := by simp; omega
    rw [hlen] at h2
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h2 ⊢
    exact h2.weaken (by simp; omega)

theorem phase_meas2 (tmp inp : List Bool) (kEnc : List Bool) (k l : ℕ) :
    StepsTo
      ⟨some Lab.meas2, (false, none), mkStk inp [] kEnc [] (U k) tmp (U l) [] [] [] [] [] []⟩
      ⟨some Lab.sqrtCheck, (false, none), mkStk (tmp.reverse ++ inp) [] kEnc [] (U k) [] (U l) [] (U 1) [] [] [] []⟩
      (tmp.length + 1) := by
  induction tmp generalizing inp with
  | nil =>
    simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | cons b tmp ih =>
    have h1 : StepsTo
        ⟨some Lab.meas2, (false, none), mkStk inp [] kEnc [] (U k) (b :: tmp) (U l) [] [] [] [] [] []⟩
        ⟨some Lab.meas2, (false, none), mkStk (b :: inp) [] kEnc [] (U k) tmp (U l) [] [] [] [] [] []⟩
        1 := by mc_step
    have h2 := h1.trans (ih (b :: inp))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h2 ⊢
    exact h2.weaken (by simp; omega)

theorem phase_sqrtSub_ok (d r t m : ℕ) (hd : d ≤ r) (inp kEnc : List Bool) (k : ℕ) :
    StepsTo
      ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) (U t) (U r) (U m) (U d) [] [] [] []⟩
      ⟨some Lab.sqrtRest, (false, none), mkStk inp [] kEnc [] (U k) (U (d + t)) (U (r - d)) (U (m + 1)) [] [] [] [] []⟩
      (d + 1) := by
  induction d generalizing r t with
  | zero =>
    have h1 : StepsTo
        ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) (U t) (U r) (U m) [] [] [] [] []⟩
        ⟨some Lab.sqrtRest, (false, none), mkStk inp [] kEnc [] (U k) (U t) (U r) (true :: U m) [] [] [] [] []⟩
        1 := by mc_step
    have hm : true :: U m = U (m + 1) := by simp [U, List.replicate_succ]
    simpa [hm, U] using h1
  | succ d ih =>
    cases r with
    | zero => omega
    | succ r' =>
      have h1 : StepsTo
          ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) (U t) (true :: U r') (U m) (true :: U d) [] [] [] []⟩
          ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) (true :: U t) (U r') (U m) (U d) [] [] [] []⟩
          1 := by mc_step
      have ht : true :: U t = U (t + 1) := by simp [U, List.replicate_succ]
      rw [ht] at h1
      have h2 := h1.trans (ih r' (t + 1) (by omega))
      have heq1 : d + (t + 1) = (d + 1) + t := by omega
      have heq2 : r' - d = (r' + 1) - (d + 1) := by omega
      rw [heq1, heq2] at h2
      simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_sqrtSub_fail (d r t m : ℕ) (hd : r < d) (inp kEnc : List Bool) (k : ℕ) :
    StepsTo
      ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) (U t) (U r) (U m) (U d) [] [] [] []⟩
      ⟨some Lab.failOdd, (false, none), mkStk inp [] kEnc [] (U k) (U (r + 1 + t)) [] (U m) (U (d - r - 1)) [] [] [] []⟩
      (r + 1) := by
  induction r generalizing d t with
  | zero =>
    cases d with
    | zero => omega
    | succ d' =>
      have h1 : StepsTo
          ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U m) (true :: U d') [] [] [] []⟩
          ⟨some Lab.failOdd, (false, none), mkStk inp [] kEnc [] (U k) (true :: U t) [] (U m) (U d') [] [] [] []⟩
          1 := by mc_step
      have ht : true :: U t = U (0 + 1 + t) := by rw [Nat.zero_add, Nat.add_comm]; rfl
      have hd' : true :: U d' = U (d' + 1) := rfl
      rw [ht, hd'] at h1
      exact h1
  | succ r' ih =>
    cases d with
    | zero => omega
    | succ d' =>
      have h1 : StepsTo
          ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) (U t) (true :: U r') (U m) (true :: U d') [] [] [] []⟩
          ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) (true :: U t) (U r') (U m) (U d') [] [] [] []⟩
          1 := by mc_step
      have ht : true :: U t = U (t + 1) := by simp [U, List.replicate_succ]
      rw [ht] at h1
      have h2 := h1.trans (ih d' (t + 1) (by omega))
      have heq1 : r' + 1 + (t + 1) = (r' + 1) + 1 + t := by omega
      have heq2 : d' - r' - 1 = (d' + 1) - (r' + 1) - 1 := by omega
      rw [heq1, heq2] at h2
      simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_sqrtRest (t d r m : ℕ) (inp kEnc : List Bool) (k : ℕ) :
    StepsTo
      ⟨some Lab.sqrtRest, (false, none), mkStk inp [] kEnc [] (U k) (U t) (U r) (U m) (U d) [] [] [] []⟩
      ⟨some Lab.sqrtCheck, (false, none), mkStk inp [] kEnc [] (U k) [] (U r) (U m) (U (t + d + 2)) [] [] [] []⟩
      (t + 1) := by
  induction t generalizing d with
  | zero =>
    have h1 : StepsTo
        ⟨some Lab.sqrtRest, (false, none), mkStk inp [] kEnc [] (U k) [] (U r) (U m) (U d) [] [] [] []⟩
        ⟨some Lab.sqrtCheck, (false, none), mkStk inp [] kEnc [] (U k) [] (U r) (U m) (true :: true :: U d) [] [] [] []⟩
        1 := by mc_step
    have hd : true :: true :: U d = U (0 + d + 2) := by simp [U, List.replicate_succ]
    simpa [hd, U] using h1
  | succ t ih =>
    have h1 : StepsTo
        ⟨some Lab.sqrtRest, (false, none), mkStk inp [] kEnc [] (U k) (true :: U t) (U r) (U m) (U d) [] [] [] []⟩
        ⟨some Lab.sqrtRest, (false, none), mkStk inp [] kEnc [] (U k) (U t) (U r) (U m) (true :: U d) [] [] [] []⟩
        1 := by mc_step
    have hd : true :: U d = U (d + 1) := by simp [U, List.replicate_succ]
    rw [hd] at h1
    have h2 := h1.trans (ih (d + 1))
    have heq : t + (d + 1) + 2 = (t + 1) + d + 2 := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_sqrtCheck (r m : ℕ) (inp kEnc : List Bool) (k : ℕ) :
    let L := m * m + r
    let n := Nat.sqrt L
    (n * n = L → StepsTo
      ⟨some Lab.sqrtCheck, (false, none), mkStk inp [] kEnc [] (U k) [] (U r) (U m) (U (2 * m + 1)) [] [] [] []⟩
      ⟨some Lab.sqrtDone, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U (2 * n + 1)) [] [] [] []⟩
      (5 * r + 5)) ∧
    (n * n ≠ L → ∃ t' m' d', t' ≤ 2 * L + 1 ∧ m' ≤ L ∧ d' ≤ 2 * L + 1 ∧ StepsTo
      ⟨some Lab.sqrtCheck, (false, none), mkStk inp [] kEnc [] (U k) [] (U r) (U m) (U (2 * m + 1)) [] [] [] []⟩
      ⟨some Lab.failOdd, (false, none), mkStk inp [] kEnc [] (U k) (U t') [] (U m') (U d') [] [] [] []⟩
      (5 * r + 5)) := by
  induction r using Nat.strongRecOn generalizing m with
  | ind r ih =>
    dsimp only
    by_cases hr0 : r = 0
    · subst hr0
      have hsq : Nat.sqrt (m * m + 0) = m := by simpa using Nat.sqrt_eq m
      constructor
      · intro _
        rw [hsq]
        have h1 : StepsTo
            ⟨some Lab.sqrtCheck, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U m) (U (2 * m + 1)) [] [] [] []⟩
            ⟨some Lab.sqrtDone, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U m) (U (2 * m + 1)) [] [] [] []⟩
            1 := by mc_step
        exact h1.weaken (by omega)
      · intro hne; exfalso; apply hne; rw [hsq]; omega
    · cases r with
      | zero => contradiction
      | succ r0 =>
        have h1 : StepsTo
            ⟨some Lab.sqrtCheck, (false, none), mkStk inp [] kEnc [] (U k) [] (true :: U r0) (U m) (U (2 * m + 1)) [] [] [] []⟩
            ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) [] (true :: U r0) (U m) (U (2 * m + 1)) [] [] [] []⟩
            1 := by mc_step
        have h1' : StepsTo
            ⟨some Lab.sqrtCheck, (false, none), mkStk inp [] kEnc [] (U k) [] (U (r0 + 1)) (U m) (U (2 * m + 1)) [] [] [] []⟩
            ⟨some Lab.sqrtSub, (false, none), mkStk inp [] kEnc [] (U k) [] (U (r0 + 1)) (U m) (U (2 * m + 1)) [] [] [] []⟩
            1 := by simpa [U, List.replicate_succ] using h1
        by_cases hlt : r0 + 1 < 2 * m + 1
        · have hnot : Nat.sqrt (m * m + (r0 + 1)) * Nat.sqrt (m * m + (r0 + 1)) ≠ m * m + (r0 + 1) := by
            intro heq
            have hle : m ≤ Nat.sqrt (m * m + (r0 + 1)) := by
              rw [Nat.le_sqrt]; omega
            have hlt' : Nat.sqrt (m * m + (r0 + 1)) < m + 1 := by
              rw [Nat.sqrt_lt]; nlinarith
            have hmeq : Nat.sqrt (m * m + (r0 + 1)) = m := by omega
            rw [hmeq] at heq; omega
          constructor
          · intro h; exact absurd h hnot
          · intro _
            have h2 := phase_sqrtSub_fail (2 * m + 1) (r0 + 1) 0 m hlt inp kEnc k
            simp only [U, List.replicate_zero, Nat.add_zero] at h2
            refine ⟨r0 + 1 + 1, m, 2 * m + 1 - (r0 + 1) - 1, ?_, ?_, ?_, (h1'.trans h2).weaken (by omega)⟩
            · nlinarith
            · nlinarith
            · have hm2 : m ≤ m * m := Nat.le_mul_self m
              omega
        · have hge : 2 * m + 1 ≤ r0 + 1 := by omega
          have h2 := phase_sqrtSub_ok (2 * m + 1) (r0 + 1) 0 m hge inp kEnc k
          simp only [U, List.replicate_zero, Nat.add_zero] at h2
          have h3 := phase_sqrtRest (2 * m + 1) 0 (r0 + 1 - (2 * m + 1)) (m + 1) inp kEnc k
          simp only [U, List.replicate_zero, Nat.add_zero] at h3
          have heqD : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
          rw [heqD] at h3
          have hstep := (h1'.trans h2).trans h3
          have hL : (m + 1) * (m + 1) + (r0 + 1 - (2 * m + 1)) = m * m + (r0 + 1) := by
            have hsq1 : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
            omega
          have hrec := ih (r0 + 1 - (2 * m + 1)) (by omega) (m + 1)
          rw [hL] at hrec
          constructor
          · intro hsq
            have hb : 1 + (2 * m + 1 + 1) + (2 * m + 1 + 1) + (5 * (r0 + 1 - (2 * m + 1)) + 5) ≤ 5 * (r0 + 1) + 5 := by omega
            exact (hstep.trans (hrec.1 hsq)).weaken hb
          · intro hnsq
            rcases hrec.2 hnsq with ⟨t', m', d', ht', hm', hd', htr⟩
            have hb : 1 + (2 * m + 1 + 1) + (2 * m + 1 + 1) + (5 * (r0 + 1 - (2 * m + 1)) + 5) ≤ 5 * (r0 + 1) + 5 := by
              clear hrec hnsq ih; omega
            exact ⟨t', m', d', ht', hm', hd', (hstep.trans htr).weaken hb⟩

/-! ### 5b. Clear, copy, emit, and matrix loop helpers -/

theorem phase_emitOut (outRev out kEnc : List Bool) :
    StepsTo
      ⟨some Lab.emitOut, (false, none), mkStk [] out kEnc [] [] [] [] [] [] [] [] [] outRev⟩
      ⟨some Lab.emitK, (false, none), mkStk [] (outRev.reverse ++ out) kEnc [] [] [] [] [] [] [] [] [] []⟩
      (outRev.length + 1) := by
  induction outRev generalizing out with
  | nil => simpa using (show StepsTo _ _ 1 by mc_step)
  | cons b rs ih =>
    have h1 : StepsTo
        ⟨some Lab.emitOut, (false, none), mkStk [] out kEnc [] [] [] [] [] [] [] [] [] (b :: rs)⟩
        ⟨some Lab.emitOut, (false, none), mkStk [] (b :: out) kEnc [] [] [] [] [] [] [] [] [] rs⟩
        1 := by mc_step
    have h2 := h1.trans (ih (b :: out))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h2 ⊢
    exact h2.weaken (by simp; omega)

theorem phase_emitK (kEnc out : List Bool) :
    StepsTo
      ⟨some Lab.emitK, (false, none), mkStk [] out kEnc [] [] [] [] [] [] [] [] [] []⟩
      ⟨none, (false, none), mkStk [] (kEnc.reverse ++ out) [] [] [] [] [] [] [] [] [] [] []⟩
      (kEnc.length + 1) := by
  induction kEnc generalizing out with
  | nil => simpa using (show StepsTo _ _ 1 by mc_step)
  | cons b rs ih =>
    have h1 : StepsTo
        ⟨some Lab.emitK, (false, none), mkStk [] out (b :: rs) [] [] [] [] [] [] [] [] [] []⟩
        ⟨some Lab.emitK, (false, none), mkStk [] (b :: out) rs [] [] [] [] [] [] [] [] [] []⟩
        1 := by mc_step
    have h2 := h1.trans (ih (b :: out))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h2 ⊢
    exact h2.weaken (by simp; omega)

theorem phase_idCopy (inp outRev kEnc : List Bool) :
    StepsTo
      ⟨some Lab.idCopy, (false, none), mkStk inp [] kEnc [] [] [] [] [] [] [] [] [] outRev⟩
      ⟨some Lab.emitOut, (false, none), mkStk [] [] kEnc [] [] [] [] [] [] [] [] [] (inp.reverse ++ outRev)⟩
      (inp.length + 1) := by
  induction inp generalizing outRev with
  | nil => simpa using (show StepsTo _ _ 1 by mc_step)
  | cons b bs ih =>
    have h1 : StepsTo
        ⟨some Lab.idCopy, (false, none), mkStk (b :: bs) [] kEnc [] [] [] [] [] [] [] [] [] outRev⟩
        ⟨some Lab.idCopy, (false, none), mkStk bs [] kEnc [] [] [] [] [] [] [] [] [] (b :: outRev)⟩
        1 := by mc_step
    have h2 := h1.trans (ih (b :: outRev))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h2 ⊢
    exact h2.weaken (by simp; omega)

theorem phase_failOdd (d t m k : ℕ) (inp kEnc : List Bool) :
    StepsTo
      ⟨some Lab.failOdd, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U m) (U d) [] [] [] []⟩
      ⟨some Lab.failTmp, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U m) [] [] [] [] []⟩
      (d + 1) := by
  induction d with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ d ih =>
    have h1 : StepsTo
        ⟨some Lab.failOdd, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U m) (true :: U d) [] [] [] []⟩
        ⟨some Lab.failOdd, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U m) (U d) [] [] [] []⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using (h1.trans ih).weaken (by omega)

theorem phase_failTmp (t m k : ℕ) (inp kEnc : List Bool) :
    StepsTo
      ⟨some Lab.failTmp, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U m) [] [] [] [] []⟩
      ⟨some Lab.failN, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U m) [] [] [] [] []⟩
      (t + 1) := by
  induction t with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ t ih =>
    have h1 : StepsTo
        ⟨some Lab.failTmp, (false, none), mkStk inp [] kEnc [] (U k) (true :: U t) [] (U m) [] [] [] [] []⟩
        ⟨some Lab.failTmp, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U m) [] [] [] [] []⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using (h1.trans ih).weaken (by omega)

theorem phase_failN (m k : ℕ) (inp kEnc : List Bool) :
    StepsTo
      ⟨some Lab.failN, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U m) [] [] [] [] []⟩
      ⟨some Lab.failK, (false, none), mkStk inp [] kEnc [] (U k) [] [] [] [] [] [] [] []⟩
      (m + 1) := by
  induction m with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ m ih =>
    have h1 : StepsTo
        ⟨some Lab.failN, (false, none), mkStk inp [] kEnc [] (U k) [] [] (true :: U m) [] [] [] [] []⟩
        ⟨some Lab.failN, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U m) [] [] [] [] []⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using (h1.trans ih).weaken (by omega)

theorem phase_failK (k : ℕ) (inp kEnc : List Bool) :
    StepsTo
      ⟨some Lab.failK, (false, none), mkStk inp [] kEnc [] (U k) [] [] [] [] [] [] [] []⟩
      ⟨some Lab.idCopy, (false, none), mkStk inp [] kEnc [] [] [] [] [] [] [] [] [] []⟩
      (k + 1) := by
  induction k with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ k ih =>
    have h1 : StepsTo
        ⟨some Lab.failK, (false, none), mkStk inp [] kEnc [] (true :: U k) [] [] [] [] [] [] [] []⟩
        ⟨some Lab.failK, (false, none), mkStk inp [] kEnc [] (U k) [] [] [] [] [] [] [] []⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using (h1.trans ih).weaken (by omega)

theorem phase_sqrtDone (d n k : ℕ) (inp kEnc : List Bool) :
    StepsTo
      ⟨some Lab.sqrtDone, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U d) [] [] [] []⟩
      ⟨some Lab.checkK, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) [] [] [] [] []⟩
      (d + 1) := by
  induction d with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ d ih =>
    have h1 : StepsTo
        ⟨some Lab.sqrtDone, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (true :: U d) [] [] [] []⟩
        ⟨some Lab.sqrtDone, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U d) [] [] [] []⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using (h1.trans ih).weaken (by omega)

/-! Copy loops for outer/inner matrix loops -/

theorem phase_initI1 (a b : ℕ) (inp kEnc : List Bool) (k : ℕ) :
    StepsTo
      ⟨some Lab.initI1, (false, none), mkStk inp [] kEnc [] (U k) (U b) [] (U a) (U b) [] [] [] []⟩
      ⟨some Lab.initI2, (false, none), mkStk inp [] kEnc [] (U k) (U (a + b)) [] [] (U (a + b)) [] [] [] []⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.initI1, (false, none), mkStk inp [] kEnc [] (U k) (U b) [] (true :: U a) (U b) [] [] [] []⟩
        ⟨some Lab.initI1, (false, none), mkStk inp [] kEnc [] (U k) (true :: U b) [] (U a) (true :: U b) [] [] [] []⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_initI2 (a b c : ℕ) (inp kEnc : List Bool) (k : ℕ) :
    StepsTo
      ⟨some Lab.initI2, (false, none), mkStk inp [] kEnc [] (U k) (U a) [] (U b) (U c) [] [] [] []⟩
      ⟨some Lab.initIMod1, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U (a + b)) (U c) [] [] [] []⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.initI2, (false, none), mkStk inp [] kEnc [] (U k) (true :: U a) [] (U b) (U c) [] [] [] []⟩
        ⟨some Lab.initI2, (false, none), mkStk inp [] kEnc [] (U k) (U a) [] (true :: U b) (U c) [] [] [] []⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_initIMod1 (a b n c : ℕ) (inp kEnc : List Bool) :
    StepsTo
      ⟨some Lab.initIMod1, (false, none), mkStk inp [] kEnc [] (U a) (U b) [] (U n) (U c) (U b) [] [] []⟩
      ⟨some Lab.initIMod2, (false, none), mkStk inp [] kEnc [] [] (U (a + b)) [] (U n) (U c) (U (a + b)) [] [] []⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.initIMod1, (false, none), mkStk inp [] kEnc [] (true :: U a) (U b) [] (U n) (U c) (U b) [] [] []⟩
        ⟨some Lab.initIMod1, (false, none), mkStk inp [] kEnc [] (U a) (true :: U b) [] (U n) (U c) (true :: U b) [] [] []⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_initIMod2 (a b n c im : ℕ) (inp kEnc : List Bool) :
    StepsTo
      ⟨some Lab.initIMod2, (false, none), mkStk inp [] kEnc [] (U b) (U a) [] (U n) (U c) (U im) [] [] []⟩
      ⟨some Lab.outerLoop, (false, none), mkStk inp [] kEnc [] (U (a + b)) [] [] (U n) (U c) (U im) [] [] []⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.initIMod2, (false, none), mkStk inp [] kEnc [] (U b) (true :: U a) [] (U n) (U c) (U im) [] [] []⟩
        ⟨some Lab.initIMod2, (false, none), mkStk inp [] kEnc [] (true :: U b) (U a) [] (U n) (U c) (U im) [] [] []⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_initJ1 (a b k ir im : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.initJ1, (false, none), mkStk inp [] kEnc [] (U k) (U b) [] (U a) (U ir) (U im) [] (U b) outRev⟩
      ⟨some Lab.initJ2, (false, none), mkStk inp [] kEnc [] (U k) (U (a + b)) [] [] (U ir) (U im) [] (U (a + b)) outRev⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.initJ1, (false, none), mkStk inp [] kEnc [] (U k) (U b) [] (true :: U a) (U ir) (U im) [] (U b) outRev⟩
        ⟨some Lab.initJ1, (false, none), mkStk inp [] kEnc [] (U k) (true :: U b) [] (U a) (U ir) (U im) [] (true :: U b) outRev⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_initJ2 (a b k ir im jr : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.initJ2, (false, none), mkStk inp [] kEnc [] (U k) (U a) [] (U b) (U ir) (U im) [] (U jr) outRev⟩
      ⟨some Lab.initJMod1, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U (a + b)) (U ir) (U im) [] (U jr) outRev⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.initJ2, (false, none), mkStk inp [] kEnc [] (U k) (true :: U a) [] (U b) (U ir) (U im) [] (U jr) outRev⟩
        ⟨some Lab.initJ2, (false, none), mkStk inp [] kEnc [] (U k) (U a) [] (true :: U b) (U ir) (U im) [] (U jr) outRev⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_initJMod1 (a b n ir im jr : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.initJMod1, (false, none), mkStk inp [] kEnc [] (U a) (U b) [] (U n) (U ir) (U im) (U b) (U jr) outRev⟩
      ⟨some Lab.initJMod2, (false, none), mkStk inp [] kEnc [] [] (U (a + b)) [] (U n) (U ir) (U im) (U (a + b)) (U jr) outRev⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.initJMod1, (false, none), mkStk inp [] kEnc [] (true :: U a) (U b) [] (U n) (U ir) (U im) (U b) (U jr) outRev⟩
        ⟨some Lab.initJMod1, (false, none), mkStk inp [] kEnc [] (U a) (true :: U b) [] (U n) (U ir) (U im) (true :: U b) (U jr) outRev⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_initJMod2 (a b n ir im jm jr : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.initJMod2, (false, none), mkStk inp [] kEnc [] (U b) (U a) [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
      ⟨some Lab.innerLoop, (false, none), mkStk inp [] kEnc [] (U (a + b)) [] [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.initJMod2, (false, none), mkStk inp [] kEnc [] (U b) (true :: U a) [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
        ⟨some Lab.initJMod2, (false, none), mkStk inp [] kEnc [] (true :: U b) (U a) [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_cmpRestore (t k n ir im jm jr : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.cmpRestore, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
      ⟨some Lab.stepJMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U (t + im)) (U (t + jm)) (U jr) outRev⟩
      (t + 1) := by
  induction t generalizing im jm with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ t ih =>
    have h1 : StepsTo
        ⟨some Lab.cmpRestore, (false, none), mkStk inp [] kEnc [] (U k) (true :: U t) [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
        ⟨some Lab.cmpRestore, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) (true :: U im) (true :: U jm) (U jr) outRev⟩
        1 := by mc_step
    have hi : true :: U im = U (im + 1) := by simp [U, List.replicate_succ]
    have hj : true :: U jm = U (jm + 1) := by simp [U, List.replicate_succ]
    rw [hi, hj] at h1
    have h2 := h1.trans (ih (im + 1) (jm + 1))
    have heq1 : t + (im + 1) = (t + 1) + im := by omega
    have heq2 : t + (jm + 1) = (t + 1) + jm := by omega
    rw [heq1, heq2] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_cmpLoop (im jm t k n ir jr : ℕ) (b : Bool) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.cmpLoop, (b, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
      ⟨some Lab.stepJMod, (false, none),
        mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U (t + im)) (U (t + jm)) (U jr) ((b && decide (im ≠ jm)) :: outRev)⟩
      (2 * min im jm + t + 2) := by
  induction im generalizing jm t with
  | zero =>
    cases jm with
    | zero =>
      have h1 : StepsTo
          ⟨some Lab.cmpLoop, (b, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) [] [] (U jr) outRev⟩
          ⟨some Lab.cmpRestore, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) [] [] (U jr) (false :: outRev)⟩
          1 := by mc_step
      have h2 := phase_cmpRestore t k n ir 0 0 jr inp kEnc (false :: outRev)
      simpa [U] using (h1.trans h2).weaken (by omega)
    | succ jm' =>
      have h1 : StepsTo
          ⟨some Lab.cmpLoop, (b, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) [] (true :: U jm') (U jr) outRev⟩
          ⟨some Lab.cmpRestore, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) [] (true :: U jm') (U jr) (b :: outRev)⟩
          1 := by mc_step
      have h2 := phase_cmpRestore t k n ir 0 (jm' + 1) jr inp kEnc (b :: outRev)
      have hne : decide (0 ≠ jm' + 1) = true := by simp
      simpa [U, List.replicate_succ, hne] using (h1.trans h2).weaken (by omega)
  | succ im' ih =>
    cases jm with
    | zero =>
      have h1 : StepsTo
          ⟨some Lab.cmpLoop, (b, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) (true :: U im') [] (U jr) outRev⟩
          ⟨some Lab.cmpRestore, (false, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) (true :: U im') [] (U jr) (b :: outRev)⟩
          1 := by mc_step
      have h2 := phase_cmpRestore t k n ir (im' + 1) 0 jr inp kEnc (b :: outRev)
      have hne : decide (im' + 1 ≠ 0) = true := by simp
      simpa [U, List.replicate_succ, hne] using (h1.trans h2).weaken (by omega)
    | succ jm' =>
      have h1 : StepsTo
          ⟨some Lab.cmpLoop, (b, none), mkStk inp [] kEnc [] (U k) (U t) [] (U n) (U ir) (true :: U im') (true :: U jm') (U jr) outRev⟩
          ⟨some Lab.cmpLoop, (b, none), mkStk inp [] kEnc [] (U k) (true :: U t) [] (U n) (U ir) (U im') (U jm') (U jr) outRev⟩
          1 := by mc_step
      have ht : true :: U t = U (t + 1) := by simp [U, List.replicate_succ]
      rw [ht] at h1
      have h2 := h1.trans (ih jm' (t + 1))
      have heq1 : t + 1 + im' = t + (im' + 1) := by omega
      have heq2 : t + 1 + jm' = t + (jm' + 1) := by omega
      have heq3 : decide (im' ≠ jm') = decide (im' + 1 ≠ jm' + 1) := by
        by_cases h : im' = jm' <;> simp [h]
      rw [heq1, heq2, heq3] at h2
      simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_refillJ1 (a b n ir im jr : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.refillJ1, (false, none), mkStk inp [] kEnc [] (U a) (U b) [] (U n) (U ir) (U im) (U b) (U jr) outRev⟩
      ⟨some Lab.refillJ2, (false, none), mkStk inp [] kEnc [] [] (U (a + b)) [] (U n) (U ir) (U im) (U (a + b)) (U jr) outRev⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.refillJ1, (false, none), mkStk inp [] kEnc [] (true :: U a) (U b) [] (U n) (U ir) (U im) (U b) (U jr) outRev⟩
        ⟨some Lab.refillJ1, (false, none), mkStk inp [] kEnc [] (U a) (true :: U b) [] (U n) (U ir) (U im) (true :: U b) (U jr) outRev⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_refillJ2 (a b n ir im jm jr : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.refillJ2, (false, none), mkStk inp [] kEnc [] (U b) (U a) [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
      ⟨some Lab.innerLoop, (false, none), mkStk inp [] kEnc [] (U (a + b)) [] [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.refillJ2, (false, none), mkStk inp [] kEnc [] (U b) (true :: U a) [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
        ⟨some Lab.refillJ2, (false, none), mkStk inp [] kEnc [] (true :: U b) (U a) [] (U n) (U ir) (U im) (U jm) (U jr) outRev⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_stepJMod (k j n ir im jr : ℕ) (hk : 0 < k) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.stepJMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) (U (k - j % k)) (U jr) outRev⟩
      ⟨some Lab.innerLoop, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) (U (k - (j + 1) % k)) (U jr) outRev⟩
      (2 * k + 3) := by
  have hlt : j % k < k := Nat.mod_lt j hk
  by_cases hlast : j % k + 1 = k
  · have h1 : k - j % k = 1 := by omega
    have h2 : (j + 1) % k = 0 := by
      have : (j + 1) % k = (j % k + 1) % k := by rw [Nat.add_mod]; simp [Nat.mod_mod]
      rw [this, hlast, Nat.mod_self]
    rw [h1, h2, Nat.sub_zero]
    have hs : StepsTo
        ⟨some Lab.stepJMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) [true] (U jr) outRev⟩
        ⟨some Lab.refillJ1, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) [] (U jr) outRev⟩
        1 := by mc_step
    have hr1 := phase_refillJ1 k 0 n ir im jr inp kEnc outRev
    have hr2 := phase_refillJ2 k 0 n ir im k jr inp kEnc outRev
    simp only [U, List.replicate_zero, Nat.add_zero] at hr1 hr2
    simpa [U] using ((hs.trans hr1).trans hr2).weaken (by omega)
  · have hge2 : 2 ≤ k - j % k := by omega
    have h2 : (j + 1) % k = j % k + 1 := by
      have : (j + 1) % k = (j % k + 1) % k := by rw [Nat.add_mod]; simp [Nat.mod_mod]
      rw [this, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k - j % k = m + 2 := ⟨k - j % k - 2, by omega⟩
    rw [hm, h2]
    have hm' : k - (j % k + 1) = m + 1 := by omega
    rw [hm']
    have hs : StepsTo
        ⟨some Lab.stepJMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) (true :: true :: U m) (U jr) outRev⟩
        ⟨some Lab.innerLoop, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) (true :: U m) (U jr) outRev⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using hs.weaken (by omega)

theorem phase_innerLoop (m k n i ir : ℕ) (hk : 0 < k) (hm : m ≤ n)
    (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.innerLoop, (false, none),
        mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U (k - i % k)) (U (k - (n - m) % k)) (U m) outRev⟩
      ⟨some Lab.clearJMod, (false, none),
        mkStk (inp.drop m) [] kEnc [] (U k) [] [] (U n) (U ir) (U (k - i % k)) (U (k - n % k)) []
          ((filterRow k n i m inp).reverse ++ outRev)⟩
      (m * (4 * k + 6) + 1) := by
  induction m generalizing inp outRev with
  | zero =>
    simpa [filterRow, U] using (show StepsTo _ _ 1 by mc_step)
  | succ m ih =>
    have hstep1 : StepsTo
        ⟨some Lab.innerLoop, (false, none),
          mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U (k - i % k)) (U (k - (n - (m + 1)) % k)) (true :: U m) outRev⟩
        ⟨some Lab.cmpLoop, (inp.headD false, none),
          mkStk inp.tail [] kEnc [] (U k) [] [] (U n) (U ir) (U (k - i % k)) (U (k - (n - (m + 1)) % k)) (U m) outRev⟩
        1 := by
      cases inp with
      | nil => mc_step
      | cons b bs => mc_step
    have hcmp := phase_cmpLoop (k - i % k) (k - (n - (m + 1)) % k) 0 k n ir m (inp.headD false) inp.tail kEnc outRev
    simp only [U, List.replicate_zero, Nat.zero_add] at hcmp
    have hne : decide (k - i % k ≠ k - (n - (m + 1)) % k) = decide (i % k ≠ (n - (m + 1)) % k) := by
      have hi : i % k < k := Nat.mod_lt i hk
      have hj : (n - (m + 1)) % k < k := Nat.mod_lt _ hk
      by_cases h : i % k = (n - (m + 1)) % k <;> simp [h] <;> omega
    rw [hne] at hcmp
    have hstepJ := phase_stepJMod k (n - (m + 1)) n ir (k - i % k) m hk inp.tail kEnc
      ((inp.headD false && decide (i % k ≠ (n - (m + 1)) % k)) :: outRev)
    have hidx : n - (m + 1) + 1 = n - m := by omega
    rw [hidx] at hstepJ
    have hrec := ih (by omega) inp.tail ((inp.headD false && decide (i % k ≠ (n - (m + 1)) % k)) :: outRev)
    have hdrop : inp.tail.drop m = inp.drop (m + 1) := by cases inp <;> simp
    rw [hdrop] at hrec
    have hcomb := ((hstep1.trans hcmp).trans hstepJ).trans hrec
    have hmin : min (k - i % k) (k - (n - (m + 1)) % k) ≤ k := by omega
    simp only [filterRow, List.reverse_cons, List.append_assoc, List.singleton_append] at hcomb ⊢
    simpa [U, List.replicate_succ] using hcomb.weaken (by
      have : (m + 1) * (4 * k + 6) + 1 = m * (4 * k + 6) + 1 + (4 * k + 6) := by ring
      omega)

theorem phase_clearJMod (jm k n ir im : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.clearJMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) (U jm) [] outRev⟩
      ⟨some Lab.stepIMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) [] [] outRev⟩
      (jm + 1) := by
  induction jm with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ jm ih =>
    have h1 : StepsTo
        ⟨some Lab.clearJMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) (true :: U jm) [] outRev⟩
        ⟨some Lab.clearJMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U im) (U jm) [] outRev⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using (h1.trans ih).weaken (by omega)

theorem phase_refillI1 (a b n ir : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.refillI1, (false, none), mkStk inp [] kEnc [] (U a) (U b) [] (U n) (U ir) (U b) [] [] outRev⟩
      ⟨some Lab.refillI2, (false, none), mkStk inp [] kEnc [] [] (U (a + b)) [] (U n) (U ir) (U (a + b)) [] [] outRev⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.refillI1, (false, none), mkStk inp [] kEnc [] (true :: U a) (U b) [] (U n) (U ir) (U b) [] [] outRev⟩
        ⟨some Lab.refillI1, (false, none), mkStk inp [] kEnc [] (U a) (true :: U b) [] (U n) (U ir) (true :: U b) [] [] outRev⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_refillI2 (a b n ir im : ℕ) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.refillI2, (false, none), mkStk inp [] kEnc [] (U b) (U a) [] (U n) (U ir) (U im) [] [] outRev⟩
      ⟨some Lab.outerLoop, (false, none), mkStk inp [] kEnc [] (U (a + b)) [] [] (U n) (U ir) (U im) [] [] outRev⟩
      (a + 1) := by
  induction a generalizing b with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ a ih =>
    have h1 : StepsTo
        ⟨some Lab.refillI2, (false, none), mkStk inp [] kEnc [] (U b) (true :: U a) [] (U n) (U ir) (U im) [] [] outRev⟩
        ⟨some Lab.refillI2, (false, none), mkStk inp [] kEnc [] (true :: U b) (U a) [] (U n) (U ir) (U im) [] [] outRev⟩
        1 := by mc_step
    have hb : true :: U b = U (b + 1) := by simp [U, List.replicate_succ]
    rw [hb] at h1
    have h2 := h1.trans (ih (b + 1))
    have heq : a + (b + 1) = (a + 1) + b := by omega
    rw [heq] at h2
    simpa [U, List.replicate_succ] using h2.weaken (by omega)

theorem phase_stepIMod (k i n ir : ℕ) (hk : 0 < k) (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.stepIMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U (k - i % k)) [] [] outRev⟩
      ⟨some Lab.outerLoop, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (U (k - (i + 1) % k)) [] [] outRev⟩
      (2 * k + 3) := by
  have hlt : i % k < k := Nat.mod_lt i hk
  by_cases hlast : i % k + 1 = k
  · have h1 : k - i % k = 1 := by omega
    have h2 : (i + 1) % k = 0 := by
      have : (i + 1) % k = (i % k + 1) % k := by rw [Nat.add_mod]; simp [Nat.mod_mod]
      rw [this, hlast, Nat.mod_self]
    rw [h1, h2, Nat.sub_zero]
    have hs : StepsTo
        ⟨some Lab.stepIMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) [true] [] [] outRev⟩
        ⟨some Lab.refillI1, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) [] [] [] outRev⟩
        1 := by mc_step
    have hr1 := phase_refillI1 k 0 n ir inp kEnc outRev
    have hr2 := phase_refillI2 k 0 n ir k inp kEnc outRev
    simp only [U, List.replicate_zero, Nat.add_zero] at hr1 hr2
    simpa [U] using ((hs.trans hr1).trans hr2).weaken (by omega)
  · have h2 : (i + 1) % k = i % k + 1 := by
      have : (i + 1) % k = (i % k + 1) % k := by rw [Nat.add_mod]; simp [Nat.mod_mod]
      rw [this, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k - i % k = m + 2 := ⟨k - i % k - 2, by omega⟩
    rw [hm, h2]
    have hm' : k - (i % k + 1) = m + 1 := by omega
    rw [hm']
    have hs : StepsTo
        ⟨some Lab.stepIMod, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (true :: true :: U m) [] [] outRev⟩
        ⟨some Lab.outerLoop, (false, none), mkStk inp [] kEnc [] (U k) [] [] (U n) (U ir) (true :: U m) [] [] outRev⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using hs.weaken (by omega)

theorem phase_outerLoop (m k n : ℕ) (hk : 0 < k) (hm : m ≤ n)
    (inp kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.outerLoop, (false, none),
        mkStk inp [] kEnc [] (U k) [] [] (U n) (U m) (U (k - (n - m) % k)) [] [] outRev⟩
      ⟨some Lab.doneIMod, (false, none),
        mkStk (inp.drop (m * n)) [] kEnc [] (U k) [] [] (U n) [] (U (k - n % k)) [] []
          ((filterMat k n m inp).reverse ++ outRev)⟩
      (m * (n * (4 * k + 8) + 5 * k + 10) + 1) := by
  induction m generalizing inp outRev with
  | zero =>
    simpa [filterMat, U] using (show StepsTo _ _ 1 by mc_step)
  | succ m ih =>
    have h1 : StepsTo
        ⟨some Lab.outerLoop, (false, none),
          mkStk inp [] kEnc [] (U k) [] [] (U n) (true :: U m) (U (k - (n - (m + 1)) % k)) [] [] outRev⟩
        ⟨some Lab.initJ1, (false, none),
          mkStk inp [] kEnc [] (U k) [] [] (U n) (U m) (U (k - (n - (m + 1)) % k)) [] [] outRev⟩
        1 := by mc_step
    have hj1 := phase_initJ1 n 0 k m (k - (n - (m + 1)) % k) inp kEnc outRev
    have hj2 := phase_initJ2 n 0 k m (k - (n - (m + 1)) % k) n inp kEnc outRev
    have hjm1 := phase_initJMod1 k 0 n m (k - (n - (m + 1)) % k) n inp kEnc outRev
    have hjm2 := phase_initJMod2 k 0 n m (k - (n - (m + 1)) % k) k n inp kEnc outRev
    simp only [U, List.replicate_zero, Nat.add_zero] at hj1 hj2 hjm1 hjm2
    have hinit := (((h1.trans hj1).trans hj2).trans hjm1).trans hjm2
    have hinner := phase_innerLoop n k n (n - (m + 1)) m hk (le_refl n) inp kEnc outRev
    simp only [Nat.sub_self, Nat.zero_mod, Nat.sub_zero] at hinner
    have hclr := phase_clearJMod (k - n % k) k n m (k - (n - (m + 1)) % k) (inp.drop n) kEnc
      ((filterRow k n (n - (m + 1)) n inp).reverse ++ outRev)
    have hstI := phase_stepIMod k (n - (m + 1)) n m hk (inp.drop n) kEnc
      ((filterRow k n (n - (m + 1)) n inp).reverse ++ outRev)
    have hidx : n - (m + 1) + 1 = n - m := by omega
    rw [hidx] at hstI
    have hrec := ih (by omega) (inp.drop n) ((filterRow k n (n - (m + 1)) n inp).reverse ++ outRev)
    have hdrop : (inp.drop n).drop (m * n) = inp.drop ((m + 1) * n) := by
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
    rw [hdrop] at hrec
    have hcomb := (((hinit.trans hinner).trans hclr).trans hstI).trans hrec
    simp only [filterMat, List.reverse_append, List.append_assoc] at hcomb ⊢
    simpa [U, List.replicate_succ] using hcomb.weaken (by
      have h1' : k - n % k ≤ k := by omega
      have : (m + 1) * (n * (4 * k + 8) + 5 * k + 10) + 1 =
          m * (n * (4 * k + 8) + 5 * k + 10) + 1 + (n * (4 * k + 8) + 5 * k + 10) := by ring
      have : n * (4 * k + 8) = n * (4 * k + 6) + 2 * n := by ring
      omega)

theorem phase_doneIMod (im n k : ℕ) (kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.doneIMod, (false, none), mkStk [] [] kEnc [] (U k) [] [] (U n) [] (U im) [] [] outRev⟩
      ⟨some Lab.doneN, (false, none), mkStk [] [] kEnc [] (U k) [] [] (U n) [] [] [] [] outRev⟩
      (im + 1) := by
  induction im with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ im ih =>
    have h1 : StepsTo
        ⟨some Lab.doneIMod, (false, none), mkStk [] [] kEnc [] (U k) [] [] (U n) [] (true :: U im) [] [] outRev⟩
        ⟨some Lab.doneIMod, (false, none), mkStk [] [] kEnc [] (U k) [] [] (U n) [] (U im) [] [] outRev⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using (h1.trans ih).weaken (by omega)

theorem phase_doneN (n k : ℕ) (kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.doneN, (false, none), mkStk [] [] kEnc [] (U k) [] [] (U n) [] [] [] [] outRev⟩
      ⟨some Lab.doneK, (false, none), mkStk [] [] kEnc [] (U k) [] [] [] [] [] [] [] outRev⟩
      (n + 1) := by
  induction n with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ n ih =>
    have h1 : StepsTo
        ⟨some Lab.doneN, (false, none), mkStk [] [] kEnc [] (U k) [] [] (true :: U n) [] [] [] [] outRev⟩
        ⟨some Lab.doneN, (false, none), mkStk [] [] kEnc [] (U k) [] [] (U n) [] [] [] [] outRev⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using (h1.trans ih).weaken (by omega)

theorem phase_doneK (k : ℕ) (kEnc outRev : List Bool) :
    StepsTo
      ⟨some Lab.doneK, (false, none), mkStk [] [] kEnc [] (U k) [] [] [] [] [] [] [] outRev⟩
      ⟨some Lab.emitOut, (false, none), mkStk [] [] kEnc [] [] [] [] [] [] [] [] [] outRev⟩
      (k + 1) := by
  induction k with
  | zero => simpa [U] using (show StepsTo _ _ 1 by mc_step)
  | succ k ih =>
    have h1 : StepsTo
        ⟨some Lab.doneK, (false, none), mkStk [] [] kEnc [] (true :: U k) [] [] [] [] [] [] [] outRev⟩
        ⟨some Lab.doneK, (false, none), mkStk [] [] kEnc [] (U k) [] [] [] [] [] [] [] outRev⟩
        1 := by mc_step
    simpa [U, List.replicate_succ] using (h1.trans ih).weaken (by omega)

/-! ### 6. End-to-end run of `mcTM` and `ComputableWithin` -/

def timeF (k : ℕ) : ℕ := 20 * k * k + 80 * k + 200

theorem mcTM_run (bs : List Bool) (k : ℕ) :
    StepsTo
      (initList mcTM (encodeNat k ++ bs))
      (haltList mcTM (encodeNat k ++ redBits bs k))
      (timeF k * (bs.length + 1) ^ 1) := by
  have hinit : initList mcTM (encodeNat k ++ bs) =
      ⟨some Lab.readK, (false, none),
        mkStk ((Nat.bits k).flatMap (fun b => [true, b]) ++ false :: bs) [] [] [] [] [] [] [] [] [] [] [] []⟩ := by
    simp only [initList, mcTM, encodeNat, List.append_assoc, List.singleton_append]
    congr 1; funext x; fin_cases x <;> rfl
  have hhalt : haltList mcTM (encodeNat k ++ redBits bs k) =
      ⟨none, (false, none), mkStk [] (encodeNat k ++ redBits bs k) [] [] [] [] [] [] [] [] [] [] []⟩ := by
    simp only [haltList, mcTM]
    congr 1; funext x; fin_cases x <;> rfl
  rw [hinit, hhalt]
  have hkEnc : (false :: ((Nat.bits k).flatMap (fun b => [true, b])).reverse ++ []) = (encodeNat k).reverse := by
    simp [encodeNat]
  have hkEncLen : (encodeNat k).reverse.length ≤ 2 * k + 1 := by
    rw [List.length_reverse]
    simp only [encodeNat, List.length_append, List.length_singleton, List.length_flatMap]
    have hbl := bits_length_le k
    have hsum : ((Nat.bits k).map (fun b => [true, b].length)).sum = 2 * (Nat.bits k).length := by
      induction Nat.bits k with
      | nil => simp
      | cons _ l ih => simp [ih]; omega
    rw [hsum]; omega
  -- Phase 1: readK
  have p1 := phase_readK (Nat.bits k) bs [] []
  rw [hkEnc, List.append_nil] at p1
  -- Phase 2: bitsLoop
  have p2 := phase_bitsLoop (Nat.bits k).reverse 0 bs (encodeNat k).reverse
  rw [valBits_reverse_bits, List.length_reverse] at p2
  simp only [U, List.replicate_zero] at p2
  -- Phase 3: meas1 -> meas2
  have p3 := phase_meas1 bs [] 0 (encodeNat k).reverse k
  simp only [U, List.replicate_zero, List.append_nil, Nat.add_zero] at p3
  have p4 := phase_meas2 bs.reverse [] (encodeNat k).reverse k bs.length
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at p4
  have p14 := ((p1.trans p2).trans p3).trans p4
  have hbl := bits_length_le k
  -- Phase 4: sqrtCheck
  have psq := phase_sqrtCheck bs.length 0 bs (encodeNat k).reverse k
  simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_zero, U, List.replicate_zero] at psq
  set n := Nat.sqrt bs.length
  by_cases hsq : n * n = bs.length
  · have p5 := psq.1 hsq
    have p6 := phase_sqrtDone (2 * n + 1) n k bs (encodeNat k).reverse
    have p16 := (p14.trans p5).trans p6
    by_cases hk0 : k = 0
    · subst hk0
      have hrb : redBits bs 0 = bs := by simp [redBits]
      rw [hrb]
      have p7 : StepsTo
          ⟨some Lab.checkK, (false, none), mkStk bs [] (encodeNat 0).reverse [] [] [] [] (U n) [] [] [] [] []⟩
          ⟨some Lab.failN, (false, none), mkStk bs [] (encodeNat 0).reverse [] [] [] [] (U n) [] [] [] [] []⟩
          1 := by mc_step
      have p8 := phase_failN n 0 bs (encodeNat 0).reverse
      have p9 := phase_failK 0 bs (encodeNat 0).reverse
      have p10 := phase_idCopy bs [] (encodeNat 0).reverse
      have p11 := phase_emitOut bs.reverse [] (encodeNat 0).reverse
      have p12 := phase_emitK (encodeNat 0).reverse bs
      simp only [U, List.replicate_zero, List.append_nil, List.reverse_reverse, List.length_reverse] at p7 p8 p9 p10 p11 p12
      have hall := (((((p16.trans p7).trans p8).trans p9).trans p10).trans p11).trans p12
      have hnle : n ≤ bs.length := Nat.sqrt_le_self bs.length
      simp only [List.length_reverse] at hkEncLen
      exact hall.weaken (by simp only [timeF, pow_one]; omega)
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hrb : redBits bs k = filterMat k n n bs := by
        unfold redBits; dsimp only; rw [ite_eq_right_iff.mpr (fun h => by rcases h with h1 | h2; exact absurd h1 hk0; exact absurd hsq h2)]
      rw [hrb]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have p7 : StepsTo
          ⟨some Lab.checkK, (false, none), mkStk bs [] (encodeNat (k' + 1)).reverse [] (true :: U k') [] [] (U n) [] [] [] [] []⟩
          ⟨some Lab.initI1, (false, none), mkStk bs [] (encodeNat (k' + 1)).reverse [] (true :: U k') [] [] (U n) [] [] [] [] []⟩
          1 := by mc_step
      have p7' : StepsTo
          ⟨some Lab.checkK, (false, none), mkStk bs [] (encodeNat (k' + 1)).reverse [] (U (k' + 1)) [] [] (U n) [] [] [] [] []⟩
          ⟨some Lab.initI1, (false, none), mkStk bs [] (encodeNat (k' + 1)).reverse [] (U (k' + 1)) [] [] (U n) [] [] [] [] []⟩
          1 := by simpa [U, List.replicate_succ] using p7
      have pi1 := phase_initI1 n 0 bs (encodeNat (k' + 1)).reverse (k' + 1)
      have pi2 := phase_initI2 n 0 n bs (encodeNat (k' + 1)).reverse (k' + 1)
      have pim1 := phase_initIMod1 (k' + 1) 0 n n bs (encodeNat (k' + 1)).reverse
      have pim2 := phase_initIMod2 (k' + 1) 0 n n (k' + 1) bs (encodeNat (k' + 1)).reverse
      simp only [U, List.replicate_zero, Nat.add_zero] at pi1 pi2 pim1 pim2
      have pout := phase_outerLoop n (k' + 1) n hkpos (le_refl n) bs (encodeNat (k' + 1)).reverse []
      simp only [Nat.sub_self, Nat.zero_mod, Nat.sub_zero, List.append_nil] at pout
      have hdropAll : bs.drop (n * n) = [] := by rw [hsq]; exact List.drop_length
      rw [hdropAll] at pout
      have pd1 := phase_doneIMod (k' + 1 - n % (k' + 1)) n (k' + 1) (encodeNat (k' + 1)).reverse (filterMat (k' + 1) n n bs).reverse
      have pd2 := phase_doneN n (k' + 1) (encodeNat (k' + 1)).reverse (filterMat (k' + 1) n n bs).reverse
      have pd3 := phase_doneK (k' + 1) (encodeNat (k' + 1)).reverse (filterMat (k' + 1) n n bs).reverse
      have pe1 := phase_emitOut (filterMat (k' + 1) n n bs).reverse [] (encodeNat (k' + 1)).reverse
      have pe2 := phase_emitK (encodeNat (k' + 1)).reverse (filterMat (k' + 1) n n bs)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse, filterMat_length, hsq] at pe1 pe2
      have hall := ((((((((((p16.trans p7').trans pi1).trans pi2).trans pim1).trans pim2).trans pout).trans pd1).trans pd2).trans pd3).trans pe1).trans pe2
      have hnle : n ≤ bs.length := Nat.sqrt_le_self bs.length
      have hrem : k' + 1 - n % (k' + 1) ≤ k' + 1 := by omega
      simp only [List.length_reverse] at hkEncLen
      have hbitsmul : (k' + 1).bits.length * (3 * (k' + 1) + 3) ≤ (k' + 1) * (3 * (k' + 1) + 3) :=
        Nat.mul_le_mul_right _ hbl
      have hnn : n * n = bs.length := hsq
      have hterm1 : 0 ≤ (k' + 1) * (k' + 1) * bs.length := Nat.zero_le _
      have hterm2 : 0 ≤ (k' + 1) * bs.length := Nat.zero_le _
      exact hall.weaken (by
        simp only [timeF, pow_one]
        nlinarith)
  · have hrb : redBits bs k = bs := by
      unfold redBits; dsimp only; rw [if_pos (Or.inr hsq)]
    rw [hrb]
    rcases psq.2 hsq with ⟨t', m', d', ht', hm', hd', p5⟩
    have p6 := phase_failOdd d' t' m' k bs (encodeNat k).reverse
    have p7 := phase_failTmp t' m' k bs (encodeNat k).reverse
    have p8 := phase_failN m' k bs (encodeNat k).reverse
    have p9 := phase_failK k bs (encodeNat k).reverse
    have p10 := phase_idCopy bs [] (encodeNat k).reverse
    have p11 := phase_emitOut bs.reverse [] (encodeNat k).reverse
    have p12 := phase_emitK (encodeNat k).reverse bs
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at p10 p11 p12
    have hall := (((((((p14.trans p5).trans p6).trans p7).trans p8).trans p9).trans p10).trans p11).trans p12
    simp only [List.length_reverse] at hkEncLen
    have hbitsmul : k.bits.length * (3 * k + 3) ≤ k * (3 * k + 3) :=
      Nat.mul_le_mul_right _ hbl
    have hterm1 : 0 ≤ k * k * bs.length := Nat.zero_le _
    have hterm2 : 0 ≤ k * bs.length := Nat.zero_le _
    exact hall.weaken (by
      simp only [timeF, pow_one]
      nlinarith)

theorem list_map_id' (l : List Bool) : l.map (Equiv.refl Bool).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

theorem computableWithin_red :
    ComputableWithin
      (fun p : List Bool × ℕ => encodeNat p.2 ++ p.1)
      (fun p : List Bool × ℕ => encodeNat p.2 ++ p.1)
      red
      (fun p : List Bool × ℕ => timeF p.2 * (p.1.length + 1) ^ 1) := by
  refine ⟨⟨mcTM, Equiv.refl Bool, Equiv.refl Bool⟩, fun p => ?_⟩
  rcases mcTM_run p.1 p.2 with ⟨t, ht, hrun⟩
  refine ⟨⟨⟨t, ?_⟩, ht⟩⟩
  have h1 := list_map_id' (encodeNat p.2 ++ p.1)
  have h2 := list_map_id' (encodeNat (red p).2 ++ (red p).1)
  simpa [h1, h2, red] using hrun

theorem mc_in_w1 :
    let W1 : Set (Set (List Bool × ℕ)) := {Q : Set (List Bool × ℕ) |
      ∃ (r : List Bool × ℕ → List Bool × ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ) (c : ℕ),
        ComputableWithin
          (fun p : List Bool × ℕ => encodeNat p.2 ++ p.1)
          (fun p : List Bool × ℕ => encodeNat p.2 ++ p.1)
          r
          (fun p : List Bool × ℕ => f p.2 * (p.1.length + 1) ^ c) ∧
        (∀ p : List Bool × ℕ, (r p).2 ≤ g p.2) ∧
        ∀ p : List Bool × ℕ, p ∈ Q ↔
          ∃ (n : ℕ) (S : Finset ℕ), (r p).1.length = n * n ∧ S.card = (r p).2 ∧
            (∀ i : ℕ, i ∈ S → i < n) ∧
            ∀ i : ℕ, i ∈ S → ∀ j : ℕ, j ∈ S → i ≠ j → (r p).1.getD (i * n + j) false = true}
    let MC : Set (List Bool × ℕ) := {p |
      ∃ (n : ℕ) (S : Finset ℕ), p.1.length = n * n ∧ S.card = p.2 ∧
        (∀ i : ℕ, i ∈ S → i < n) ∧
        (∀ i : ℕ, i ∈ S → ∀ j : ℕ, j ∈ S → i ≠ j → p.1.getD (i * n + j) false = true) ∧
        ∀ i : ℕ, i ∈ S → ∀ j : ℕ, j ∈ S → i % p.2 = j % p.2 → i = j}
    MC ∈ W1 := by
  exact ⟨red, timeF, id, 1, computableWithin_red, fun p => le_refl p.2, red_iff⟩

end MCInW1

#print axioms MCInW1.mc_in_w1

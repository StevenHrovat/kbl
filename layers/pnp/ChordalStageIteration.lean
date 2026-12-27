import Mathlib

/-!
# Disproof of OpenGoat Truth Row `b211059b7c83` (Chordal Stage Iteration)

## IM Frame

- **COUNT**: 1 main disproof theorem (`not_t_b211059b7c83`), certifying that the exact statement
  of Truth row `b211059b7c83` (`∀ B, Fpt (Stage B) → Fpt (Target B)`) is **FALSE**, proved
  from 2 main pillars:
  1. `not_fpt_target_diagS`: for a primitive-recursive diagonal unary predicate `diagS : ℕ → Bool`
     diagonalizing over all polynomial-time `TM2ComputableAux Bool Bool` machines via a flat
     `MicroMachine` compiler, `Target (B_of diagS)` is not FPT.
  2. `fpt_stage_diagS`: `Stage (B_of diagS)` IS FPT, decided in `f(m) * (|y|^2 + 1)` steps by a
     concrete `FinTM2` (`stageTM`) that checks whether `|y| = n*(n+1)/2`, computes
     `r = min n (m + 2)`, and invokes a finite-support `PartrecToTM2` subroutine for
     `stageCheck diagS m r`.
- **WHY-LINKS**:
  - `stmt-b211` puts `t` and `j` into the FPT parameter `p.2 = Nat.pair k (Nat.pair t j)` of
    `Stage B`, while `Target B` only puts `k = p.2` into its FPT parameter.
  - Because `t ≤ Nat.pair k (Nat.pair t j) = m`, any computation triggered only when `t + 1 ≥ n`
    has `n ≤ m + 1`, so its runtime depends ONLY on the parameter `m = p.2`, allowing arbitrarily
    slow computable predicates `S n` inside `Fpt (Stage (B_of S))`.
  - Meanwhile, `run (B_of S) x 0 n` reaches `t = n - 1` (`pre n n = univ`) at the final step and
    tests `S n` with parameter `k = 0`, forcing `Fpt (Target (B_of S))` to decide `S n` in
    polynomial time `f 0 * ((tri n)^c + 1)`, contradicting diagonalization against all poly-time
    `FinTM2` deciders.
- **TICKS**:
  - `stageTM` runs in `O(|y|^2 + 1)` steps for triangularity verification independent of `m`, plus
    `O(m^2 + 1) + max_{r ≤ m + 2} T_sub(m, r)` steps depending only on `m = p.2`, yielding an
    explicit `f(m) * (|y|^2 + 1)` `DecidableWithin` bound.
  - `compile_TM2` simulates each `FinTM2` step in at most `maxDepth` micro-steps, so a `T`-step
    `FinTM2` run finishes within `T * maxDepth` micro-steps.
- **BREAK**:
  - **False target row `b211059b7c83`**: The cut separating `Fpt B → Fpt (Target B)` (parent row
    `2fde8bb7492a`) through `Stage B` fails because `Stage B` places `(t, j)` into the parameter
    coordinate `p.2 = Nat.pair k (Nat.pair t j)` instead of the input coordinate `p.1`.
  - **Witness**: `B = B_of diagS`, where `(encodeNat n ++ x ++ U ++ W ++ encodeNat idx, k) ∈ B`
    iff `idx = 0 ∧ (U ≠ univ ∨ diagS n = true)`, and `diagS` diagonalizes over all `FinTM2`
    deciders running in time `n * ((tri n)^n + 1)` on `false :: List.replicate (tri n) false`.
-/

/-! ### 1. Hub definitions (copied verbatim from PEqualNP.Defs.CircuitLowerBounds) -/

namespace PEqualNP.CircuitLowerBounds

def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

def DecidableWithin {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ) : Prop :=
  ∃ (f : α → Bool) (c : Turing.TM2ComputableAux Bool Bool), (∀ a, a ∈ S ↔ f a = true) ∧
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((Computability.encodeBool (f a)).map c.outputAlphabet.invFun)) (T a))

end PEqualNP.CircuitLowerBounds

namespace ChordalStageDisproof

open Turing Finset Classical PEqualNP.CircuitLowerBounds

/-! ### 2. Pure math: `encodeNat`, `tri`, `tri1`, `binInc`, `binDec`, and `B_of` -/

theorem bits_inj {m₁ m₂ : ℕ} (h : Nat.bits m₁ = Nat.bits m₂) : m₁ = m₂ := by
  induction m₁ using Nat.binaryRec generalizing m₂ with
  | zero =>
    induction m₂ using Nat.binaryRec with
    | zero => rfl
    | bit b m₂ _ =>
      cases b with
      | false =>
        by_cases hm : m₂ = 0
        · subst hm; simp
        · rw [Nat.bits_append_bit _ _ (fun h0 => absurd h0 hm)] at h
          simp at h
      | true =>
        rw [Nat.bits_append_bit _ _ (fun _ => by decide)] at h
        simp at h
  | bit b₁ m₁ ih =>
    by_cases h1 : b₁ = false ∧ m₁ = 0
    · rcases h1 with ⟨rfl, rfl⟩
      have h0 : Nat.bit false 0 = 0 := rfl
      rw [h0] at h ⊢
      induction m₂ using Nat.binaryRec with
      | zero => rfl
      | bit b₂ m₂ _ =>
        cases b₂ with
        | false =>
          by_cases hm : m₂ = 0
          · subst hm; simp
          · rw [Nat.bits_append_bit _ _ (fun h0 => absurd h0 hm)] at h
            simp at h
        | true =>
          rw [Nat.bits_append_bit _ _ (fun _ => by decide)] at h
          simp at h
    · have hne1 : m₁ = 0 → b₁ = true := by
        intro hm; cases b₁
        · exact absurd ⟨rfl, hm⟩ h1
        · rfl
      rw [Nat.bits_append_bit _ _ hne1] at h
      induction m₂ using Nat.binaryRec with
      | zero =>
        simp at h
      | bit b₂ m₂ _ =>
        by_cases h2 : b₂ = false ∧ m₂ = 0
        · rcases h2 with ⟨rfl, rfl⟩
          simp at h
        · have hne2 : m₂ = 0 → b₂ = true := by
            intro hm; cases b₂
            · exact absurd ⟨rfl, hm⟩ h2
            · rfl
          rw [Nat.bits_append_bit _ _ hne2] at h
          simp only [List.cons.injEq] at h
          rcases h with ⟨rfl, hm⟩
          rw [ih hm]

theorem encodeNat_prefix_inj {m₁ m₂ : ℕ} {r₁ r₂ : List Bool}
    (h : encodeNat m₁ ++ r₁ = encodeNat m₂ ++ r₂) : m₁ = m₂ ∧ r₁ = r₂ := by
  have aux : ∀ (l₁ l₂ r₁ r₂ : List Bool),
      l₁.flatMap (fun b => [true, b]) ++ false :: r₁ =
      l₂.flatMap (fun b => [true, b]) ++ false :: r₂ → l₁ = l₂ ∧ r₁ = r₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ r₁ r₂ h
      cases l₂ with
      | nil => simp at h; exact ⟨rfl, h⟩
      | cons b l₂ => simp [List.flatMap_cons] at h
    | cons b₁ l₁ ih =>
      intro l₂ r₁ r₂ h
      cases l₂ with
      | nil => simp [List.flatMap_cons] at h
      | cons b₂ l₂ =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨_, rfl, htail⟩
        rcases ih l₂ r₁ r₂ htail with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  unfold encodeNat at h
  simp only [List.append_assoc, List.singleton_append] at h
  rcases aux (Nat.bits m₁) (Nat.bits m₂) r₁ r₂ h with ⟨hb, hr⟩
  exact ⟨bits_inj hb, hr⟩

theorem encodeNat_inj {m₁ m₂ : ℕ} (h : encodeNat m₁ = encodeNat m₂) : m₁ = m₂ := by
  have h' : encodeNat m₁ ++ [] = encodeNat m₂ ++ [] := by simpa using h
  exact (encodeNat_prefix_inj h').1

theorem encodeNat_length (m : ℕ) : (encodeNat m).length = 2 * (Nat.bits m).length + 1 := by
  unfold encodeNat
  rw [List.length_append, List.length_singleton]
  have h : ∀ l : List Bool, (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [List.flatMap_cons, ih]; omega
  rw [h]

theorem bits_length_le (m : ℕ) : (Nat.bits m).length ≤ m := by
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    cases b with
    | false =>
      by_cases hm : m = 0
      · subst hm; simp
      · rw [Nat.bits_append_bit _ _ (fun h => absurd h hm), List.length_cons]
        simp; omega
    | true =>
      rw [Nat.bits_append_bit _ _ (fun _ => by decide), List.length_cons]
      simp; omega

def tri (n : ℕ) : ℕ := n * (n - 1) / 2

def tri1 (n : ℕ) : ℕ := n * (n + 1) / 2

theorem tri_succ (n : ℕ) (hn : 1 ≤ n) : tri (n + 1) = tri n + n := by
  unfold tri
  have h1 : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [Nat.add_sub_cancel, h1]
  omega

theorem tri_strictMono {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) : tri a < tri b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases h : a = k
    · subst h; rw [tri_succ a (by omega)]; omega
    · rw [tri_succ k (by omega)]
      have := ih (by omega)
      omega

theorem tri_inj {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : tri a = tri b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd h (ne_of_lt (tri_strictMono ha hlt))
  · exact absurd h.symm (ne_of_lt (tri_strictMono hb hgt))

theorem tri_zero_of_lt_two {n : ℕ} (hn : n < 2) : tri n = 0 := by
  interval_cases n <;> rfl

theorem tri_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < tri n := by
  have h : tri 2 ≤ tri n := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (tri_strictMono (le_refl 2) hlt)
  have h2 : tri 2 = 1 := rfl
  omega

theorem tri1_eq_tri_add (n : ℕ) : tri1 n = tri n + n := by
  unfold tri1 tri
  cases n with
  | zero => rfl
  | succ k =>
    have h1 : (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h1]
    omega

theorem tri1_succ (n : ℕ) : tri1 (n + 1) = tri1 n + (n + 1) := by
  unfold tri1
  have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h1]
  omega

theorem tri1_strictMono : StrictMono tri1 := by
  intro a b hab
  induction b with
  | zero => omega
  | succ k ih =>
    rw [tri1_succ]
    by_cases h : a = k
    · subst h; omega
    · have := ih (by omega); omega

theorem tri1_inj {a b : ℕ} (h : tri1 a = tri1 b) : a = b :=
  tri1_strictMono.injective h

theorem tri1_ge (n : ℕ) : n ≤ tri1 n := by
  rw [tri1_eq_tri_add]; omega

def binInc : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: binInc bs

theorem binInc_bits (m : ℕ) : binInc (Nat.bits m) = Nat.bits (m + 1) := by
  induction m using Nat.binaryRec with
  | zero => simp [binInc]
  | bit b m ih =>
    cases b with
    | false =>
      by_cases hm : m = 0
      · subst hm; simp [binInc]
      · have h2 : Nat.bit false m + 1 = Nat.bit true m := by simp
        rw [Nat.bits_append_bit _ _ (fun h => absurd h hm), h2,
            Nat.bits_append_bit _ _ (fun h => absurd h hm)]
        rfl
    | true =>
      have h1 : Nat.bit true m + 1 = Nat.bit false (m + 1) := by simp; omega
      rw [Nat.bits_append_bit _ _ (fun _ => by decide), h1,
          Nat.bits_append_bit _ _ (fun h => by omega)]
      simp [binInc, ih]

def binDec : List Bool → List Bool
  | [] => []
  | [true] => []
  | true :: b :: bs => false :: b :: bs
  | false :: bs => true :: binDec bs

theorem binDec_bits_succ (m : ℕ) : binDec (Nat.bits (m + 1)) = Nat.bits m := by
  induction m using Nat.binaryRec with
  | zero => simp [binDec]
  | bit b m ih =>
    cases b with
    | false =>
      by_cases hm : m = 0
      · subst hm; simp [binDec]
      · have h1 : Nat.bit false m + 1 = Nat.bit true m := by simp
        rw [h1, Nat.bits_append_bit _ _ (fun _ => by decide),
            Nat.bits_append_bit _ _ (fun h0 => absurd h0 hm)]
        cases hbm : Nat.bits m with
        | nil =>
          have : m = 0 := bits_inj (by simpa using hbm)
          exact absurd this hm
        | cons b' bs => rfl
    | true =>
      have h1 : Nat.bit true m + 1 = Nat.bit false (m + 1) := by simp; omega
      rw [h1, Nat.bits_append_bit _ _ (fun h0 => by omega),
          Nat.bits_append_bit _ _ (fun _ => by decide)]
      simp [binDec, ih]

/-! ### 3. Problem definitions and counterexample family `B_of` -/

abbrev Lang := Set (List Bool × ℕ)
abbrev Code (n : ℕ) := Fin (n * (n - 1) / 2) → Bool
abbrev V (n : ℕ) := Finset (Fin n)

def Fpt (A : Lang) : Prop :=
  ∃ (f : ℕ → ℕ) (c : ℕ),
    DecidableWithin (fun p : List Bool × ℕ => encodeNat p.2 ++ p.1) A
      (fun p => f p.2 * (p.1.length ^ c + 1))

def ask (A : Lang) {n : ℕ} (x : Code n) (U P : V n) (t k : ℕ) : Prop :=
  (encodeNat n ++ List.ofFn x ++ List.ofFn (fun i => decide (i ∈ U)) ++
    List.ofFn (fun i => decide (i ∈ P)) ++ encodeNat t, k) ∈ A

noncomputable def readSet (B : Lang) {n : ℕ} (x : Code n) (U W : V n) (k : ℕ) : Option (V n) :=
  if ask B x U W 0 k then some (univ.filter fun i => ask B x U W (i.val + 1) k) else none

def pre (n t : ℕ) : V n := univ.filter fun i => i.val < t

noncomputable def run (B : Lang) {n : ℕ} (x : Code n) (k : ℕ) : ℕ → Option (V n) :=
  Nat.rec (motive := fun _ => Option (V n)) (some ∅) fun t r =>
    r.bind fun D => readSet B x (pre n (t + 1)) (D ∪ (pre n (t + 1) \ pre n t)) k

def Stage (B : Lang) : Lang :=
  {p | ∃ (n : ℕ) (x : Code n) (D : V n) (t j k : ℕ),
    p.1 = List.ofFn x ++ List.ofFn (fun i => decide (i ∈ D)) ∧ p.2 = Nat.pair k (Nat.pair t j) ∧
    Option.elim (readSet B x (pre n (t + 1)) (D ∪ (pre n (t + 1) \ pre n t)) k)
      False (fun E => j = 0 ∨ ∃ i : Fin n, j = i.val + 1 ∧ i ∈ E)}

def Target (B : Lang) : Lang :=
  {p | ∃ (n : ℕ) (x : Code n), p.1 = List.ofFn x ∧ (run B x p.2 n).isSome}

/-- Counterexample oracle family parameterized by any unary predicate `S : ℕ → Bool`. -/
def B_of (S : ℕ → Bool) : Lang :=
  {p | ∃ (n : ℕ) (x : Code n) (U W : V n),
    p.1 = encodeNat n ++ List.ofFn x ++ List.ofFn (fun i => decide (i ∈ U)) ++
      List.ofFn (fun i => decide (i ∈ W)) ++ encodeNat 0 ∧
    (U ≠ univ ∨ S n = true)}

theorem ask_B_of (S : ℕ → Bool) {n : ℕ} (x : Code n) (U W : V n) (idx k : ℕ) :
    ask (B_of S) x U W idx k ↔ idx = 0 ∧ (U ≠ univ ∨ S n = true) := by
  unfold ask B_of
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨n', x', U', W', heq, hcond⟩
    simp only [List.append_assoc] at heq
    rcases encodeNat_prefix_inj heq with ⟨rfl, hrest⟩
    have hlenX : (List.ofFn x).length = (List.ofFn x').length := by simp
    rcases List.append_inj hrest hlenX with ⟨hx, hrest2⟩
    have hlenU : (List.ofFn (fun i : Fin n => decide (i ∈ U))).length =
        (List.ofFn (fun i : Fin n => decide (i ∈ U'))).length := by simp
    rcases List.append_inj hrest2 hlenU with ⟨hU, hrest3⟩
    have hlenW : (List.ofFn (fun i : Fin n => decide (i ∈ W))).length =
        (List.ofFn (fun i : Fin n => decide (i ∈ W'))).length := by simp
    rcases List.append_inj hrest3 hlenW with ⟨_, hidx⟩
    have hidx0 : idx = 0 := encodeNat_inj hidx
    have hUeq : U = U' := by
      ext i
      have hi := congrArg (fun l => l[i.val]?) hU
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, decide_eq_decide] at hi
      exact hi
    subst hUeq
    exact ⟨hidx0, hcond⟩
  · rintro ⟨rfl, hcond⟩
    exact ⟨n, x, U, W, rfl, hcond⟩

theorem readSet_B_of (S : ℕ → Bool) {n : ℕ} (x : Code n) (U W : V n) (k : ℕ) :
    readSet (B_of S) x U W k = if (U ≠ univ ∨ S n = true) then some ∅ else none := by
  unfold readSet
  by_cases h : U ≠ univ ∨ S n = true
  · have h0 : ask (B_of S) x U W 0 k := (ask_B_of S x U W 0 k).2 ⟨rfl, h⟩
    rw [if_pos h0, if_pos h]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h1
    have := ((ask_B_of S x U W (i.val + 1) k).1 h1).1
    omega
  · have h0 : ¬ ask (B_of S) x U W 0 k := fun ha => h ((ask_B_of S x U W 0 k).1 ha).2
    rw [if_neg h0, if_neg h]

theorem pre_eq_univ_iff (n t : ℕ) : pre n t = univ ↔ n ≤ t := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : t < n := by omega
    have hmem : (⟨t, hlt'⟩ : Fin n) ∈ pre n t := by rw [h]; exact Finset.mem_univ _
    simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    omega
  · intro hle
    ext i
    simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega

theorem run_B_of_lt (S : ℕ → Bool) {n : ℕ} (x : Code n) (k : ℕ) :
    ∀ t, t < n → run (B_of S) x k t = some ∅ := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    change (run (B_of S) x k t).bind _ = some ∅
    rw [ih (by omega)]
    simp only [Option.bind_some, readSet_B_of]
    have hne : pre n (t + 1) ≠ univ := by
      rw [ne_eq, pre_eq_univ_iff]; omega
    rw [if_pos (Or.inl hne)]

theorem run_B_of_n (S : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) (x : Code n) (k : ℕ) :
    (run (B_of S) x k n).isSome ↔ S n = true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change ((run (B_of S) x k m).bind _).isSome ↔ _
  rw [run_B_of_lt S x k m (Nat.lt_succ_self m)]
  simp only [Option.bind_some, readSet_B_of]
  have heq : pre (m + 1) (m + 1) = univ := (pre_eq_univ_iff _ _).2 (le_refl _)
  rw [heq]
  by_cases h : S (m + 1) = true <;> simp [h]

theorem mem_target_B_of (S : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (List.replicate (tri n) false, k) ∈ Target (B_of S) ↔ S n = true := by
  unfold Target
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨m, x, hx, hrun⟩
    have hlen : tri n = tri m := by
      have := congrArg List.length hx
      simpa [tri] using this
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have h0 := tri_zero_of_lt_two (by omega : m < 2)
      have hpos := tri_pos_of_two_le hn
      omega
    have hnm : n = m := tri_inj hn hm2 hlen
    subst hnm
    exact (run_B_of_n S (by omega) x k).1 hrun
  · intro hS
    refine ⟨n, fun _ => false, ?_, (run_B_of_n S (by omega) (fun _ => false) k).2 hS⟩
    apply List.ext_getElem <;> simp [tri]

/-- The pure decision predicate for `Stage (B_of S)` on `(m, r)` where `r = min n (m + 2)`. -/
def stageCheck (S : ℕ → Bool) (m r : ℕ) : Bool :=
  let tj := (Nat.unpair m).2
  let t := (Nat.unpair tj).1
  let j := (Nat.unpair tj).2
  if j ≠ 0 then false
  else if t + 1 < r then true
  else S r

theorem mem_stage_B_of (S : ℕ → Bool) (p : List Bool × ℕ) :
    p ∈ Stage (B_of S) ↔
      ∃ n : ℕ, p.1.length = tri1 n ∧ stageCheck S p.2 (min n (p.2 + 2)) = true := by
  set k0 := (Nat.unpair p.2).1
  set tj0 := (Nat.unpair p.2).2
  set t0 := (Nat.unpair tj0).1
  set j0 := (Nat.unpair tj0).2
  have hp2 : p.2 = Nat.pair k0 (Nat.pair t0 j0) := by
    simp [k0, tj0, t0, j0, Nat.pair_unpair]
  have ht0_le : t0 ≤ p.2 :=
    le_trans (Nat.unpair_left_le tj0) (Nat.unpair_right_le p.2)
  have hcheck : ∀ n : ℕ,
      stageCheck S p.2 (min n (p.2 + 2)) = true ↔
        j0 = 0 ∧ (t0 + 1 < n ∨ S n = true) := by
    intro n
    unfold stageCheck
    change (if j0 ≠ 0 then false else if t0 + 1 < min n (p.2 + 2) then true else S (min n (p.2 + 2))) = true ↔ _
    by_cases hj : j0 = 0
    · simp only [hj, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
      by_cases htn : t0 + 1 < n
      · have hmin : t0 + 1 < min n (p.2 + 2) := by omega
        simp [hmin, htn]
      · have hmin : min n (p.2 + 2) = n := by omega
        rw [hmin]
        simp [htn]
    · simp [hj]
  unfold Stage
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, x, D, t, j, k, hp1, hp2', helim⟩
    have hktj : k = k0 ∧ t = t0 ∧ j = j0 := by
      rw [hp2] at hp2'
      have h1 := congrArg Nat.unpair hp2'
      simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
      have h2 := congrArg Nat.unpair h1.2
      simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
      exact ⟨h1.1.symm, h2.1.symm, h2.2.symm⟩
    rcases hktj with ⟨rfl, rfl, rfl⟩
    refine ⟨n, ?_, (hcheck n).2 ?_⟩
    · rw [hp1, List.length_append, List.length_ofFn, List.length_ofFn, tri1_eq_tri_add, tri]
    · rw [readSet_B_of] at helim
      by_cases hcond : pre n (t0 + 1) ≠ univ ∨ S n = true
      · rw [if_pos hcond] at helim
        simp only [Option.elim_some, Finset.notMem_empty, and_false, exists_false, or_false] at helim
        refine ⟨helim, ?_⟩
        rcases hcond with hne | hS
        · left; rw [ne_eq, pre_eq_univ_iff] at hne; omega
        · right; exact hS
      · rw [if_neg hcond] at helim
        exact False.elim helim
  · rintro ⟨n, hlen, hsc⟩
    rcases (hcheck n).1 hsc with ⟨hj0, hcond⟩
    let x : Code n := fun i => p.1[i.val]'(by rw [hlen, tri1_eq_tri_add, tri]; omega)
    let D : V n := univ.filter fun i : Fin n =>
      p.1[n * (n - 1) / 2 + i.val]'(by rw [hlen, tri1_eq_tri_add, tri]; omega) = true
    refine ⟨n, x, D, t0, j0, k0, ?_, hp2, ?_⟩
    · apply List.ext_getElem
      · rw [List.length_append, List.length_ofFn, List.length_ofFn, hlen, tri1_eq_tri_add, tri]
      · intro i hi1 hi2
        by_cases hlt : i < n * (n - 1) / 2
        · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
        · rw [List.getElem_append_right (by simpa using hlt), List.getElem_ofFn]
          have hidx : n * (n - 1) / 2 + (i - n * (n - 1) / 2) = i := by omega
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, List.length_ofFn, hidx]
          cases p.1[i] <;> rfl
    · rw [readSet_B_of]
      have hcond' : pre n (t0 + 1) ≠ univ ∨ S n = true := by
        rcases hcond with hlt | hS
        · left; rw [ne_eq, pre_eq_univ_iff]; omega
        · right; exact hS
      rw [if_pos hcond']
      simp [hj0]

/-! ### 4. Flat `MicroMachine` simulator, `diagS`, `Primrec diagS`, and `¬ Fpt (Target (B_of diagS))` -/

/-- Flat micro-instruction: `([tag, a, b, c], tbl)` where:
- `tag = 0`: halt
- `tag = 1`: jump to `a`
- `tag = 2`: push `b` onto stack `a`, jump to `c`
- `tag = 3`: peek stack `a`; if empty jump to `b`, if top `x` jump to `tbl[x]?.getD 0`
- `tag = 4`: pop stack `a`; if empty jump to `b`, if top `x` jump to `tbl[x]?.getD 0` -/
abbrev MicroOp := List ℕ × List ℕ

/-- Flat machine header `[numStacks, k₀, k₁, initPC, inF, inT, outT]` + program list. -/
abbrev MicroMachine := List ℕ × List MicroOp

abbrev MicroCfg := Option ℕ × List (List ℕ)

def microApplyOp (op : MicroOp) (stk : List (List ℕ)) : MicroCfg :=
  let tag := (op.1[0]?).getD 0
  let a := (op.1[1]?).getD 0
  let b := (op.1[2]?).getD 0
  let c := (op.1[3]?).getD 0
  let tbl := op.2
  if tag = 0 then (none, stk)
  else if tag = 1 then (some a, stk)
  else if tag = 2 then
    let s := (stk[a]?).getD []
    (some c, stk.set a (b :: s))
  else if tag = 3 then
    match (stk[a]?).getD [] with
    | [] => (some b, stk)
    | x :: _ => (some ((tbl[x]?).getD 0), stk)
  else if tag = 4 then
    match (stk[a]?).getD [] with
    | [] => (some b, stk)
    | x :: xs => (some ((tbl[x]?).getD 0), stk.set a xs)
  else (none, stk)

def microStep (prog : List MicroOp) (cfg : MicroCfg) : MicroCfg :=
  match cfg.1 with
  | none => (none, cfg.2)
  | some pc =>
    match prog[pc]? with
    | none => (none, cfg.2)
    | some op => microApplyOp op cfg.2

theorem microStep_none (prog : List MicroOp) (stk : List (List ℕ)) (k : ℕ) :
    (microStep prog)^[k] (none, stk) = (none, stk) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

def microEval (n budget : ℕ) (mm : MicroMachine) : Bool :=
  let numStacks := (mm.1[0]?).getD 0
  let k₀ := (mm.1[1]?).getD 0
  let k₁ := (mm.1[2]?).getD 0
  let initPC := (mm.1[3]?).getD 0
  let inF := (mm.1[4]?).getD 0
  let outT := (mm.1[6]?).getD 0
  let initStk := (List.replicate numStacks ([] : List ℕ)).set k₀ (List.replicate (tri n + 1) inF)
  let fin := (microStep mm.2)^[budget] (some initPC, initStk)
  match fin.1 with
  | none => decide ((fin.2[k₁]?).getD [] = [outT])
  | some _ => false

def runMicro (e n budget : ℕ) : Bool :=
  match Encodable.decode (α := MicroMachine) e with
  | none => false
  | some mm => microEval n budget mm

def diagS (n : ℕ) : Bool :=
  !(runMicro (Nat.unpair n).1 n (n * ((tri n) ^ n + 1)))

/-! #### Primrec proof for `diagS` -/

theorem primrec_list_replicate {α : Type} [Primcodable α] :
    Primrec₂ (List.replicate : ℕ → α → List α) := by
  have h : Primrec (fun p : ℕ × α => (fun l : List α => p.2 :: l)^[p.1] ([] : List α)) :=
    Primrec.nat_iterate Primrec.fst (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  refine h.of_eq fun ⟨n, x⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', List.replicate_succ, ih]

theorem primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h : Primrec (fun p : ℕ × ℕ => (fun acc : ℕ => p.1 * acc)^[p.2] 1) :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine h.of_eq fun ⟨a, b⟩ => ?_
  dsimp only
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', pow_succ, ih, mul_comm]

theorem primrec_tri : Primrec tri := by
  unfold tri
  exact Primrec.nat_div.comp
    (Primrec.nat_mul.comp Primrec.id (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
    (Primrec.const 2)

theorem primrec_nth0 (idx : ℕ) : Primrec (fun l : List ℕ => (l[idx]?).getD 0) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const idx)) (Primrec.const 0)

theorem primrec_microApplyOp : Primrec₂ microApplyOp := by
  let R := MicroOp × List (List ℕ)
  have hop1 : Primrec (fun r : R => r.1.1) := Primrec.fst.comp Primrec.fst
  have htbl : Primrec (fun r : R => r.1.2) := Primrec.snd.comp Primrec.fst
  have hstk : Primrec (fun r : R => r.2) := Primrec.snd
  have htag : Primrec (fun r : R => (r.1.1[0]?).getD 0) := (primrec_nth0 0).comp hop1
  have ha : Primrec (fun r : R => (r.1.1[1]?).getD 0) := (primrec_nth0 1).comp hop1
  have hb : Primrec (fun r : R => (r.1.1[2]?).getD 0) := (primrec_nth0 2).comp hop1
  have hc : Primrec (fun r : R => (r.1.1[3]?).getD 0) := (primrec_nth0 3).comp hop1
  have hs : Primrec (fun r : R => (r.2[(r.1.1[1]?).getD 0]?).getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hstk ha) (Primrec.const [])
  have hbr2 : Primrec (fun r : R =>
      (some ((r.1.1[3]?).getD 0),
        r.2.set ((r.1.1[1]?).getD 0) ((r.1.1[2]?).getD 0 :: (r.2[(r.1.1[1]?).getD 0]?).getD []))) :=
    Primrec.pair (Primrec.option_some.comp hc)
      (Primrec.list_set.comp hstk (Primrec.pair ha (Primrec.list_cons.comp hb hs)))
  have hbr3 :=
    Primrec.list_casesOn hs
      (Primrec.pair (Primrec.option_some.comp hb) hstk)
      (show Primrec₂ (fun (r : R) (p : ℕ × List ℕ) => (some ((r.1.2[p.1]?).getD 0), r.2)) from
        Primrec.pair
          (Primrec.option_some.comp
            (Primrec.option_getD.comp
              (Primrec.list_getElem?.comp (htbl.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
              (Primrec.const 0)))
          (hstk.comp Primrec.fst))
  have hbr4 :=
    Primrec.list_casesOn hs
      (Primrec.pair (Primrec.option_some.comp hb) hstk)
      (show Primrec₂ (fun (r : R) (p : ℕ × List ℕ) =>
          (some ((r.1.2[p.1]?).getD 0), r.2.set ((r.1.1[1]?).getD 0) p.2)) from
        Primrec.pair
          (Primrec.option_some.comp
            (Primrec.option_getD.comp
              (Primrec.list_getElem?.comp (htbl.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
              (Primrec.const 0)))
          (Primrec.list_set.comp (hstk.comp Primrec.fst)
            (Primrec.pair (ha.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))
  have hres :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.pair (Primrec.const (none : Option ℕ)) hstk)
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
        (Primrec.pair (Primrec.option_some.comp ha) hstk)
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hbr2
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hbr3
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hbr4
              (Primrec.pair (Primrec.const (none : Option ℕ)) hstk)))))
  exact hres.of_eq fun ⟨op, stk⟩ => by
    unfold microApplyOp
    dsimp only
    split_ifs <;> try rfl
    · cases (stk[(op.1[1]?).getD 0]?).getD [] <;> rfl
    · cases (stk[(op.1[1]?).getD 0]?).getD [] <;> rfl

def microLookup (p : List MicroOp × MicroCfg) (pc : ℕ) : MicroCfg :=
  match p.1[pc]? with
  | none => (none, p.2.2)
  | some op => microApplyOp op p.2.2

theorem primrec_microLookup : Primrec₂ microLookup := by
  have h :=
    Primrec.option_casesOn
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.pair (Primrec.const (none : Option ℕ)) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (show Primrec₂ (fun (q : (List MicroOp × MicroCfg) × ℕ) (op : MicroOp) =>
          microApplyOp op q.1.2.2) from
        primrec_microApplyOp.comp Primrec.snd
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  exact h.of_eq fun ⟨p, pc⟩ => by
    unfold microLookup
    cases p.1[pc]? <;> rfl

theorem primrec_microStep : Primrec₂ microStep := by
  have h1 :=
    Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.const (none : Option ℕ)) (Primrec.snd.comp Primrec.snd))
      primrec_microLookup
  exact h1.of_eq fun ⟨prog, cfg⟩ => by
    unfold microStep microLookup
    cases cfg.1 with
    | none => rfl
    | some pc => cases prog[pc]? <;> rfl

theorem primrec_microEval : Primrec (fun q : (ℕ × ℕ) × MicroMachine => microEval q.1.1 q.1.2 q.2) := by
  let Q := (ℕ × ℕ) × MicroMachine
  have hn : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hbud : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hhdr : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hprog : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have hnum : Primrec (fun q : Q => (q.2.1[0]?).getD 0) := (primrec_nth0 0).comp hhdr
  have hk0 : Primrec (fun q : Q => (q.2.1[1]?).getD 0) := (primrec_nth0 1).comp hhdr
  have hk1 : Primrec (fun q : Q => (q.2.1[2]?).getD 0) := (primrec_nth0 2).comp hhdr
  have hinitPC : Primrec (fun q : Q => (q.2.1[3]?).getD 0) := (primrec_nth0 3).comp hhdr
  have hinF : Primrec (fun q : Q => (q.2.1[4]?).getD 0) := (primrec_nth0 4).comp hhdr
  have houtT : Primrec (fun q : Q => (q.2.1[6]?).getD 0) := (primrec_nth0 6).comp hhdr
  have hinitCfg : Primrec (fun q : Q =>
      (some ((q.2.1[3]?).getD 0),
        (List.replicate ((q.2.1[0]?).getD 0) ([] : List ℕ)).set ((q.2.1[1]?).getD 0)
          (List.replicate (tri q.1.1 + 1) ((q.2.1[4]?).getD 0)))) :=
    Primrec.pair (Primrec.option_some.comp hinitPC)
      (Primrec.list_set.comp
        (primrec_list_replicate.comp hnum (Primrec.const ([] : List ℕ)))
        (Primrec.pair hk0
          (primrec_list_replicate.comp
            (Primrec.nat_add.comp (primrec_tri.comp hn) (Primrec.const 1)) hinF)))
  have hfin : Primrec (fun q : Q =>
      (microStep q.2.2)^[q.1.2]
        (some ((q.2.1[3]?).getD 0),
          (List.replicate ((q.2.1[0]?).getD 0) ([] : List ℕ)).set ((q.2.1[1]?).getD 0)
            (List.replicate (tri q.1.1 + 1) ((q.2.1[4]?).getD 0)))) :=
    Primrec.nat_iterate hbud hinitCfg
      (primrec_microStep.comp (hprog.comp Primrec.fst) Primrec.snd)
  let checkAns : MicroCfg × (ℕ × ℕ) → Bool := fun p =>
    Option.casesOn p.1.1 (decide ((p.1.2[p.2.1]?).getD [] = [p.2.2])) (fun _ => false)
  have hcheckAns : Primrec checkAns := by
    refine Primrec.option_casesOn (Primrec.fst.comp Primrec.fst) ?_ (Primrec.const false)
    have hpred : PrimrecPred (fun p : MicroCfg × (ℕ × ℕ) =>
        (p.1.2[p.2.1]?).getD [] = [p.2.2]) :=
      Primrec.eq.comp
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (Primrec.const []))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
    exact (Primrec.ite hpred (Primrec.const true) (Primrec.const false)).of_eq fun p => by
      by_cases h : (p.1.2[p.2.1]?).getD [] = [p.2.2] <;> simp [h]
  exact (hcheckAns.comp (Primrec.pair hfin (Primrec.pair hk1 houtT))).of_eq fun q => by
    unfold microEval checkAns
    dsimp only
    cases ((microStep q.2.2)^[q.1.2] _).1 <;> rfl

theorem primrec_runMicro : Primrec (fun p : (ℕ × ℕ) × ℕ => runMicro p.1.1 p.1.2 p.2) := by
  have hdec : Primrec (fun p : (ℕ × ℕ) × ℕ => Encodable.decode (α := MicroMachine) p.1.1) :=
    Primrec.decode.comp (Primrec.fst.comp Primrec.fst)
  have hstep : Primrec₂ (fun (p : (ℕ × ℕ) × ℕ) (mm : MicroMachine) => microEval p.1.2 p.2 mm) :=
    primrec_microEval.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact (Primrec.option_casesOn hdec (Primrec.const false) hstep).of_eq fun p => by
    unfold runMicro
    cases Encodable.decode (α := MicroMachine) p.1.1 <;> rfl

theorem primrec_diagS : Primrec diagS := by
  unfold diagS
  have he : Primrec (fun n : ℕ => (Nat.unpair n).1) := Primrec.fst.comp Primrec.unpair
  have hbud : Primrec (fun n : ℕ => n * ((tri n) ^ n + 1)) :=
    Primrec.nat_mul.comp Primrec.id
      (Primrec.nat_add.comp (primrec_nat_pow.comp primrec_tri Primrec.id) (Primrec.const 1))
  exact Primrec.not.comp (primrec_runMicro.comp (Primrec.pair (Primrec.pair he Primrec.id) hbud))

/-! #### Compilation of an arbitrary `TM2ComputableAux Bool Bool` into a `MicroMachine` -/

section CompileTM2

variable (c : Turing.TM2ComputableAux Bool Bool)

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def subStmts {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | q@(.push _ _ q') => q :: subStmts q'
  | q@(.peek _ _ q') => q :: subStmts q'
  | q@(.pop _ _ q') => q :: subStmts q'
  | q@(.load _ q') => q :: subStmts q'
  | q@(.branch _ q₁ q₂) => q :: (subStmts q₁ ++ subStmts q₂)
  | q@(.goto _) => [q]
  | q@(.halt) => [q]

theorem self_mem_subStmts {K : Type} {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : q ∈ subStmts q := by
  cases q <;> simp [subStmts]

theorem subStmts_trans {K : Type} {Γ : K → Type} {Λ σ : Type}
    {q₁ q₂ q₃ : TM2.Stmt Γ Λ σ} (h1 : q₂ ∈ subStmts q₁) (h2 : q₃ ∈ subStmts q₂) :
    q₃ ∈ subStmts q₁ := by
  induction q₁ with
  | push _ _ q ih =>
    simp only [subStmts, List.mem_cons] at h1 ⊢
    rcases h1 with rfl | h1
    · simpa [subStmts] using h2
    · exact Or.inr (ih h1)
  | peek _ _ q ih =>
    simp only [subStmts, List.mem_cons] at h1 ⊢
    rcases h1 with rfl | h1
    · simpa [subStmts] using h2
    · exact Or.inr (ih h1)
  | pop _ _ q ih =>
    simp only [subStmts, List.mem_cons] at h1 ⊢
    rcases h1 with rfl | h1
    · simpa [subStmts] using h2
    · exact Or.inr (ih h1)
  | load _ q ih =>
    simp only [subStmts, List.mem_cons] at h1 ⊢
    rcases h1 with rfl | h1
    · simpa [subStmts] using h2
    · exact Or.inr (ih h1)
  | branch _ qa qb iha ihb =>
    simp only [subStmts, List.mem_cons, List.mem_append] at h1 ⊢
    rcases h1 with rfl | h1 | h1
    · simpa [subStmts] using h2
    · exact Or.inr (Or.inl (iha h1))
    · exact Or.inr (Or.inr (ihb h1))
  | goto _ =>
    simp only [subStmts, List.mem_singleton] at h1
    subst h1; exact h2
  | halt =>
    simp only [subStmts, List.mem_singleton] at h1
    subst h1; exact h2

def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtDepth q + 1
  | .peek _ _ q => stmtDepth q + 1
  | .pop _ _ q => stmtDepth q + 1
  | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ => 1
  | .halt => 1

noncomputable def stmtSyms {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} [Fintype σ] :
    TM2.Stmt Γ Λ σ → ∀ k : K, Finset (Γ k)
  | .push k' f q, k =>
      (if h : k' = k then Finset.univ.image (fun v => h ▸ f v) else ∅) ∪ stmtSyms q k
  | .peek _ _ q, k => stmtSyms q k
  | .pop _ _ q, k => stmtSyms q k
  | .load _ q, k => stmtSyms q k
  | .branch _ q₁ q₂, k => stmtSyms q₁ k ∪ stmtSyms q₂ k
  | .goto _, _ => ∅
  | .halt, _ => ∅

theorem stmtSyms_sub {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} [Fintype σ]
    {q₁ q₂ : TM2.Stmt Γ Λ σ} (h : q₂ ∈ subStmts q₁) (k : K) :
    stmtSyms q₂ k ⊆ stmtSyms q₁ k := by
  induction q₁ with
  | push _ _ q ih =>
    simp only [subStmts, List.mem_cons] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ih h) Finset.subset_union_right
  | peek _ _ q ih =>
    simp only [subStmts, List.mem_cons] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact ih h
  | pop _ _ q ih =>
    simp only [subStmts, List.mem_cons] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact ih h
  | load _ q ih =>
    simp only [subStmts, List.mem_cons] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact ih h
  | branch _ qa qb iha ihb =>
    simp only [subStmts, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (iha h) Finset.subset_union_left
    · exact Finset.Subset.trans (ihb h) Finset.subset_union_right
  | goto _ =>
    simp only [subStmts, List.mem_singleton] at h; subst h; exact Finset.Subset.refl _
  | halt =>
    simp only [subStmts, List.mem_singleton] at h; subst h; exact Finset.Subset.refl _

theorem compile_TM2 :
    ∃ (mm : MicroMachine) (K : ℕ), 1 ≤ K ∧
      ∀ (n : ℕ) (ans : Bool) (t : ℕ),
        (flip bind c.tm.step)^[t]
          (some (initList c.tm ((encodeNat 0 ++ List.replicate (tri n) false).map c.inputAlphabet.invFun))) =
          some (haltList c.tm ((Computability.encodeBool ans).map c.outputAlphabet.invFun)) →
        ∀ budget, t * K ≤ budget → runMicro (Encodable.encode mm) n budget = ans := by
  let M := c.tm
  let allStmts : Finset (TM2.Stmt M.Γ M.Λ M.σ) :=
    Finset.univ.biUnion (fun l : M.Λ => (subStmts (M.m l)).toFinset)
  have hmem_m : ∀ l : M.Λ, M.m l ∈ allStmts := fun l =>
    Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, List.mem_toFinset.2 (self_mem_subStmts (M.m l))⟩
  have hmem_sub : ∀ {q₁ q₂}, q₁ ∈ allStmts → q₂ ∈ subStmts q₁ → q₂ ∈ allStmts := by
    intro q₁ q₂ h1 h2
    rcases Finset.mem_biUnion.1 h1 with ⟨l, _, hl⟩
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l,
      List.mem_toFinset.2 (subStmts_trans (List.mem_toFinset.1 hl) h2)⟩
  let reachSyms : ∀ k : M.K, Finset (M.Γ k) := fun k =>
    (Finset.univ.biUnion (fun l : M.Λ => stmtSyms (M.m l) k)) ∪
    (if h : M.k₀ = k then {h ▸ c.inputAlphabet.symm false, h ▸ c.inputAlphabet.symm true} else ∅) ∪
    (if h : M.k₁ = k then {h ▸ c.outputAlphabet.symm false, h ▸ c.outputAlphabet.symm true} else ∅)
  have hpush_mem : ∀ {k f q}, TM2.Stmt.push k f q ∈ allStmts → ∀ v, f v ∈ reachSyms k := by
    intro k f q hq v
    rcases Finset.mem_biUnion.1 hq with ⟨l, _, hl⟩
    have hsub := stmtSyms_sub (List.mem_toFinset.1 hl) k
    have hfv : f v ∈ stmtSyms (TM2.Stmt.push k f q) k := by
      simp only [stmtSyms, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨v, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hsub hfv⟩))
  have hin_mem : ∀ b : Bool, c.inputAlphabet.symm b ∈ reachSyms M.k₀ := by
    intro b
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    simp only [↓reduceDIte]
    cases b <;> simp
  have hout_mem : ∀ b : Bool, c.outputAlphabet.symm b ∈ reachSyms M.k₁ := by
    intro b
    apply Finset.mem_union_right
    simp only [↓reduceDIte]
    cases b <;> simp
  let eK : M.K ≃ Fin (Fintype.card M.K) := Fintype.equivFin M.K
  let Node := {q : TM2.Stmt M.Γ M.Λ M.σ // q ∈ allStmts}
  let PC := Node × M.σ
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let eΓ : ∀ k : M.K, {x : M.Γ k // x ∈ reachSyms k} ≃ Fin (reachSyms k).card :=
    fun k => (reachSyms k).equivFin
  let encVal : ∀ k : M.K, M.Γ k → ℕ := fun k x =>
    if hx : x ∈ reachSyms k then (eΓ k ⟨x, hx⟩).val else 0
  have encVal_inj : ∀ k {x y : M.Γ k}, x ∈ reachSyms k → y ∈ reachSyms k →
      encVal k x = encVal k y → x = y := by
    intro k x y hx hy heq
    simp only [encVal, hx, hy, ↓reduceDIte] at heq
    have hfin : eΓ k ⟨x, hx⟩ = eΓ k ⟨y, hy⟩ := Fin.ext heq
    have hsub := (eΓ k).injective hfin
    exact congrArg Subtype.val hsub
  let pcOf : ∀ (q : TM2.Stmt M.Γ M.Λ M.σ), q ∈ allStmts → M.σ → ℕ :=
    fun q hq v => (ePC (⟨q, hq⟩, v)).val
  let compilePC : Fin (Fintype.card PC) → MicroOp := fun i =>
    let ⟨⟨q, hq⟩, v⟩ := ePC.symm i
    match q, hq with
    | .halt, _ => ([0, 0, 0, 0], [])
    | .goto f, _ => ([1, pcOf (M.m (f v)) (hmem_m (f v)) v, 0, 0], [])
    | .load f q', hq =>
      ([1, pcOf q' (hmem_sub hq (by simp [subStmts, self_mem_subStmts])) (f v), 0, 0], [])
    | .branch p q₁ q₂, hq =>
      let h1 : q₁ ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      let h2 : q₂ ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      ([1, if p v then pcOf q₁ h1 v else pcOf q₂ h2 v, 0, 0], [])
    | .push k f q', hq =>
      let hq' : q' ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      ([2, (eK k).val, encVal k (f v), pcOf q' hq' v], [])
    | .peek k f q', hq =>
      let hq' : q' ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      let tbl : List ℕ := List.ofFn fun idx : Fin (reachSyms k).card =>
        pcOf q' hq' (f v (some ((eΓ k).symm idx).val))
      ([3, (eK k).val, pcOf q' hq' (f v none), 0], tbl)
    | .pop k f q', hq =>
      let hq' : q' ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      let tbl : List ℕ := List.ofFn fun idx : Fin (reachSyms k).card =>
        pcOf q' hq' (f v (some ((eΓ k).symm idx).val))
      ([4, (eK k).val, pcOf q' hq' (f v none), 0], tbl)
  let prog : List MicroOp := List.ofFn compilePC
  let initPC : ℕ := pcOf (M.m M.main) (hmem_m M.main) M.initialState
  let inF : ℕ := encVal M.k₀ (c.inputAlphabet.symm false)
  let inT : ℕ := encVal M.k₀ (c.inputAlphabet.symm true)
  let outT : ℕ := encVal M.k₁ (c.outputAlphabet.symm true)
  let mm : MicroMachine :=
    ([Fintype.card M.K, (eK M.k₀).val, (eK M.k₁).val, initPC, inF, inT, outT], prog)
  let K : ℕ := (Finset.univ.image (fun l : M.Λ => stmtDepth (M.m l))).sup id + 1
  have hK1 : 1 ≤ K := by omega
  have hdepth_le : ∀ l : M.Λ, stmtDepth (M.m l) ≤ K := by
    intro l
    have hle : stmtDepth (M.m l) ≤ (Finset.univ.image (fun l : M.Λ => stmtDepth (M.m l))).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ l))
    omega
  let StkRel (S : ∀ k : M.K, List (M.Γ k)) (stk : List (List ℕ)) : Prop :=
    stk.length = Fintype.card M.K ∧
    (∀ k x, x ∈ S k → x ∈ reachSyms k) ∧
    (∀ k : M.K, stk[(eK k).val]? = some ((S k).map (encVal k)))
  have hprog_at : ∀ (q : TM2.Stmt M.Γ M.Λ M.σ) (hq : q ∈ allStmts) (v : M.σ),
      prog[pcOf q hq v]? = some (compilePC (ePC (⟨q, hq⟩, v))) := by
    intro q hq v
    simp only [prog, pcOf, List.getElem?_ofFn, (ePC (⟨q, hq⟩, v)).isLt, ↓reduceDIte]
  have hstepAux : ∀ (q : TM2.Stmt M.Γ M.Λ M.σ) (hq : q ∈ allStmts) (v : M.σ)
      (S : ∀ k, List (M.Γ k)) (stk : List (List ℕ)),
      StkRel S stk →
      ∃ steps stk', steps ≤ stmtDepth q ∧ StkRel (TM2.stepAux q v S).stk stk' ∧
        (microStep prog)^[steps] (some (pcOf q hq v), stk) =
          ((TM2.stepAux q v S).l.map (fun l => pcOf (M.m l) (hmem_m l) (TM2.stepAux q v S).var), stk') := by
    intro q
    induction q with
    | halt =>
      intro hq v S stk hrel
      refine ⟨1, stk, le_refl 1, hrel, ?_⟩
      rw [Function.iterate_one]
      simp [microStep, microApplyOp, hprog_at _ hq v, compilePC, TM2.stepAux]
    | goto f =>
      intro hq v S stk hrel
      refine ⟨1, stk, le_refl 1, hrel, ?_⟩
      rw [Function.iterate_one]
      simp [microStep, microApplyOp, hprog_at _ hq v, compilePC, TM2.stepAux]
    | load f q' ih =>
      intro hq v S stk hrel
      have hq' : q' ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      rcases ih hq' (f v) S stk hrel with ⟨steps, stk', hle, hrel', hrun⟩
      refine ⟨steps + 1, stk', by simp [stmtDepth]; omega, hrel', ?_⟩
      rw [Function.iterate_succ_apply]
      have h1 : microStep prog (some (pcOf (.load f q') hq v), stk) = (some (pcOf q' hq' (f v)), stk) := by
        simp [microStep, microApplyOp, hprog_at _ hq v, compilePC]
      rw [h1]
      exact hrun
    | branch p q₁ q₂ ih₁ ih₂ =>
      intro hq v S stk hrel
      have h1 : q₁ ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      have h2 : q₂ ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      cases hp : p v
      · rcases ih₂ h2 v S stk hrel with ⟨steps, stk', hle, hrel', hrun⟩
        refine ⟨steps + 1, stk', by simp [stmtDepth]; omega, ?_, ?_⟩
        · simpa [TM2.stepAux, hp] using hrel'
        · rw [Function.iterate_succ_apply]
          have hstep : microStep prog (some (pcOf (.branch p q₁ q₂) hq v), stk) =
              (some (pcOf q₂ h2 v), stk) := by
            simp [microStep, microApplyOp, hprog_at _ hq v, compilePC, hp]
          rw [hstep]
          simpa [TM2.stepAux, hp] using hrun
      · rcases ih₁ h1 v S stk hrel with ⟨steps, stk', hle, hrel', hrun⟩
        refine ⟨steps + 1, stk', by simp [stmtDepth]; omega, ?_, ?_⟩
        · simpa [TM2.stepAux, hp] using hrel'
        · rw [Function.iterate_succ_apply]
          have hstep : microStep prog (some (pcOf (.branch p q₁ q₂) hq v), stk) =
              (some (pcOf q₁ h1 v), stk) := by
            simp [microStep, microApplyOp, hprog_at _ hq v, compilePC, hp]
          rw [hstep]
          simpa [TM2.stepAux, hp] using hrun
    | push k f q' ih =>
      intro hq v S stk hrel
      have hq' : q' ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      let S1 := Function.update S k (f v :: S k)
      let stk1 := stk.set (eK k).val (encVal k (f v) :: (stk[(eK k).val]?).getD [])
      have hrel1 : StkRel S1 stk1 := by
        rcases hrel with ⟨hlen, hreach, hget⟩
        refine ⟨by simp [stk1, hlen], ?_, ?_⟩
        · intro j x hx
          by_cases hjk : j = k
          · subst hjk
            simp only [S1, Function.update_self, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hpush_mem hq v
            · exact hreach j x hx
          · simp only [S1, Function.update_of_ne hjk] at hx
            exact hreach j x hx
        · intro j
          by_cases hjk : j = k
          · subst hjk
            have hlt : (eK j).val < stk.length := by rw [hlen]; exact (eK j).isLt
            simp only [stk1, S1, Function.update_self, List.getElem?_set_self hlt, hget j,
              Option.getD_some, List.map_cons]
          · have hne : (eK k).val ≠ (eK j).val := fun h => hjk (eK.injective (Fin.ext h)).symm
            simp only [stk1, S1, Function.update_of_ne hjk, List.getElem?_set_ne hne, hget j]
      rcases ih hq' v S1 stk1 hrel1 with ⟨steps, stk', hle, hrel', hrun⟩
      refine ⟨steps + 1, stk', by simp [stmtDepth]; omega, hrel', ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : microStep prog (some (pcOf (.push k f q') hq v), stk) =
          (some (pcOf q' hq' v), stk1) := by
        simp [microStep, microApplyOp, hprog_at _ hq v, compilePC, stk1]
      rw [hstep]
      exact hrun
    | peek k f q' ih =>
      intro hq v S stk hrel
      have hq' : q' ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      rcases ih hq' (f v (S k).head?) S stk hrel with ⟨steps, stk', hle, hrel', hrun⟩
      refine ⟨steps + 1, stk', by simp [stmtDepth]; omega, hrel', ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : microStep prog (some (pcOf (.peek k f q') hq v), stk) =
          (some (pcOf q' hq' (f v (S k).head?)), stk) := by
        simp only [microStep, microApplyOp, hprog_at _ hq v, compilePC, Equiv.symm_apply_apply,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          Nat.reduceEqDiff, ↓reduceIte, hrel.2.2 k]
        cases hSk : S k with
        | nil => simp
        | cons x xs =>
          have hx : x ∈ reachSyms k := hrel.2.1 k x (by rw [hSk]; simp)
          simp only [List.map_cons, List.head?_cons, encVal, hx, ↓reduceDIte,
            List.getElem?_ofFn, (eΓ k ⟨x, hx⟩).isLt, Option.getD_some, Fin.eta,
            Equiv.symm_apply_apply]
      rw [hstep]
      exact hrun
    | pop k f q' ih =>
      intro hq v S stk hrel
      have hq' : q' ∈ allStmts := hmem_sub hq (by simp [subStmts, self_mem_subStmts])
      let S1 := Function.update S k (S k).tail
      let stk1 := match (stk[(eK k).val]?).getD [] with
        | [] => stk
        | _ :: xs => stk.set (eK k).val xs
      have hrel1 : StkRel S1 stk1 := by
        rcases hrel with ⟨hlen, hreach, hget⟩
        have hstk1_eq : stk1 = match S k with
            | [] => stk
            | _ :: xs => stk.set (eK k).val (xs.map (encVal k)) := by
          simp only [stk1, hget k, Option.getD_some]
          cases S k <;> rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hstk1_eq]; cases S k <;> simp [hlen]
        · intro j x hx
          by_cases hjk : j = k
          · subst hjk
            simp only [S1, Function.update_self] at hx
            exact hreach j x (List.mem_of_mem_tail hx)
          · simp only [S1, Function.update_of_ne hjk] at hx
            exact hreach j x hx
        · intro j
          rw [hstk1_eq]
          cases hSk : S k with
          | nil =>
            by_cases hjk : j = k
            · subst hjk; simp [S1, hget j, hSk]
            · simp [S1, hjk, hget j]
          | cons x xs =>
            by_cases hjk : j = k
            · subst hjk
              have hlt : (eK j).val < stk.length := by rw [hlen]; exact (eK j).isLt
              simp [S1, List.getElem?_set_self hlt, hSk]
            · have hne : (eK k).val ≠ (eK j).val := fun h => hjk (eK.injective (Fin.ext h)).symm
              simp [S1, hjk, List.getElem?_set_ne hne, hget j]
      rcases ih hq' (f v (S k).head?) S1 stk1 hrel1 with ⟨steps, stk', hle, hrel', hrun⟩
      refine ⟨steps + 1, stk', by simp [stmtDepth]; omega, hrel', ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : microStep prog (some (pcOf (.pop k f q') hq v), stk) =
          (some (pcOf q' hq' (f v (S k).head?)), stk1) := by
        simp only [microStep, microApplyOp, hprog_at _ hq v, compilePC, Equiv.symm_apply_apply,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          Nat.reduceEqDiff, ↓reduceIte, stk1, hrel.2.2 k]
        cases hSk : S k with
        | nil => simp
        | cons x xs =>
          have hx : x ∈ reachSyms k := hrel.2.1 k x (by rw [hSk]; simp)
          simp only [List.map_cons, List.head?_cons, encVal, hx, ↓reduceDIte,
            List.getElem?_ofFn, (eΓ k ⟨x, hx⟩).isLt, Option.getD_some, Fin.eta,
            Equiv.symm_apply_apply]
      rw [hstep]
      exact hrun
  -- Lift single-step simulation to multi-step runs
  have hsim : ∀ (t : ℕ) (d d' : M.Cfg) (stk : List (List ℕ)),
      StkRel d.stk stk →
      (flip bind M.step)^[t] (some d) = some d' →
      ∃ steps stk', steps ≤ t * K ∧ StkRel d'.stk stk' ∧
        (microStep prog)^[steps] (d.l.map (fun l => pcOf (M.m l) (hmem_m l) d.var), stk) =
          (d'.l.map (fun l => pcOf (M.m l) (hmem_m l) d'.var), stk') := by
    intro t
    induction t with
    | zero =>
      intro d d' stk hrel hrun
      cases hrun
      exact ⟨0, stk, Nat.zero_le _, hrel, rfl⟩
    | succ t ih =>
      intro d d' stk hrel hrun
      rw [Function.iterate_succ_apply] at hrun
      rcases d with ⟨l, v, S⟩
      cases l with
      | none =>
        change (flip bind M.step)^[t] none = some d' at hrun
        have hnone : ∀ m, (flip bind M.step)^[m] none = none := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        rw [hnone] at hrun; cases hrun
      | some l =>
        change (flip bind M.step)^[t] (some (TM2.stepAux (M.m l) v S)) = some d' at hrun
        rcases hstepAux (M.m l) (hmem_m l) v S stk hrel with ⟨s1, stk1, hs1, hrel1, hrun1⟩
        rcases ih (TM2.stepAux (M.m l) v S) d' stk1 hrel1 hrun with ⟨s2, stk2, hs2, hrel2, hrun2⟩
        refine ⟨s2 + s1, stk2, ?_, hrel2, ?_⟩
        · have hd := hdepth_le l
          rw [Nat.succ_mul]
          omega
        · rw [Function.iterate_add_apply, Option.map_some, hrun1, hrun2]
  -- Finish: instantiate on input `encodeNat 0 ++ List.replicate (tri n) false`
  refine ⟨mm, K, hK1, fun n ans t hrun budget hbud => ?_⟩
  let inp := (encodeNat 0 ++ List.replicate (tri n) false).map c.inputAlphabet.invFun
  have hinp_eq : inp = List.replicate (tri n + 1) (c.inputAlphabet.symm false) := by
    simp [inp, encodeNat, List.replicate_succ]
  let initStk := (List.replicate (Fintype.card M.K) ([] : List ℕ)).set (eK M.k₀).val
    (List.replicate (tri n + 1) inF)
  have hinit_stk : (initList M inp).stk = Function.update (fun _ => []) M.k₀ inp := by
    funext k
    by_cases hk : k = M.k₀
    · subst hk; simp [initList]
    · simp [initList, hk]
  have hrel0 : StkRel (initList M inp).stk initStk := by
    rw [hinit_stk]
    refine ⟨by simp [initStk], ?_, ?_⟩
    · intro k x hx
      by_cases hk : k = M.k₀
      · subst hk
        rw [Function.update_self, hinp_eq, List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩
        exact hin_mem false
      · rw [Function.update_of_ne hk] at hx; cases hx
    · intro k
      by_cases hk : k = M.k₀
      · subst hk
        have hlt : (eK M.k₀).val < (List.replicate (Fintype.card M.K) ([] : List ℕ)).length := by
          simp [(eK M.k₀).isLt]
        rw [Function.update_self, hinp_eq, List.map_replicate]
        simp only [initStk, List.getElem?_set_self hlt, inF]
      · have hne : (eK M.k₀).val ≠ (eK k).val := fun h => hk (eK.injective (Fin.ext h)).symm
        rw [Function.update_of_ne hk]
        simp only [initStk, List.map_nil, List.getElem?_set_ne hne, List.getElem?_replicate,
          (eK k).isLt, ↓reduceIte]
  rcases hsim t _ _ initStk hrel0 hrun with ⟨steps, stk', hsteps, hrel', hmicro⟩
  simp only [initList, haltList, Option.map_some, Option.map_none] at hmicro
  have hfin : (microStep prog)^[budget] (some initPC, initStk) = (none, stk') := by
    have hsplit : budget = (budget - steps) + steps := by omega
    rw [hsplit, Function.iterate_add_apply, hmicro, microStep_none]
  unfold runMicro
  rw [Encodable.encodek]
  unfold microEval
  simp only [mm, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  change (match ((microStep prog)^[budget] (some initPC, initStk)).1 with
    | none => decide ((((microStep prog)^[budget] (some initPC, initStk)).2[(eK M.k₁).val]?).getD [] = [outT])
    | some _ => false) = ans
  rw [hfin]
  have hhalt_stk : (haltList c.tm ((Computability.encodeBool ans).map c.outputAlphabet.invFun)).stk =
      Function.update (fun _ => []) M.k₁ [c.outputAlphabet.symm ans] := by
    funext k
    by_cases hk : k = M.k₁
    · subst hk; simp [haltList, M, Computability.encodeBool]
    · simp [haltList, M, hk]
  have hstk1 : (stk'[(eK M.k₁).val]?).getD [] = [encVal M.k₁ (c.outputAlphabet.symm ans)] := by
    have h1 := hrel'.2.2 M.k₁
    rw [hhalt_stk, Function.update_self] at h1
    rw [h1]
    rfl
  rw [hstk1]
  cases ans with
  | true => simp [outT]
  | false =>
    simp only [decide_eq_false_iff_not, List.cons.injEq, and_true]
    intro heq
    have hft := encVal_inj M.k₁ (hout_mem false) (hout_mem true) heq
    have := c.outputAlphabet.symm.injective hft
    cases this

end CompileTM2

theorem not_fpt_target_diagS : ¬ Fpt (Target (B_of diagS)) := by
  rintro ⟨f, d, dec, c, hdec, htime⟩
  rcases compile_TM2 c with ⟨mm, K, hK1, hcomp⟩
  let e := Encodable.encode mm
  let n := Nat.pair e (max (f 0 * K) (max d 2))
  have hunp1 : (Nat.unpair n).1 = e := by simp [n]
  have hn_ge : max (f 0 * K) (max d 2) ≤ n := Nat.right_le_pair e _
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right d 2) (le_max_right _ _)) hn_ge
  have hnd : d ≤ n := le_trans (le_trans (le_max_left d 2) (le_max_right _ _)) hn_ge
  have hnfK : f 0 * K ≤ n := le_trans (le_max_left _ _) hn_ge
  let p : List Bool × ℕ := (List.replicate (tri n) false, 0)
  have hdec_eq : dec p = diagS n := by
    have h1 : p ∈ Target (B_of diagS) ↔ dec p = true := hdec p
    have h2 : p ∈ Target (B_of diagS) ↔ diagS n = true := mem_target_B_of diagS hn2 0
    cases hdp : dec p <;> cases hds : diagS n <;> simp_all
  rcases htime p with ⟨⟨⟨steps, hrun⟩, hle⟩⟩
  change steps ≤ f 0 * (p.1.length ^ d + 1) at hle
  rw [hdec_eq] at hrun
  have hlen : p.1.length = tri n := by simp [p]
  rw [hlen] at hle
  have htri1 : 1 ≤ tri n := tri_pos_of_two_le hn2
  have hpow : (tri n) ^ d ≤ (tri n) ^ n := Nat.pow_le_pow_right htri1 hnd
  have hbud : steps * K ≤ n * ((tri n) ^ n + 1) := by
    calc steps * K ≤ (f 0 * ((tri n) ^ d + 1)) * K := Nat.mul_le_mul_right K hle
      _ = (f 0 * K) * ((tri n) ^ d + 1) := by ring
      _ ≤ n * ((tri n) ^ n + 1) := Nat.mul_le_mul hnfK (by omega)
  have hmicro := hcomp n (diagS n) steps hrun (n * ((tri n) ^ n + 1)) hbud
  have hdiag : diagS n = !(runMicro e n (n * ((tri n) ^ n + 1))) := by
    unfold diagS; rw [hunp1]
  rw [hmicro] at hdiag
  cases h : diagS n <;> simp [h] at hdiag

end ChordalStageDisproof


/-! ### 5. Finite `FinTM2` wrapper around `Turing.PartrecToTM2` for `stageCheck diagS` -/

namespace ChordalStageDisproof

open Turing Finset Classical PEqualNP.CircuitLowerBounds

def stageCheckNat (m r : ℕ) : ℕ :=
  if stageCheck diagS m r then 1 else 0

def stageCheckVec (v : List.Vector ℕ 2) : ℕ :=
  stageCheckNat (v.get 0) (v.get 1)

theorem primrec_stageCheckNat : Primrec₂ stageCheckNat := by
  have htj : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have ht : Primrec (fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.1).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp htj)
  have hj : Primrec (fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.1).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp htj)
  have hdiag : Primrec (fun p : ℕ × ℕ => diagS p.2) :=
    primrec_diagS.comp Primrec.snd
  have hsc : Primrec (fun p : ℕ × ℕ => stageCheck diagS p.1 p.2) := by
    have h1 := Primrec.ite (Primrec.eq.comp hj (Primrec.const 0))
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_add.comp ht (Primrec.const 1)) Primrec.snd)
        (Primrec.const true) hdiag)
      (Primrec.const false)
    exact h1.of_eq fun ⟨m, r⟩ => by
      unfold stageCheck
      by_cases h : (Nat.unpair (Nat.unpair m).2).2 = 0 <;> simp [h]
  exact (Primrec.ite (Primrec.eq.comp hsc (Primrec.const true))
    (Primrec.const 1) (Primrec.const 0)).of_eq fun ⟨m, r⟩ => by
      unfold stageCheckNat
      cases stageCheck diagS m r <;> rfl

theorem primrec_stageCheckVec : Primrec stageCheckVec := by
  unfold stageCheckVec
  exact primrec_stageCheckNat.comp
    (Primrec.vector_get.comp Primrec.id (Primrec.const 0))
    (Primrec.vector_get.comp Primrec.id (Primrec.const 1))

theorem exists_code_stageCheck :
    ∃ code : Turing.ToPartrec.Code,
      ∀ m r : ℕ, code.eval [m, r] = pure [stageCheckNat m r] := by
  have hpart : Nat.Partrec' (fun v : List.Vector ℕ 2 => (stageCheckVec v : Part ℕ)) :=
    Nat.Partrec'.of_part primrec_stageCheckVec.to_comp.partrec
  rcases Turing.ToPartrec.Code.exists_code hpart with ⟨code, hcode⟩
  refine ⟨code, fun m r => ?_⟩
  let v : List.Vector ℕ 2 := ⟨[m, r], rfl⟩
  have hv := hcode v
  have hval : v.toList = [m, r] := rfl
  have hsc : stageCheckVec v = stageCheckNat m r := rfl
  change code.eval v.toList = pure <$> (stageCheckVec v : Part ℕ) at hv
  rw [hval, hsc] at hv
  simpa using hv

theorem trPosNum_cast_bit (b : Bool) (m : ℕ) (hm : m ≠ 0) :
    Turing.PartrecToTM2.trNat (Nat.bit b m) =
      (if b then Turing.PartrecToTM2.Γ'.bit1 else Turing.PartrecToTM2.Γ'.bit0) ::
        Turing.PartrecToTM2.trNat m := by
  have hpos_inj : ∀ a b : PosNum, (a : ℕ) = (b : ℕ) → a = b := by
    intro a
    induction a with
    | one =>
      intro b h
      cases b with
      | one => rfl
      | bit0 b => simp [PosNum.cast_bit0] at h; omega
      | bit1 b =>
        simp [PosNum.cast_bit1] at h
        have : 0 < (b : ℕ) := PosNum.cast_pos b
        omega
    | bit0 a ih =>
      intro b h
      cases b with
      | one => simp [PosNum.cast_bit0] at h; omega
      | bit0 b =>
        simp [PosNum.cast_bit0] at h
        exact congrArg PosNum.bit0 (ih b (by omega))
      | bit1 b => simp [PosNum.cast_bit0, PosNum.cast_bit1] at h; omega
    | bit1 a ih =>
      intro b h
      cases b with
      | one =>
        simp [PosNum.cast_bit1] at h
        have : 0 < (a : ℕ) := PosNum.cast_pos a
        omega
      | bit0 b => simp [PosNum.cast_bit0, PosNum.cast_bit1] at h; omega
      | bit1 b =>
        simp [PosNum.cast_bit1] at h
        exact congrArg PosNum.bit1 (ih b (by omega))
  have hnum_inj : ∀ a b : Num, (a : ℕ) = (b : ℕ) → a = b := by
    intro a b h
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | pos q =>
        have : 0 < (q : ℕ) := PosNum.cast_pos q
        simp at h; omega
    | pos p =>
      cases b with
      | zero =>
        have : 0 < (p : ℕ) := PosNum.cast_pos p
        simp at h; omega
      | pos q =>
        exact congrArg Num.pos (hpos_inj p q (by simpa using h))
  have hpos_cast : ∀ q : PosNum, ((q : ℕ) : Num) = Num.pos q := by
    intro q
    apply hnum_inj
    simp
  have hpos : ∀ p : PosNum,
      Turing.PartrecToTM2.trNat (Nat.bit b (p : ℕ)) =
        (if b then Turing.PartrecToTM2.Γ'.bit1 else Turing.PartrecToTM2.Γ'.bit0) ::
          Turing.PartrecToTM2.trPosNum p := by
    intro p
    cases b with
    | false =>
      have h1 : (PosNum.bit0 p : ℕ) = Nat.bit false (p : ℕ) := by
        simp [PosNum.cast_bit0]; omega
      have hcast : ((Nat.bit false (p : ℕ) : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
        rw [← h1]; exact hpos_cast (PosNum.bit0 p)
      simp only [Turing.PartrecToTM2.trNat, hcast, Turing.PartrecToTM2.trNum,
        Turing.PartrecToTM2.trPosNum, Bool.false_eq_true, ↓reduceIte]
    | true =>
      have h1 : (PosNum.bit1 p : ℕ) = Nat.bit true (p : ℕ) := by
        simp [PosNum.cast_bit1]; omega
      have hcast : ((Nat.bit true (p : ℕ) : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
        rw [← h1]; exact hpos_cast (PosNum.bit1 p)
      simp only [Turing.PartrecToTM2.trNat, hcast, Turing.PartrecToTM2.trNum,
        Turing.PartrecToTM2.trPosNum, ↓reduceIte]
  cases hnum : (m : Num) with
  | zero =>
    have : m = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hnum
      simpa using this
    exact absurd this hm
  | pos p =>
    have hmp : m = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) hnum
      simpa using this
    rw [hmp]
    simpa [Turing.PartrecToTM2.trNat, ← hmp, hnum, Turing.PartrecToTM2.trNum] using hpos p

theorem trNat_eq_bits (n : ℕ) :
    Turing.PartrecToTM2.trNat n =
      (Nat.bits n).map (fun b => if b then Turing.PartrecToTM2.Γ'.bit1 else Turing.PartrecToTM2.Γ'.bit0) := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b m ih =>
    by_cases hm : m = 0
    · subst hm
      cases b <;> rfl
    · rw [trPosNum_cast_bit b m hm, Nat.bits_append_bit _ _ (fun h => absurd h hm),
        List.map_cons, ih]

theorem trList_pair (m r : ℕ) :
    Turing.PartrecToTM2.trList [m, r] =
      Turing.PartrecToTM2.trNat m ++
        Turing.PartrecToTM2.Γ'.cons ::
          (Turing.PartrecToTM2.trNat r ++ [Turing.PartrecToTM2.Γ'.cons]) := by
  simp [Turing.PartrecToTM2.trList]

theorem trList_zero :
    Turing.PartrecToTM2.trList [0] = [Turing.PartrecToTM2.Γ'.cons] := by
  simp [Turing.PartrecToTM2.trList, Turing.PartrecToTM2.trNat, Turing.PartrecToTM2.trNum]

theorem trList_one :
    Turing.PartrecToTM2.trList [1] =
      [Turing.PartrecToTM2.Γ'.bit1, Turing.PartrecToTM2.Γ'.cons] := by
  simp [Turing.PartrecToTM2.trList, Turing.PartrecToTM2.trNat, Turing.PartrecToTM2.trNum,
    Turing.PartrecToTM2.trPosNum]

/-! #### Restricting `PartrecToTM2.tr` to its finite support `codeSupp code .halt` -/

section FinPartrec

open Turing.PartrecToTM2

instance : Fintype K' :=
  Fintype.ofList [.main, .rev, .aux, .stack] (fun x => by cases x <;> simp)

def restrictStmt {S : Finset Λ'} :
    (q : TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')) →
    TM2.SupportsStmt S q →
    TM2.Stmt (fun _ : K' => Γ') {l : Λ' // l ∈ S} (Option Γ')
  | .push k f q, h => .push k f (restrictStmt q h)
  | .peek k f q, h => .peek k f (restrictStmt q h)
  | .pop k f q, h => .pop k f (restrictStmt q h)
  | .load f q, h => .load f (restrictStmt q h)
  | .branch p q₁ q₂, h => .branch p (restrictStmt q₁ h.1) (restrictStmt q₂ h.2)
  | .goto f, h => .goto (fun v => ⟨f v, h v⟩)
  | .halt, _ => .halt

theorem stepAux_restrictStmt {S : Finset Λ'} (q : TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ'))
    (hq : TM2.SupportsStmt S q) :
    ∀ (v : Option Γ') (stk : K' → List Γ'),
      let d := TM2.stepAux (restrictStmt q hq) v stk
      (⟨d.l.map Subtype.val, d.var, d.stk⟩ : Cfg') = TM2.stepAux q v stk := by
  induction q with
  | push k f q ih => intro v stk; exact ih hq v _
  | peek k f q ih => intro v stk; exact ih hq _ stk
  | pop k f q ih => intro v stk; exact ih hq _ _
  | load f q ih => intro v stk; exact ih hq _ stk
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v stk
    simp only [restrictStmt, TM2.stepAux]
    cases p v
    · exact ih₂ hq.2 v stk
    · exact ih₁ hq.1 v stk
  | goto f => intro v stk; rfl
  | halt => intro v stk; rfl

def finPartrecTM (code : Turing.ToPartrec.Code) : FinTM2 where
  K := K'
  k₀ := .main
  k₁ := .main
  Γ := fun _ => Γ'
  Λ := {l : Λ' // l ∈ codeSupp code .halt}
  main := ⟨trNormal code .halt, codeSupp_self code .halt (trStmts₁_self _)⟩
  σ := Option Γ'
  initialState := none
  m := fun l => restrictStmt (tr l.1) ((tr_supports code .halt).2 l.1 l.2)

theorem reaches_exists_iter {α : Type} (f : α → Option α) {a b : α}
    (h : StateTransition.Reaches f a b) :
    ∃ n : ℕ, (flip bind f)^[n] (some a) = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', hn]
    exact hstep

theorem finPartrecTM_sim (code : Turing.ToPartrec.Code) :
    ∀ (n : ℕ) (d : (finPartrecTM code).Cfg) (c' : Cfg'),
      (flip bind (TM2.step tr))^[n] (some ⟨d.l.map Subtype.val, d.var, d.stk⟩) = some c' →
      ∃ d' : (finPartrecTM code).Cfg,
        ⟨d'.l.map Subtype.val, d'.var, d'.stk⟩ = c' ∧
        (flip bind (finPartrecTM code).step)^[n] (some d) = some d' := by
  intro n
  induction n with
  | zero =>
    intro d c' h
    cases h
    exact ⟨d, rfl, rfl⟩
  | succ n ih =>
    intro d c' h
    rw [Function.iterate_succ_apply] at h
    rcases d with ⟨l, v, stk⟩
    cases l with
    | none =>
      change (flip bind (TM2.step tr))^[n] none = some c' at h
      have hnone : ∀ m, (flip bind (TM2.step tr))^[m] none = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [hnone] at h; cases h
    | some l =>
      let d1 : (finPartrecTM code).Cfg := TM2.stepAux ((finPartrecTM code).m l) v stk
      have h1 : (⟨d1.l.map Subtype.val, d1.var, d1.stk⟩ : Cfg') = TM2.stepAux (tr l.1) v stk :=
        stepAux_restrictStmt (tr l.1) ((tr_supports code .halt).2 l.1 l.2) v stk
      change (flip bind (TM2.step tr))^[n] (some (TM2.stepAux (tr l.1) v stk)) = some c' at h
      rw [← h1] at h
      rcases ih d1 c' h with ⟨d', hd', hrun⟩
      refine ⟨d', hd', ?_⟩
      rw [Function.iterate_succ_apply]
      exact hrun

theorem finPartrecTM_eval (code : Turing.ToPartrec.Code) (v out : List ℕ)
    (heval : code.eval v = pure out) :
    ∃ T : ℕ, (flip bind (finPartrecTM code).step)^[T]
        (some (initList (finPartrecTM code) (trList v))) =
      some (haltList (finPartrecTM code) (trList out)) := by
  have htr : StateTransition.eval (TM2.step tr) (init code v) = Part.some (halt out) := by
    have h1 := tr_eval code v
    rw [heval] at h1
    simpa using h1
  have hmem : halt out ∈ StateTransition.eval (TM2.step tr) (init code v) := by
    rw [htr]; exact Part.mem_some (halt out)
  have hreach : StateTransition.Reaches (TM2.step tr) (init code v) (halt out) :=
    (StateTransition.mem_eval.1 hmem).1
  rcases reaches_exists_iter (TM2.step tr) hreach with ⟨T, hT⟩
  have hinit_eq : (⟨(initList (finPartrecTM code) (trList v)).l.map Subtype.val,
      (initList (finPartrecTM code) (trList v)).var,
      (initList (finPartrecTM code) (trList v)).stk⟩ : Cfg') = init code v := by
    unfold initList init finPartrecTM
    simp only [Option.map_some]
    congr 1
    funext k
    cases k <;> rfl
  rw [← hinit_eq] at hT
  rcases finPartrecTM_sim code T (initList (finPartrecTM code) (trList v)) (halt out) hT with
    ⟨d', hd', hrun⟩
  have hd'_eq : d' = haltList (finPartrecTM code) (trList out) := by
    rcases d' with ⟨dl, dv, dstk⟩
    unfold halt at hd'
    injection hd' with hl hv hstk
    have hlnone : dl = none := by
      cases dl with
      | none => rfl
      | some _ => cases hl
    subst hlnone; subst hv
    change dstk = K'.elim (trList out) [] [] [] at hstk
    unfold haltList finPartrecTM
    congr 1
    rw [hstk]
    funext k
    cases k <;> rfl
  rw [hd'_eq] at hrun
  exact ⟨T, hrun⟩

end FinPartrec

end ChordalStageDisproof


/-! ### 6. FPT decider `stageTM` for `Stage (B_of diagS)` -/

namespace ChordalStageDisproof

open Turing Finset Classical PEqualNP.CircuitLowerBounds

inductive SLocK : Type
  | inp | out | mbits | mcopy | munary | ncnt | step | rbits | aux
  deriving DecidableEq

def SLocK.all : List SLocK :=
  [.inp, .out, .mbits, .mcopy, .munary, .ncnt, .step, .rbits, .aux]

instance : Fintype SLocK :=
  Fintype.ofList SLocK.all (fun x => by cases x <;> simp [SLocK.all])

inductive SLocΛ : Type
  | readM | revM
  | initTri | triLoop | triSub | triRest | triPush
  | copyM1 | copyM2 | decM | decRest | decPush | addTwo
  | minLoop | incR1 | incR2
  | loadR1 | loadR1b | loadR2 | loadM1 | loadM2
  | subReturn
  | clrInp | clrMbits | clrMcopy | clrMunary | clrNcnt | clrStep | clrRbits | clrAux | emitRes
  deriving DecidableEq

def SLocΛ.all : List SLocΛ :=
  [.readM, .revM,
   .initTri, .triLoop, .triSub, .triRest, .triPush,
   .copyM1, .copyM2, .decM, .decRest, .decPush, .addTwo,
   .minLoop, .incR1, .incR2,
   .loadR1, .loadR1b, .loadR2, .loadM1, .loadM2,
   .subReturn,
   .clrInp, .clrMbits, .clrMcopy, .clrMunary, .clrNcnt, .clrStep, .clrRbits, .clrAux, .emitRes]

instance : Fintype SLocΛ :=
  Fintype.ofList SLocΛ.all (fun x => by cases x <;> simp [SLocΛ.all])

section StageMachine

open Turing.PartrecToTM2

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (code : Turing.ToPartrec.Code)

abbrev SubTM := finPartrecTM code

abbrev StK := SLocK ⊕ K'

@[reducible] def StΓ : StK → Type
  | .inl _ => Bool
  | .inr _ => Γ'

abbrev StΛ := SLocΛ ⊕ (SubTM code).Λ
abbrev Stσ := Option Bool × Bool × Option Γ'

def liftSub : TM2.Stmt (fun _ : K' => Γ') (SubTM code).Λ (Option Γ') →
    TM2.Stmt StΓ (StΛ code) Stσ
  | .push k f q => .push (.inr k) (fun s => f s.2.2) (liftSub q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (liftSub q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (liftSub q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (liftSub q)
  | .branch p q₁ q₂ => .branch (fun s => p s.2.2) (liftSub q₁) (liftSub q₂)
  | .goto f => .goto (fun s => .inr (f s.2.2))
  | .halt => .goto (fun _ => .inl .subReturn)

def stPour (src dst : SLocK) (cur next : SLocΛ) : TM2.Stmt StΓ (StΛ code) Stσ :=
  .pop (.inl src) (fun s o => (o, s.2))
    (.branch (fun s => s.1.isSome)
      (.push (.inl dst) (fun s => s.1.getD false)
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl cur)))
      (.goto fun _ => .inl next))

def stPourCopy (src dst1 dst2 : SLocK) (cur next : SLocΛ) : TM2.Stmt StΓ (StΛ code) Stσ :=
  .pop (.inl src) (fun s o => (o, s.2))
    (.branch (fun s => s.1.isSome)
      (.push (.inl dst1) (fun s => s.1.getD false)
        (.push (.inl dst2) (fun s => s.1.getD false)
          (.load (fun s => (none, s.2)) (.goto fun _ => .inl cur))))
      (.goto fun _ => .inl next))

def stClear (src : SLocK) (cur next : SLocΛ) : TM2.Stmt StΓ (StΛ code) Stσ :=
  .pop (.inl src) (fun s o => (o, s.2))
    (.branch (fun s => s.1.isSome)
      (.load (fun s => (none, s.2)) (.goto fun _ => .inl cur))
      (.goto fun _ => .inl next))

def stIncLoop (src auxStk : SLocK) (cur next : SLocΛ) : TM2.Stmt StΓ (StΛ code) Stσ :=
  .pop (.inl src) (fun s o => (o, s.2))
    (.branch (fun s => s.1.getD false)
      (.push (.inl auxStk) (fun _ => false)
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl cur)))
      (.push (.inl src) (fun _ => true)
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl next))))

def stProgLocal : SLocΛ → TM2.Stmt StΓ (StΛ code) Stσ
  | .readM =>
    .pop (.inl .inp) (fun s o => (o, s.2))
      (.branch (fun s => s.1.getD false)
        (.pop (.inl .inp) (fun s o => (o, s.2))
          (.push (.inl .aux) (fun s => s.1.getD false)
            (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readM))))
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revM)))
  | .revM => stPour code .aux .mbits .revM .initTri
  | .initTri =>
    .push (.inl .step) (fun _ => false) (.goto fun _ => .inl .triLoop)
  | .triLoop =>
    .peek (.inl .inp) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .triSub))
        (.goto fun _ => .inl .copyM1))
  | .triSub =>
    .pop (.inl .step) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (.inl .aux) (fun _ => false)
          (.pop (.inl .inp) (fun s o => (o, s.2))
            (.branch (fun s => s.1.isSome)
              (.load (fun s => (none, s.2)) (.goto fun _ => .inl .triSub))
              (.load (fun s => (none, false, s.2.2)) (.goto fun _ => .inl .clrInp)))))
        (.goto fun _ => .inl .triRest))
  | .triRest => stPour code .aux .step .triRest .triPush
  | .triPush =>
    .push (.inl .step) (fun _ => false)
      (.push (.inl .ncnt) (fun _ => false) (.goto fun _ => .inl .triLoop))
  | .copyM1 => stPour code .mbits .aux .copyM1 .copyM2
  | .copyM2 => stPourCopy code .aux .mbits .mcopy .copyM2 .decM
  | .decM =>
    .pop (.inl .mcopy) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => s.1.getD false)
          (.peek (.inl .mcopy) (fun s o => (o, s.2))
            (.branch (fun s => s.1.isSome)
              (.push (.inl .mcopy) (fun _ => false)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .decRest)))
              (.load (fun s => (none, s.2)) (.goto fun _ => .inl .decRest))))
          (.push (.inl .aux) (fun _ => true)
            (.load (fun s => (none, s.2)) (.goto fun _ => .inl .decM))))
        (.goto fun _ => .inl .addTwo))
  | .decRest => stPour code .aux .mcopy .decRest .decPush
  | .decPush => .push (.inl .munary) (fun _ => false) (.goto fun _ => .inl .decM)
  | .addTwo =>
    .push (.inl .munary) (fun _ => false)
      (.push (.inl .munary) (fun _ => false) (.goto fun _ => .inl .minLoop))
  | .minLoop =>
    .pop (.inl .ncnt) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.pop (.inl .munary) (fun s o => (o, s.2))
          (.branch (fun s => s.1.isSome)
            (.load (fun s => (none, s.2)) (.goto fun _ => .inl .incR1))
            (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadR1))))
        (.goto fun _ => .inl .loadR1))
  | .incR1 => stIncLoop code .rbits .aux .incR1 .incR2
  | .incR2 => stPour code .aux .rbits .incR2 .minLoop
  | .loadR1 =>
    .push (.inr .main) (fun _ => .cons) (.goto fun _ => .inl .loadR1b)
  | .loadR1b => stPour code .rbits .aux .loadR1b .loadR2
  | .loadR2 =>
    .pop (.inl .aux) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (.inr .main) (fun s => if s.1.getD false then .bit1 else .bit0)
          (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadR2)))
        (.push (.inr .main) (fun _ => .cons) (.goto fun _ => .inl .loadM1)))
  | .loadM1 => stPour code .mbits .aux .loadM1 .loadM2
  | .loadM2 =>
    .pop (.inl .aux) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (.inr .main) (fun s => if s.1.getD false then .bit1 else .bit0)
          (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadM2)))
        (.goto fun _ => .inr (SubTM code).main))
  | .subReturn =>
    .pop (.inr .main) (fun _ o => (none, decide (o = some .bit1), none))
      (.branch (fun s => s.2.1)
        (.pop (.inr .main) (fun _ _ => (none, true, none))
          (.goto fun _ => .inl .clrInp))
        (.goto fun _ => .inl .clrInp))
  | .clrInp => stClear code .inp .clrInp .clrMbits
  | .clrMbits => stClear code .mbits .clrMbits .clrMcopy
  | .clrMcopy => stClear code .mcopy .clrMcopy .clrMunary
  | .clrMunary => stClear code .munary .clrMunary .clrNcnt
  | .clrNcnt => stClear code .ncnt .clrNcnt .clrStep
  | .clrStep => stClear code .step .clrStep .clrRbits
  | .clrRbits => stClear code .rbits .clrRbits .clrAux
  | .clrAux => stClear code .aux .clrAux .emitRes
  | .emitRes =>
    .push (.inl .out) (fun s => s.2.1)
      (.load (fun _ => (none, false, none)) .halt)

def stProg : StΛ code → TM2.Stmt StΓ (StΛ code) Stσ
  | .inl l => stProgLocal code l
  | .inr l => liftSub code ((SubTM code).m l)

def stageTM : FinTM2 where
  K := StK
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := StΓ
  Λ := StΛ code
  main := .inl .readM
  σ := Stσ
  initialState := (none, false, none)
  m := stProg code

/-! #### Stack helpers, `StStepsTo`, and phase lemmas for `stageTM` -/

def mkStStk (L : SLocK → List Bool) (R : K' → List Γ') : ∀ k : StK, List (StΓ k)
  | .inl k => L k
  | .inr k => R k

theorem updStLocal (L : SLocK → List Bool) (R : K' → List Γ') (k : SLocK) (v : List Bool) :
    Function.update (mkStStk L R) (.inl k) v = mkStStk (Function.update L k v) R := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [mkStStk]
    · simp [mkStStk, h]
  · simp [mkStStk]

theorem updStSub (L : SLocK → List Bool) (R : K' → List Γ') (k : K') (v : List Γ') :
    Function.update (mkStStk L R) (.inr k) v = mkStStk L (Function.update R k v) := by
  funext j
  rcases j with j | j
  · simp [mkStStk]
  · by_cases h : j = k
    · subst h; simp [mkStStk]
    · simp [mkStStk, h]

def StStepsTo (c₁ c₂ : (stageTM code).Cfg) (B : ℕ) : Prop :=
  ∃ n ≤ B, (flip bind (stageTM code).step)^[n] (some c₁) = some c₂

theorem StStepsTo.refl (cfg : (stageTM code).Cfg) : StStepsTo code cfg cfg 0 :=
  ⟨0, le_refl 0, rfl⟩

theorem StStepsTo.trans {c₁ c₂ c₃ : (stageTM code).Cfg} {B₁ B₂ : ℕ}
    (h₁ : StStepsTo code c₁ c₂ B₁) (h₂ : StStepsTo code c₂ c₃ B₂) :
    StStepsTo code c₁ c₃ (B₁ + B₂) := by
  rcases h₁ with ⟨n₁, hn₁, e₁⟩
  rcases h₂ with ⟨n₂, hn₂, e₂⟩
  exact ⟨n₂ + n₁, by omega, by rw [Function.iterate_add_apply, e₁, e₂]⟩

theorem StStepsTo.weaken {c₁ c₂ : (stageTM code).Cfg} {B₁ B₂ : ℕ}
    (h : StStepsTo code c₁ c₂ B₁) (hle : B₁ ≤ B₂) : StStepsTo code c₁ c₂ B₂ := by
  rcases h with ⟨n, hn, e⟩
  exact ⟨n, le_trans hn hle, e⟩

theorem StStepsTo.one {c₁ c₂ : (stageTM code).Cfg} (h : (stageTM code).step c₁ = some c₂) :
    StStepsTo code c₁ c₂ 1 :=
  ⟨1, le_refl 1, by rw [Function.iterate_one]; exact h⟩

def liftStCfg (res : Bool) (L : SLocK → List Bool) (d : (SubTM code).Cfg) : (stageTM code).Cfg :=
  ⟨some ((d.l.map Sum.inr).getD (.inl .subReturn)), (none, res, d.var), mkStStk L d.stk⟩

theorem stepAux_liftSub (res : Bool) (L : SLocK → List Bool)
    (q : TM2.Stmt (fun _ : K' => Γ') (SubTM code).Λ (Option Γ')) :
    ∀ (v : Option Γ') (S : K' → List Γ'),
      TM2.stepAux (liftSub code q) (none, res, v) (mkStStk L S) =
        liftStCfg code res L (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih =>
    intro v S
    simp only [liftSub, TM2.stepAux, updStSub]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    intro v S
    simp only [liftSub, TM2.stepAux, mkStStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    intro v S
    simp only [liftSub, TM2.stepAux, mkStStk, updStSub]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    intro v S
    simp only [liftSub, TM2.stepAux]
    exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [liftSub, TM2.stepAux]
    cases p v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

theorem simStSub (res : Bool) (L : SLocK → List Bool) (d d' : (SubTM code).Cfg)
    (h : (SubTM code).step d = some d') :
    (stageTM code).step (liftStCfg code res L d) = some (liftStCfg code res L d') := by
  rcases d with ⟨l, v, S⟩
  cases l with
  | none => cases h
  | some l =>
    cases h
    change some (TM2.stepAux (liftSub code ((SubTM code).m l)) (none, res, v) (mkStStk L S)) = _
    exact congrArg some (stepAux_liftSub code res L ((SubTM code).m l) v S)

theorem iter_sim {σ τ : Type} (f : σ → Option σ) (F : τ → Option τ) (φ : σ → τ)
    (hs : ∀ x y, f x = some y → F (φ x) = some (φ y)) :
    ∀ (n : ℕ) (x y : σ), (flip bind f)^[n] (some x) = some y →
      (flip bind F)^[n] (some (φ x)) = some (φ y) := by
  intro n
  induction n with
  | zero => intro x y h; cases h; rfl
  | succ n ih =>
    intro x y h
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hx : (flip bind f)^[n] (some x) with
    | none => rw [hx] at h; cases h
    | some z =>
      rw [hx] at h
      rw [ih x z hx]
      exact hs z y h

theorem runStSub (res : Bool) (L : SLocK → List Bool) (inp out : List Γ') (T : ℕ)
    (h : (flip bind (SubTM code).step)^[T] (some (initList (SubTM code) inp)) =
      some (haltList (SubTM code) out)) :
    StStepsTo code
      ⟨some (.inr (SubTM code).main), (none, res, none),
        mkStStk L (Function.update (fun _ => []) .main inp)⟩
      ⟨some (.inl .subReturn), (none, res, none),
        mkStStk L (Function.update (fun _ => []) .main out)⟩
      T := by
  refine ⟨T, le_refl T, ?_⟩
  have h1 := iter_sim _ _ _ (simStSub code res L) T _ _ h
  have hI : liftStCfg code res L (initList (SubTM code) inp) =
      ⟨some (.inr (SubTM code).main), (none, res, none),
        mkStStk L (Function.update (fun _ => []) .main inp)⟩ := by
    unfold liftStCfg
    congr 1
    funext k
    rcases k with k | k
    · rfl
    · cases k <;> rfl
  have hH : liftStCfg code res L (haltList (SubTM code) out) =
      ⟨some (.inl .subReturn), (none, res, none),
        mkStStk L (Function.update (fun _ => []) .main out)⟩ := by
    unfold liftStCfg
    congr 1
    funext k
    rcases k with k | k
    · rfl
    · cases k <;> rfl
  rwa [hI, hH] at h1

/-! #### Generic local loop lemmas for `stageTM` -/

theorem st_phase_pour (src dst : SLocK) (hnd : src ≠ dst) (cur next : SLocΛ)
    (hprog : stProgLocal code cur = stPour code src dst cur next)
    (res : Bool) (L : SLocK → List Bool) (R : K' → List Γ') :
    StStepsTo code
      ⟨some (.inl cur), (none, res, none), mkStStk L R⟩
      ⟨some (.inl next), (none, res, none),
        mkStStk (Function.update (Function.update L src []) dst ((L src).reverse ++ L dst)) R⟩
      ((L src).length + 1) := by
  generalize hs : L src = xs
  induction xs generalizing L with
  | nil =>
    have hstep : (stageTM code).step ⟨some (.inl cur), (none, res, none), mkStStk L R⟩ =
        some ⟨some (.inl next), (none, res, none),
          mkStStk (Function.update (Function.update L src []) dst ((L src).reverse ++ L dst)) R⟩ := by
      change some (TM2.stepAux (stProgLocal code cur) _ _) = _
      rw [hprog]
      simp only [stPour, TM2.stepAux, mkStStk, hs, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, updStLocal]
      congr 3
      funext k
      by_cases h1 : k = dst
      · subst h1; simp [hnd.symm]
      · by_cases h2 : k = src
        · subst h2; simp [h1, hs]
        · simp [h1, h2]
    simpa [hs] using StStepsTo.one code hstep
  | cons b bs ih =>
    let L1 := Function.update (Function.update L src bs) dst (b :: L dst)
    have hstep : (stageTM code).step ⟨some (.inl cur), (none, res, none), mkStStk L R⟩ =
        some ⟨some (.inl cur), (none, res, none), mkStStk L1 R⟩ := by
      change some (TM2.stepAux (stProgLocal code cur) _ _) = _
      rw [hprog]
      simp only [stPour, TM2.stepAux, mkStStk, hs, List.head?_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, List.tail_cons, updStLocal]
      congr 3
      simp only [L1, Function.update_apply, hnd.symm, ite_false]
    have hrest := ih L1 (by simp [L1, hnd])
    have heq : Function.update (Function.update L1 src []) dst (bs.reverse ++ L1 dst) =
        Function.update (Function.update L src []) dst ((b :: bs).reverse ++ L dst) := by
      funext k
      by_cases h1 : k = dst
      · subst h1; simp [L1, hnd.symm]
      · by_cases h2 : k = src
        · subst h2; simp [L1, h1]
        · simp [L1, h1, h2]
    rw [heq] at hrest
    simpa [hs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (StStepsTo.one code hstep).trans code hrest

theorem st_phase_pourCopy (src dst1 dst2 : SLocK)
    (h12 : src ≠ dst1) (h13 : src ≠ dst2) (h23 : dst1 ≠ dst2)
    (cur next : SLocΛ) (hprog : stProgLocal code cur = stPourCopy code src dst1 dst2 cur next)
    (res : Bool) (L : SLocK → List Bool) :
    StStepsTo code
      ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩
      ⟨some (.inl next), (none, res, none),
        mkStStk (Function.update (Function.update (Function.update L src [])
          dst1 ((L src).reverse ++ L dst1)) dst2 ((L src).reverse ++ L dst2)) (fun _ => [])⟩
      ((L src).length + 1) := by
  generalize hs : L src = xs
  induction xs generalizing L with
  | nil =>
    have hstep : (stageTM code).step ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl next), (none, res, none),
          mkStStk (Function.update (Function.update (Function.update L src [])
            dst1 ((L src).reverse ++ L dst1)) dst2 ((L src).reverse ++ L dst2)) (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code cur) _ _) = _
      rw [hprog]
      simp only [stPourCopy, TM2.stepAux, mkStStk, hs, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, updStLocal]
      congr 3
      funext k
      by_cases ha : k = dst2
      · subst ha; simp [h13.symm, h23.symm]
      · by_cases hb : k = dst1
        · subst hb; simp [ha, h12.symm]
        · by_cases hc : k = src
          · subst hc; simp [ha, hb, hs]
          · simp [ha, hb, hc]
    simpa [hs] using StStepsTo.one code hstep
  | cons b bs ih =>
    let L1 := Function.update (Function.update (Function.update L src bs) dst1 (b :: L dst1))
      dst2 (b :: L dst2)
    have hstep : (stageTM code).step ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl cur), (none, res, none), mkStStk L1 (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code cur) _ _) = _
      rw [hprog]
      simp only [stPourCopy, TM2.stepAux, mkStStk, hs, List.head?_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, List.tail_cons, updStLocal]
      congr 3
      simp only [L1, Function.update_apply, h12.symm, h13.symm, h23.symm, ite_false]
    have hrest := ih L1 (by simp [L1, h12, h13])
    have heq : Function.update (Function.update (Function.update L1 src [])
        dst1 (bs.reverse ++ L1 dst1)) dst2 (bs.reverse ++ L1 dst2) =
        Function.update (Function.update (Function.update L src [])
          dst1 ((b :: bs).reverse ++ L dst1)) dst2 ((b :: bs).reverse ++ L dst2) := by
      funext k
      by_cases ha : k = dst2
      · subst ha; simp [L1, h13.symm, h23.symm]
      · by_cases hb : k = dst1
        · subst hb; simp [L1, ha, h12.symm]
        · by_cases hc : k = src
          · subst hc; simp [L1, ha, hb]
          · simp [L1, ha, hb, hc]
    rw [heq] at hrest
    simpa [hs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (StStepsTo.one code hstep).trans code hrest

theorem st_phase_clear (src : SLocK) (cur next : SLocΛ)
    (hprog : stProgLocal code cur = stClear code src cur next)
    (res : Bool) (L : SLocK → List Bool) :
    StStepsTo code
      ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩
      ⟨some (.inl next), (none, res, none), mkStStk (Function.update L src []) (fun _ => [])⟩
      ((L src).length + 1) := by
  generalize hs : L src = xs
  induction xs generalizing L with
  | nil =>
    have hstep : (stageTM code).step ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl next), (none, res, none), mkStStk (Function.update L src []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code cur) _ _) = _
      rw [hprog]
      simp only [stClear, TM2.stepAux, mkStStk, hs, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, updStLocal]
      rfl
    simpa [hs] using StStepsTo.one code hstep
  | cons b bs ih =>
    let L1 := Function.update L src bs
    have hstep : (stageTM code).step ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl cur), (none, res, none), mkStStk L1 (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code cur) _ _) = _
      rw [hprog]
      simp only [stClear, TM2.stepAux, mkStStk, hs, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, updStLocal]
      rfl
    have hrest := ih L1 (by simp [L1])
    have heq : Function.update L1 src [] = Function.update L src [] := by
      funext k; by_cases h : k = src <;> simp [L1, h]
    rw [heq] at hrest
    simpa [hs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (StStepsTo.one code hstep).trans code hrest

theorem st_phase_incLoop (src auxStk : SLocK) (hnd : src ≠ auxStk) (cur next : SLocΛ)
    (hprog : stProgLocal code cur = stIncLoop code src auxStk cur next)
    (res : Bool) (L : SLocK → List Bool) :
    ∃ k ≤ (L src).length, ∃ s', List.replicate k false ++ s' = binInc (L src) ∧
      StStepsTo code
        ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩
        ⟨some (.inl next), (none, res, none),
          mkStStk (Function.update (Function.update L src s') auxStk
            (List.replicate k false ++ L auxStk)) (fun _ => [])⟩
        ((L src).length + 1) := by
  generalize hs : L src = xs
  induction xs generalizing L with
  | nil =>
    refine ⟨0, le_refl 0, [true], rfl, ?_⟩
    have hstep : (stageTM code).step ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl next), (none, res, none),
          mkStStk (Function.update (Function.update L src [true]) auxStk (L auxStk)) (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code cur) _ _) = _
      rw [hprog]
      simp only [stIncLoop, TM2.stepAux, mkStStk, hs, List.head?_nil, Option.getD_none,
        Bool.cond_false, List.tail_nil, updStLocal]
      congr 3
      funext k
      by_cases h1 : k = auxStk
      · subst h1; simp [hnd.symm]
      · by_cases h2 : k = src
        · subst h2; simp [h1]
        · simp [h1, h2]
    simpa [hs] using StStepsTo.one code hstep
  | cons b bs ih =>
    cases b with
    | false =>
      refine ⟨0, Nat.zero_le _, true :: bs, rfl, ?_⟩
      have hstep : (stageTM code).step ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩ =
          some ⟨some (.inl next), (none, res, none),
            mkStStk (Function.update (Function.update L src (true :: bs)) auxStk (L auxStk)) (fun _ => [])⟩ := by
        change some (TM2.stepAux (stProgLocal code cur) _ _) = _
        rw [hprog]
        simp only [stIncLoop, TM2.stepAux, mkStStk, hs, List.head?_cons, Option.getD_some,
          Bool.cond_false, List.tail_cons, updStLocal]
        congr 3
        funext k
        by_cases h1 : k = auxStk
        · subst h1; simp [hnd.symm]
        · by_cases h2 : k = src
          · subst h2; simp [h1]
          · simp [h1, h2]
      exact (StStepsTo.one code hstep).weaken code (by simp [hs])
    | true =>
      let L1 := Function.update (Function.update L src bs) auxStk (false :: L auxStk)
      have hstep : (stageTM code).step ⟨some (.inl cur), (none, res, none), mkStStk L (fun _ => [])⟩ =
          some ⟨some (.inl cur), (none, res, none), mkStStk L1 (fun _ => [])⟩ := by
        change some (TM2.stepAux (stProgLocal code cur) _ _) = _
        rw [hprog]
        simp only [stIncLoop, TM2.stepAux, mkStStk, hs, List.head?_cons, Option.getD_some,
          Bool.cond_true, List.tail_cons, updStLocal]
        congr 3
        simp only [L1, Function.update_apply, hnd.symm, ite_false]
      rcases ih L1 (by simp [L1, hnd]) with ⟨k, hk, s', hs', hrest⟩
      refine ⟨k + 1, by simp [hs]; omega, s', by simp [binInc, List.replicate_succ, hs'], ?_⟩
      have heq : Function.update (Function.update L1 src s') auxStk
          (List.replicate k false ++ L1 auxStk) =
          Function.update (Function.update L src s') auxStk
            (List.replicate (k + 1) false ++ L auxStk) := by
        funext j
        by_cases h1 : j = auxStk
        · subst h1; simp [L1, hnd.symm, List.replicate_succ']
        · by_cases h2 : j = src
          · subst h2; simp [L1, h1]
          · simp [L1, h1, h2]
      rw [heq] at hrest
      simpa [hs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (StStepsTo.one code hstep).trans code hrest

theorem st_phase_binInc (src : SLocK) (hnd : src ≠ .aux) (cur1 cur2 next : SLocΛ)
    (hprog1 : stProgLocal code cur1 = stIncLoop code src .aux cur1 cur2)
    (hprog2 : stProgLocal code cur2 = stPour code .aux src cur2 next)
    (res : Bool) (L : SLocK → List Bool) (haux : L .aux = []) :
    StStepsTo code
      ⟨some (.inl cur1), (none, res, none), mkStStk L (fun _ => [])⟩
      ⟨some (.inl next), (none, res, none),
        mkStStk (Function.update L src (binInc (L src))) (fun _ => [])⟩
      (2 * (L src).length + 2) := by
  rcases st_phase_incLoop code src .aux hnd cur1 cur2 hprog1 res L with ⟨k, hk, s', hs', h1⟩
  have h2 := st_phase_pour code .aux src hnd.symm cur2 next hprog2 res
    (Function.update (Function.update L src s') .aux (List.replicate k false ++ L .aux)) (fun _ => [])
  have hlen : (Function.update (Function.update L src s') .aux
      (List.replicate k false ++ L .aux) .aux).length = k := by
    simp [haux]
  have heq : Function.update (Function.update
      (Function.update (Function.update L src s') .aux (List.replicate k false ++ L .aux))
      .aux []) src ((Function.update (Function.update L src s') .aux
        (List.replicate k false ++ L .aux) .aux).reverse ++
        Function.update (Function.update L src s') .aux (List.replicate k false ++ L .aux) src) =
      Function.update L src (binInc (L src)) := by
    funext j
    by_cases h1 : j = src
    · subst h1; simp [hnd, haux, hs']
    · by_cases h2 : j = .aux
      · subst h2; simp [h1, haux]
      · simp [h1, h2]
  rw [hlen, heq] at h2
  exact (h1.trans code h2).weaken code (by omega)

def stLocalLen (L : SLocK → List Bool) : ℕ :=
  (L .inp).length + (L .mbits).length + (L .mcopy).length + (L .munary).length +
  (L .ncnt).length + (L .step).length + (L .rbits).length + (L .aux).length

theorem st_phase_clearAll (res : Bool) (L : SLocK → List Bool) (hout : L .out = []) :
    StStepsTo code
      ⟨some (.inl .clrInp), (none, res, none), mkStStk L (fun _ => [])⟩
      (haltList (stageTM code) [res])
      (stLocalLen L + 9) := by
  have h1 := st_phase_clear code .inp .clrInp .clrMbits rfl res L
  set L1 := Function.update L .inp []
  have h2 := st_phase_clear code .mbits .clrMbits .clrMcopy rfl res L1
  set L2 := Function.update L1 .mbits []
  have h3 := st_phase_clear code .mcopy .clrMcopy .clrMunary rfl res L2
  set L3 := Function.update L2 .mcopy []
  have h4 := st_phase_clear code .munary .clrMunary .clrNcnt rfl res L3
  set L4 := Function.update L3 .munary []
  have h5 := st_phase_clear code .ncnt .clrNcnt .clrStep rfl res L4
  set L5 := Function.update L4 .ncnt []
  have h6 := st_phase_clear code .step .clrStep .clrRbits rfl res L5
  set L6 := Function.update L5 .step []
  have h7 := st_phase_clear code .rbits .clrRbits .clrAux rfl res L6
  set L7 := Function.update L6 .rbits []
  have h8 := st_phase_clear code .aux .clrAux .emitRes rfl res L7
  set L8 := Function.update L7 .aux []
  have h9 : StStepsTo code
      ⟨some (.inl .emitRes), (none, res, none), mkStStk L8 (fun _ => [])⟩
      (haltList (stageTM code) [res]) 1 := by
    apply StStepsTo.one
    change some (TM2.stepAux (stProgLocal code .emitRes) _ _) = _
    simp only [stProgLocal, TM2.stepAux, mkStStk, updStLocal]
    refine congrArg some ?_
    have hH : haltList (stageTM code) [res] =
        ⟨none, (none, false, none),
          mkStStk (Function.update (fun _ => []) .out [res]) (fun _ => [])⟩ := by
      show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
      congr 1
      funext j
      rcases j with k | k
      · cases k <;> rfl
      · rfl
    rw [hH]
    congr 2
    funext k
    cases k <;> simp [L8, L7, L6, L5, L4, L3, L2, L1, hout]
  have hall := (((((((h1.trans code h2).trans code h3).trans code h4).trans code h5).trans code h6).trans code h7).trans code h8).trans code h9
  refine hall.weaken code ?_
  simp only [stLocalLen, L1, L2, L3, L4, L5, L6, L7,
    Function.update_apply, reduceCtorEq, ↓reduceIte]
  omega

/-! #### Specific phase lemmas for `stageTM` -/

theorem st_phase_readM (bs rest acc : List Bool) (L : SLocK → List Bool)
    (hinp : L .inp = bs.flatMap (fun b => [true, b]) ++ false :: rest) (haux : L .aux = acc) :
    StStepsTo code
      ⟨some (.inl .readM), (none, false, none), mkStStk L (fun _ => [])⟩
      ⟨some (.inl .revM), (none, false, none),
        mkStStk (Function.update (Function.update L .inp rest) .aux (bs.reverse ++ acc)) (fun _ => [])⟩
      (bs.length + 1) := by
  induction bs generalizing acc L with
  | nil =>
    have hstep : (stageTM code).step
        ⟨some (.inl .readM), (none, false, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl .revM), (none, false, none),
          mkStStk (Function.update (Function.update L .inp rest) .aux acc) (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code .readM) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, hinp, haux, List.flatMap_nil, List.nil_append,
        List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, updStLocal]
      congr 3
      funext k; cases k <;> simp [haux]
    simpa using StStepsTo.one code hstep
  | cons b bs ih =>
    let L1 := Function.update (Function.update L .inp (bs.flatMap (fun b => [true, b]) ++ false :: rest))
      .aux (b :: acc)
    have hstep : (stageTM code).step
        ⟨some (.inl .readM), (none, false, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl .readM), (none, false, none), mkStStk L1 (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code .readM) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, hinp, haux, List.flatMap_cons, List.cons_append,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, updStLocal,
        Function.update_apply, reduceCtorEq, ↓reduceIte]
      congr 3
      funext k; cases k <;> simp [L1, haux]
    have hrest := ih (b :: acc) L1 (by simp [L1]) (by simp [L1])
    have heq : Function.update (Function.update L1 .inp rest) .aux (bs.reverse ++ b :: acc) =
        Function.update (Function.update L .inp rest) .aux ((b :: bs).reverse ++ acc) := by
      funext k; cases k <;> simp [L1]
    rw [heq] at hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (StStepsTo.one code hstep).trans code hrest

theorem st_phase_parseM (y : List Bool) (m : ℕ) :
    StStepsTo code
      (initList (stageTM code) (encodeNat m ++ y))
      ⟨some (.inl .initTri), (none, false, none),
        mkStStk (Function.update (Function.update (fun _ => []) .inp y) .mbits (Nat.bits m)) (fun _ => [])⟩
      (2 * (Nat.bits m).length + 2) := by
  let L0 : SLocK → List Bool := Function.update (fun _ => []) .inp (encodeNat m ++ y)
  have hI : initList (stageTM code) (encodeNat m ++ y) =
      ⟨some (.inl .readM), (none, false, none), mkStStk L0 (fun _ => [])⟩ := by
    show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext j
    rcases j with k | k
    · cases k <;> rfl
    · rfl
  rw [hI]
  have h1 := st_phase_readM code (Nat.bits m) y [] L0
    (by simp [L0, encodeNat, List.append_assoc]) (by simp [L0])
  let L1 := Function.update (Function.update L0 .inp y) .aux ((Nat.bits m).reverse ++ [])
  have h2 := st_phase_pour code .aux .mbits (by decide) .revM .initTri rfl false L1 (fun _ => [])
  have hlen : (L1 .aux).length = (Nat.bits m).length := by simp [L1]
  have heq : Function.update (Function.update L1 .aux []) .mbits ((L1 .aux).reverse ++ L1 .mbits) =
      Function.update (Function.update (fun _ => []) .inp y) .mbits (Nat.bits m) := by
    funext s; cases s <;> simp [L1, L0]
  rw [hlen, heq] at h2
  exact (h1.trans code h2).weaken code (by omega)

theorem st_phase_triSub_ok :
    ∀ (s a : ℕ) (ys : List Bool), s ≤ ys.length → ∀ (L : SLocK → List Bool),
      L .step = List.replicate s false →
      L .inp = ys →
      L .aux = List.replicate a false →
      StStepsTo code
        ⟨some (.inl .triSub), (none, false, none), mkStStk L (fun _ => [])⟩
        ⟨some (.inl .triRest), (none, false, none),
          mkStStk (Function.update (Function.update (Function.update L .step [])
            .inp (ys.drop s)) .aux (List.replicate (s + a) false)) (fun _ => [])⟩
        (s + 1) := by
  intro s
  induction s with
  | zero =>
    intro a ys _ L hst hinp haux
    have hstep : (stageTM code).step
        ⟨some (.inl .triSub), (none, false, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl .triRest), (none, false, none),
          mkStStk (Function.update (Function.update (Function.update L .step [])
            .inp ys) .aux (List.replicate a false)) (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code .triSub) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, hst, List.replicate_zero, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, updStLocal]
      congr 3
      funext k; cases k <;> simp [hst, hinp, haux]
    simpa using StStepsTo.one code hstep
  | succ s ih =>
    intro a ys hle L hst hinp haux
    cases ys with
    | nil => simp at hle
    | cons b ys' =>
      let L1 := Function.update (Function.update (Function.update L .step (List.replicate s false))
        .inp ys') .aux (List.replicate (a + 1) false)
      have hstep : (stageTM code).step
          ⟨some (.inl .triSub), (none, false, none), mkStStk L (fun _ => [])⟩ =
          some ⟨some (.inl .triSub), (none, false, none), mkStStk L1 (fun _ => [])⟩ := by
        change some (TM2.stepAux (stProgLocal code .triSub) _ _) = _
        simp only [stProgLocal, TM2.stepAux, mkStStk, hst, hinp, haux, List.replicate_succ,
          List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, updStLocal,
          Function.update_apply, reduceCtorEq, ↓reduceIte]
        congr 3
        funext k; cases k <;> simp [L1, haux, List.replicate_succ]
      have hrest := ih (a + 1) ys' (by simp at hle; omega) L1 (by simp [L1]) (by simp [L1]) (by simp [L1])
      have heq : Function.update (Function.update (Function.update L1 .step [])
          .inp (ys'.drop s)) .aux (List.replicate (s + (a + 1)) false) =
          Function.update (Function.update (Function.update L .step [])
            .inp ((b :: ys').drop (s + 1))) .aux (List.replicate (s + 1 + a) false) := by
        funext k; cases k <;> simp [L1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [heq] at hrest
      exact ((StStepsTo.one code hstep).trans code hrest).weaken code (by omega)

theorem st_phase_triSub_fail :
    ∀ (ys : List Bool) (s a : ℕ), ys.length < s → ∀ (L : SLocK → List Bool),
      L .step = List.replicate s false →
      L .inp = ys →
      L .aux = List.replicate a false →
      ∃ L', L' .out = L .out ∧ stLocalLen L' ≤ stLocalLen L + 1 ∧
        StStepsTo code
          ⟨some (.inl .triSub), (none, false, none), mkStStk L (fun _ => [])⟩
          ⟨some (.inl .clrInp), (none, false, none), mkStStk L' (fun _ => [])⟩
          (ys.length + 1) := by
  intro ys
  induction ys with
  | nil =>
    intro s a hlt L hst hinp haux
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', rfl⟩
    let L1 := Function.update (Function.update (Function.update L .step (List.replicate s' false))
      .aux (List.replicate (a + 1) false)) .inp []
    refine ⟨L1, by simp [L1], ?_, ?_⟩
    · simp only [stLocalLen, L1, Function.update_apply, reduceCtorEq, ↓reduceIte,
        hst, hinp, haux, List.length_replicate, List.length_nil]
      omega
    · apply StStepsTo.one
      change some (TM2.stepAux (stProgLocal code .triSub) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, hst, hinp, haux, List.replicate_succ,
        List.head?_cons, List.head?_nil, Option.isSome_some, Option.isSome_none,
        Bool.cond_true, Bool.cond_false, List.tail_cons, List.tail_nil, updStLocal,
        Function.update_apply, reduceCtorEq, ↓reduceIte]
      congr 3
  | cons b ys' ih =>
    intro s a hlt L hst hinp haux
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hlt; omega : s ≠ 0) with ⟨s', rfl⟩
    let L1 := Function.update (Function.update (Function.update L .step (List.replicate s' false))
      .inp ys') .aux (List.replicate (a + 1) false)
    have hstep : (stageTM code).step
        ⟨some (.inl .triSub), (none, false, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl .triSub), (none, false, none), mkStStk L1 (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code .triSub) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, hst, hinp, haux, List.replicate_succ,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, updStLocal,
        Function.update_apply, reduceCtorEq, ↓reduceIte]
      congr 3
      funext k; cases k <;> simp [L1, haux, List.replicate_succ]
    rcases ih s' (a + 1) (by simp at hlt; omega) L1 (by simp [L1]) (by simp [L1]) (by simp [L1]) with
      ⟨L', hout', hlen', hrest⟩
    have hLL1 : stLocalLen L1 ≤ stLocalLen L := by
      simp only [stLocalLen, L1, Function.update_apply, reduceCtorEq, ↓reduceIte,
        hst, hinp, haux, List.length_replicate, List.length_cons]
      omega
    exact ⟨L', by simpa [L1] using hout', by omega,
      ((StStepsTo.one code hstep).trans code hrest).weaken code (by simp; omega)⟩

theorem st_phase_triLoop (len : ℕ) :
    ∀ (r : ℕ) (ys : List Bool) (k : ℕ), ys.length = r → r + tri1 k = len →
      ∀ (L : SLocK → List Bool),
        L .step = List.replicate (k + 1) false →
        L .inp = ys →
        L .ncnt = List.replicate k false →
        L .aux = [] →
        (∀ n, tri1 n = len →
          StStepsTo code
            ⟨some (.inl .triLoop), (none, false, none), mkStStk L (fun _ => [])⟩
            ⟨some (.inl .copyM1), (none, false, none),
              mkStStk (Function.update (Function.update (Function.update L .step (List.replicate (n + 1) false))
                .inp []) .ncnt (List.replicate n false)) (fun _ => [])⟩
            ((n - k) * (2 * n + 6) + 1)) ∧
        ((∀ n, tri1 n ≠ len) →
          ∃ L', L' .out = L .out ∧ stLocalLen L' ≤ stLocalLen L + 2 * (len + 1 - k) + 1 ∧
            StStepsTo code
              ⟨some (.inl .triLoop), (none, false, none), mkStStk L (fun _ => [])⟩
              ⟨some (.inl .clrInp), (none, false, none), mkStStk L' (fun _ => [])⟩
              ((len + 1 - k) * (2 * len + 8) + 1)) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro ys k hylen hsum L hst hinp hnc haux
    have hk_le : k ≤ len := by have := tri1_ge k; omega
    cases ys with
    | nil =>
      have hr0 : r = 0 := by simpa using hylen.symm
      constructor
      · intro n hn
        have hnk : n = k := tri1_inj (by omega)
        subst hnk
        have hstep : (stageTM code).step
            ⟨some (.inl .triLoop), (none, false, none), mkStStk L (fun _ => [])⟩ =
            some ⟨some (.inl .copyM1), (none, false, none),
              mkStStk (Function.update (Function.update (Function.update L .step (List.replicate (n + 1) false))
                .inp []) .ncnt (List.replicate n false)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (stProgLocal code .triLoop) _ _) = _
          simp only [stProgLocal, TM2.stepAux, mkStStk, hinp, List.head?_nil,
            Option.isSome_none, Bool.cond_false]
          congr 3
          funext s; cases s <;> simp [hst, hinp, hnc]
        exact (StStepsTo.one code hstep).weaken code (by omega)
      · intro hno
        exact absurd (by omega : tri1 k = len) (hno k)
    | cons b ys' =>
      have hpeek : (stageTM code).step
          ⟨some (.inl .triLoop), (none, false, none), mkStStk L (fun _ => [])⟩ =
          some ⟨some (.inl .triSub), (none, false, none), mkStStk L (fun _ => [])⟩ := by
        change some (TM2.stepAux (stProgLocal code .triLoop) _ _) = _
        simp only [stProgLocal, TM2.stepAux, mkStStk, hinp, List.head?_cons,
          Option.isSome_some, Bool.cond_true]
        rfl
      by_cases hkr : k + 1 ≤ r
      · have hsub := st_phase_triSub_ok code (k + 1) 0 (b :: ys') (by omega) L hst hinp (by simp [haux])
        let L1 := Function.update (Function.update (Function.update L .step [])
          .inp ((b :: ys').drop (k + 1))) .aux (List.replicate (k + 1 + 0) false)
        have hrest := st_phase_pour code .aux .step (by decide) .triRest .triPush rfl false L1 (fun _ => [])
        let L2 := Function.update (Function.update L1 .aux []) .step ((L1 .aux).reverse ++ L1 .step)
        have hL2eq : L2 = Function.update (Function.update L .step (List.replicate (k + 1) false))
            .inp ((b :: ys').drop (k + 1)) := by
          funext s; cases s <;> simp [L2, L1, haux]
        let L3 := Function.update (Function.update (Function.update L .step (List.replicate (k + 2) false))
          .inp ((b :: ys').drop (k + 1))) .ncnt (List.replicate (k + 1) false)
        have hpush : (stageTM code).step
            ⟨some (.inl .triPush), (none, false, none), mkStStk L2 (fun _ => [])⟩ =
            some ⟨some (.inl .triLoop), (none, false, none), mkStStk L3 (fun _ => [])⟩ := by
          change some (TM2.stepAux (stProgLocal code .triPush) _ _) = _
          simp only [stProgLocal, TM2.stepAux, mkStStk, hL2eq, updStLocal,
            Function.update_apply, reduceCtorEq, ↓reduceIte, hnc, List.replicate_succ]
          congr 3
          funext s; cases s <;> simp [L3, List.replicate_succ]
        have hstepAll : StStepsTo code
            ⟨some (.inl .triLoop), (none, false, none), mkStStk L (fun _ => [])⟩
            ⟨some (.inl .triLoop), (none, false, none), mkStStk L3 (fun _ => [])⟩
            (2 * k + 6) := by
          have h1 := (((StStepsTo.one code hpeek).trans code hsub).trans code hrest).trans code
            (StStepsTo.one code hpush)
          refine h1.weaken code ?_
          have hlen1 : (L1 .aux).length = k + 1 := by simp [L1]
          omega
        have hdrop_len : ((b :: ys').drop (k + 1)).length = r - (k + 1) := by
          simp only [List.length_drop, hylen]
        have hsum' : (r - (k + 1)) + tri1 (k + 1) = len := by
          rw [tri1_succ]; omega
        have hIH := ih (r - (k + 1)) (by omega) ((b :: ys').drop (k + 1)) (k + 1) hdrop_len hsum' L3
          (by simp [L3]) (by simp [L3]) (by simp [L3]) (by simp [L3, haux])
        constructor
        · intro n hn
          have hkn : k < n := by
            by_contra hge
            have hnk : n ≤ k := by omega
            have hle : tri1 n ≤ tri1 k := tri1_strictMono.monotone hnk
            have hrpos : 0 < r := by simp at hylen; omega
            omega
          have htail := hIH.1 n hn
          have hfin : Function.update (Function.update (Function.update L3 .step (List.replicate (n + 1) false))
              .inp []) .ncnt (List.replicate n false) =
              Function.update (Function.update (Function.update L .step (List.replicate (n + 1) false))
                .inp []) .ncnt (List.replicate n false) := by
            funext s; cases s <;> simp [L3]
          rw [hfin] at htail
          refine (hstepAll.trans code htail).weaken code ?_
          have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
          omega
        · intro hno
          rcases hIH.2 hno with ⟨L', hout', hlen', htail⟩
          have hL3len : stLocalLen L3 ≤ stLocalLen L + 2 := by
            simp only [stLocalLen, L3, Function.update_apply, reduceCtorEq, ↓reduceIte,
              hst, hinp, hnc, List.length_replicate, hylen, hdrop_len]
            omega
          refine ⟨L', by simpa [L3] using hout', by omega, ?_⟩
          refine (hstepAll.trans code htail).weaken code ?_
          have : len + 1 - k = (len + 1 - (k + 1)) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
          omega
      · have hrk : r < k + 1 := by omega
        constructor
        · intro n hn
          exfalso
          have hrpos : 0 < r := by simp at hylen; omega
          have hlt1 : tri1 k < tri1 n := by omega
          have hlt2 : tri1 n < tri1 (k + 1) := by rw [tri1_succ]; omega
          have hkn : k < n := by
            by_contra hge
            have := tri1_strictMono.monotone (by omega : n ≤ k)
            omega
          have hk1 : k + 1 ≤ n := by omega
          have := tri1_strictMono.monotone hk1
          omega
        · intro _
          rcases st_phase_triSub_fail code (b :: ys') (k + 1) 0 (by omega) L hst hinp (by simp [haux]) with
            ⟨L', hout', hlen', hfail⟩
          refine ⟨L', hout', by omega, ((StStepsTo.one code hpeek).trans code hfail).weaken code ?_⟩
          have h1 : 1 ≤ len + 1 - k := by omega
          have h2 : 1 * (2 * len + 8) ≤ (len + 1 - k) * (2 * len + 8) :=
            Nat.mul_le_mul_right _ h1
          omega

theorem true_mem_binInc : ∀ bs : List Bool, true ∈ binInc bs
  | [] => by simp [binInc]
  | false :: _ => by simp [binInc]
  | true :: bs => by simp [binInc, true_mem_binInc bs]

theorem true_mem_bits_succ (k : ℕ) : true ∈ Nat.bits (k + 1) := by
  rw [← binInc_bits]
  exact true_mem_binInc (Nat.bits k)

theorem st_phase_decOne :
    ∀ (bs : List Bool) (a : ℕ), true ∈ bs → ∀ (L : SLocK → List Bool),
      L .mcopy = bs →
      L .aux = List.replicate a true →
      StStepsTo code
        ⟨some (.inl .decM), (none, false, none), mkStStk L (fun _ => [])⟩
        ⟨some (.inl .decPush), (none, false, none),
          mkStStk (Function.update (Function.update L .mcopy (List.replicate a true ++ binDec bs))
            .aux []) (fun _ => [])⟩
        (2 * bs.length + a + 2) := by
  intro bs
  induction bs with
  | nil => intro _ h; cases h
  | cons b bs ih =>
    intro a ht L hmc haux
    cases b with
    | true =>
      cases bs with
      | nil =>
        have h1 : (stageTM code).step
            ⟨some (.inl .decM), (none, false, none), mkStStk L (fun _ => [])⟩ =
            some ⟨some (.inl .decRest), (none, false, none),
              mkStStk (Function.update L .mcopy []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (stProgLocal code .decM) _ _) = _
          simp only [stProgLocal, TM2.stepAux, mkStStk, hmc, List.head?_cons, List.head?_nil,
            Option.isSome_some, Option.isSome_none, Option.getD_some, Bool.cond_true,
            Bool.cond_false, List.tail_cons, updStLocal, Function.update_self]
          rfl
        let L1 := Function.update L .mcopy []
        have h2 := st_phase_pour code .aux .mcopy (by decide) .decRest .decPush rfl false L1 (fun _ => [])
        have hlen : (L1 .aux).length = a := by simp [L1, haux]
        have heq : Function.update (Function.update L1 .aux []) .mcopy ((L1 .aux).reverse ++ L1 .mcopy) =
            Function.update (Function.update L .mcopy (List.replicate a true ++ binDec [true])) .aux [] := by
          funext k; cases k <;> simp [L1, haux, binDec]
        rw [hlen, heq] at h2
        exact ((StStepsTo.one code h1).trans code h2).weaken code (by simp; omega)
      | cons b' bs' =>
        have h1 : (stageTM code).step
            ⟨some (.inl .decM), (none, false, none), mkStStk L (fun _ => [])⟩ =
            some ⟨some (.inl .decRest), (none, false, none),
              mkStStk (Function.update L .mcopy (false :: b' :: bs')) (fun _ => [])⟩ := by
          change some (TM2.stepAux (stProgLocal code .decM) _ _) = _
          simp only [stProgLocal, TM2.stepAux, mkStStk, hmc, List.head?_cons,
            Option.isSome_some, Option.getD_some, Bool.cond_true, List.tail_cons,
            updStLocal, Function.update_self, Function.update_idem]
          rfl
        let L1 := Function.update L .mcopy (false :: b' :: bs')
        have h2 := st_phase_pour code .aux .mcopy (by decide) .decRest .decPush rfl false L1 (fun _ => [])
        have hlen : (L1 .aux).length = a := by simp [L1, haux]
        have heq : Function.update (Function.update L1 .aux []) .mcopy ((L1 .aux).reverse ++ L1 .mcopy) =
            Function.update (Function.update L .mcopy (List.replicate a true ++ binDec (true :: b' :: bs')))
              .aux [] := by
          funext k; cases k <;> simp [L1, haux, binDec]
        rw [hlen, heq] at h2
        exact ((StStepsTo.one code h1).trans code h2).weaken code (by simp; omega)
    | false =>
      have ht' : true ∈ bs := by simpa using ht
      let L1 := Function.update (Function.update L .mcopy bs) .aux (List.replicate (a + 1) true)
      have h1 : (stageTM code).step
          ⟨some (.inl .decM), (none, false, none), mkStStk L (fun _ => [])⟩ =
          some ⟨some (.inl .decM), (none, false, none), mkStStk L1 (fun _ => [])⟩ := by
        change some (TM2.stepAux (stProgLocal code .decM) _ _) = _
        simp only [stProgLocal, TM2.stepAux, mkStStk, hmc, haux, List.head?_cons,
          Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
          List.tail_cons, updStLocal, Function.update_apply, reduceCtorEq, ↓reduceIte,
          L1, List.replicate_succ]
        rfl
      have hrest := ih (a + 1) ht' L1 (by simp [L1]) (by simp [L1])
      have heq : Function.update (Function.update L1 .mcopy (List.replicate (a + 1) true ++ binDec bs))
          .aux [] =
          Function.update (Function.update L .mcopy (List.replicate a true ++ binDec (false :: bs)))
            .aux [] := by
        funext k
        cases k <;> simp [L1, binDec, List.replicate_succ', List.append_assoc]
      rw [heq] at hrest
      exact ((StStepsTo.one code h1).trans code hrest).weaken code (by simp; omega)

theorem st_phase_decLoop :
    ∀ (k u : ℕ) (L : SLocK → List Bool),
      L .mcopy = Nat.bits k →
      L .munary = List.replicate u false →
      L .aux = [] →
      StStepsTo code
        ⟨some (.inl .decM), (none, false, none), mkStStk L (fun _ => [])⟩
        ⟨some (.inl .minLoop), (none, false, none),
          mkStStk (Function.update (Function.update L .mcopy [])
            .munary (List.replicate (k + u + 2) false)) (fun _ => [])⟩
        (k * (2 * k + 5) + 2) := by
  intro k
  induction k with
  | zero =>
    intro u L hmc hmu haux
    have hmc0 : L .mcopy = [] := hmc
    have h1 : (stageTM code).step
        ⟨some (.inl .decM), (none, false, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl .addTwo), (none, false, none), mkStStk L (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code .decM) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, hmc0, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, updStLocal]
      congr 3
      funext s; cases s <;> simp [hmc0]
    have h2 : (stageTM code).step
        ⟨some (.inl .addTwo), (none, false, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl .minLoop), (none, false, none),
          mkStStk (Function.update (Function.update L .mcopy [])
            .munary (List.replicate (0 + u + 2) false)) (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code .addTwo) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, hmu, updStLocal, Function.update_self,
        Function.update_idem]
      congr 3
      funext s; cases s <;> simp [hmc, List.replicate_succ]
    exact ((StStepsTo.one code h1).trans code (StStepsTo.one code h2)).weaken code (by omega)
  | succ k ih =>
    intro u L hmc hmu haux
    have h1 := st_phase_decOne code (Nat.bits (k + 1)) 0 (true_mem_bits_succ k) L hmc (by simp [haux])
    let L1 := Function.update (Function.update L .mcopy (Nat.bits k)) .aux []
    have hL1eq : Function.update (Function.update L .mcopy (List.replicate 0 true ++ binDec (Nat.bits (k + 1))))
        .aux [] = L1 := by
      funext s; cases s <;> simp [L1, binDec_bits_succ]
    rw [hL1eq] at h1
    let L2 := Function.update L1 .munary (List.replicate (u + 1) false)
    have h2 : (stageTM code).step
        ⟨some (.inl .decPush), (none, false, none), mkStStk L1 (fun _ => [])⟩ =
        some ⟨some (.inl .decM), (none, false, none), mkStStk L2 (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code .decPush) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, updStLocal]
      congr 3
      funext s; cases s <;> simp [L2, L1, hmu, List.replicate_succ]
    have hrest := ih (u + 1) L2 (by simp [L2, L1]) (by simp [L2]) (by simp [L2, L1])
    have heq : Function.update (Function.update L2 .mcopy []) .munary (List.replicate (k + (u + 1) + 2) false) =
        Function.update (Function.update L .mcopy []) .munary (List.replicate (k + 1 + u + 2) false) := by
      funext s; cases s <;> simp [L2, L1, haux, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [heq] at hrest
    refine ((h1.trans code (StStepsTo.one code h2)).trans code hrest).weaken code ?_
    have hbl := bits_length_le (k + 1)
    have hmul : (k + 1) * (2 * (k + 1) + 5) = k * (2 * k + 5) + 4 * k + 7 := by ring
    omega

theorem st_phase_minLoop :
    ∀ (a b done : ℕ) (L : SLocK → List Bool),
      L .ncnt = List.replicate a false →
      L .munary = List.replicate b false →
      L .rbits = Nat.bits done →
      L .aux = [] →
      ∃ L', L' .out = L .out ∧ L' .mbits = L .mbits ∧
        L' .rbits = Nat.bits (done + min a b) ∧ L' .aux = [] ∧
        stLocalLen L' ≤ stLocalLen L + (min a b) + 1 ∧
        StStepsTo code
          ⟨some (.inl .minLoop), (none, false, none), mkStStk L (fun _ => [])⟩
          ⟨some (.inl .loadR1), (none, false, none), mkStStk L' (fun _ => [])⟩
          (min a b * (2 * (done + min a b) + 4) + 1) := by
  intro a
  induction a with
  | zero =>
    intro b done L hnc hmu hrb haux
    refine ⟨L, rfl, rfl, by simpa using hrb, haux, by omega, ?_⟩
    have hstep : (stageTM code).step
        ⟨some (.inl .minLoop), (none, false, none), mkStStk L (fun _ => [])⟩ =
        some ⟨some (.inl .loadR1), (none, false, none), mkStStk L (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code .minLoop) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, hnc, List.replicate_zero, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, updStLocal]
      congr 3
      funext s; cases s <;> simp [hnc]
    exact (StStepsTo.one code hstep).weaken code (by simp)
  | succ a ih =>
    intro b done L hnc hmu hrb haux
    cases b with
    | zero =>
      let L1 := Function.update L .ncnt (List.replicate a false)
      refine ⟨L1, by simp [L1], by simp [L1], by simp [L1, hrb], by simp [L1, haux], ?_, ?_⟩
      · simp only [stLocalLen, L1, Function.update_apply, reduceCtorEq, ↓reduceIte,
          hnc, List.length_replicate]
        omega
      · have hstep : (stageTM code).step
            ⟨some (.inl .minLoop), (none, false, none), mkStStk L (fun _ => [])⟩ =
            some ⟨some (.inl .loadR1), (none, false, none), mkStStk L1 (fun _ => [])⟩ := by
          change some (TM2.stepAux (stProgLocal code .minLoop) _ _) = _
          simp only [stProgLocal, TM2.stepAux, mkStStk, hnc, hmu, List.replicate_succ,
            List.replicate_zero, List.head?_cons, List.head?_nil, Option.isSome_some,
            Option.isSome_none, Bool.cond_true, Bool.cond_false, List.tail_cons, List.tail_nil,
            updStLocal, Function.update_apply, reduceCtorEq, ↓reduceIte]
          congr 3
          funext s; cases s <;> simp [L1, hmu]
        exact (StStepsTo.one code hstep).weaken code (by simp)
    | succ b =>
      let L1 := Function.update (Function.update L .ncnt (List.replicate a false))
        .munary (List.replicate b false)
      have h1 : (stageTM code).step
          ⟨some (.inl .minLoop), (none, false, none), mkStStk L (fun _ => [])⟩ =
          some ⟨some (.inl .incR1), (none, false, none), mkStStk L1 (fun _ => [])⟩ := by
        change some (TM2.stepAux (stProgLocal code .minLoop) _ _) = _
        simp only [stProgLocal, TM2.stepAux, mkStStk, hnc, hmu, List.replicate_succ,
          List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, updStLocal,
          Function.update_apply, reduceCtorEq, ↓reduceIte, L1]
        rfl
      have h2 := st_phase_binInc code .rbits (by decide) .incR1 .incR2 .minLoop rfl rfl false L1
        (by simp [L1, haux])
      let L2 := Function.update L1 .rbits (Nat.bits (done + 1))
      have hL2eq : Function.update L1 .rbits (binInc (L1 .rbits)) = L2 := by
        funext s; cases s <;> simp [L2, L1, hrb, binInc_bits]
      rw [hL2eq] at h2
      rcases ih b (done + 1) L2 (by simp [L2, L1]) (by simp [L2, L1]) (by simp [L2]) (by simp [L2, L1, haux]) with
        ⟨L', hout', hmb', hrb', haux', hlen', hrest⟩
      have hmin : min (a + 1) (b + 1) = min a b + 1 := Nat.succ_min_succ a b
      have hL2len : stLocalLen L2 ≤ stLocalLen L := by
        simp only [stLocalLen, L2, L1, Function.update_apply, reduceCtorEq, ↓reduceIte,
          hnc, hmu, hrb, List.length_replicate]
        have hbl : (Nat.bits (done + 1)).length ≤ (Nat.bits done).length + 1 := by
          rw [← binInc_bits]
          have : ∀ l : List Bool, (binInc l).length ≤ l.length + 1 := by
            intro l; induction l with
            | nil => simp [binInc]
            | cons x l ihl => cases x <;> simp [binInc] <;> omega
          exact this (Nat.bits done)
        omega
      refine ⟨L', by simpa [L2, L1] using hout', by simpa [L2, L1] using hmb', ?_, haux', by omega, ?_⟩
      · simpa [hmin, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrb'
      · refine (((StStepsTo.one code h1).trans code h2).trans code hrest).weaken code ?_
        have hrb_len : (L1 .rbits).length ≤ done := by
          simp only [L1, Function.update_apply, reduceCtorEq, ↓reduceIte, hrb]
          exact bits_length_le done
        have hmul : (min a b + 1) * (2 * (done + (min a b + 1)) + 4) =
            min a b * (2 * (done + 1 + min a b) + 4) + (2 * (done + 1 + min a b) + 4) := by ring
        rw [hmin, hmul]
        omega

theorem st_phase_loadR2 :
    ∀ (xs : List Bool) (acc : List Γ') (L : SLocK → List Bool),
      L .aux = xs →
      StStepsTo code
        ⟨some (.inl .loadR2), (none, false, none),
          mkStStk L (Function.update (fun _ => []) .main acc)⟩
        ⟨some (.inl .loadM1), (none, false, none),
          mkStStk (Function.update L .aux [])
            (Function.update (fun _ => []) .main
              (Γ'.cons :: (xs.reverse.map (fun b => if b then Γ'.bit1 else Γ'.bit0) ++ acc)))⟩
        (xs.length + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro acc L haux
    have hstep : (stageTM code).step
        ⟨some (.inl .loadR2), (none, false, none),
          mkStStk L (Function.update (fun _ => []) .main acc)⟩ =
        some ⟨some (.inl .loadM1), (none, false, none),
          mkStStk (Function.update L .aux [])
            (Function.update (fun _ => []) .main (Γ'.cons :: acc))⟩ := by
      change some (TM2.stepAux (stProgLocal code .loadR2) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, haux, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, updStLocal, updStSub, Function.update_self, Function.update_idem]
      rfl
    simpa using StStepsTo.one code hstep
  | cons b xs ih =>
    intro acc L haux
    let L1 := Function.update L .aux xs
    let g := if b then Γ'.bit1 else Γ'.bit0
    have hstep : (stageTM code).step
        ⟨some (.inl .loadR2), (none, false, none),
          mkStStk L (Function.update (fun _ => []) .main acc)⟩ =
        some ⟨some (.inl .loadR2), (none, false, none),
          mkStStk L1 (Function.update (fun _ => []) .main (g :: acc))⟩ := by
      change some (TM2.stepAux (stProgLocal code .loadR2) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, haux, List.head?_cons, Option.isSome_some,
        Option.getD_some, Bool.cond_true, List.tail_cons, updStLocal, updStSub,
        Function.update_self, Function.update_idem]
      rfl
    have hrest := ih (g :: acc) L1 (by simp [L1])
    have heqL : Function.update L1 .aux [] = Function.update L .aux [] := by
      funext k; cases k <;> simp [L1]
    have heqR : xs.reverse.map (fun b => if b then Γ'.bit1 else Γ'.bit0) ++ g :: acc =
        (b :: xs).reverse.map (fun b => if b then Γ'.bit1 else Γ'.bit0) ++ acc := by
      simp [g, List.reverse_cons, List.map_append, List.append_assoc]
    rw [heqL, heqR] at hrest
    exact ((StStepsTo.one code hstep).trans code hrest).weaken code (by simp; omega)

theorem st_phase_loadM2 :
    ∀ (xs : List Bool) (acc : List Γ') (L : SLocK → List Bool),
      L .aux = xs →
      StStepsTo code
        ⟨some (.inl .loadM2), (none, false, none),
          mkStStk L (Function.update (fun _ => []) .main acc)⟩
        ⟨some (.inr (SubTM code).main), (none, false, none),
          mkStStk (Function.update L .aux [])
            (Function.update (fun _ => []) .main
              (xs.reverse.map (fun b => if b then Γ'.bit1 else Γ'.bit0) ++ acc))⟩
        (xs.length + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro acc L haux
    have hstep : (stageTM code).step
        ⟨some (.inl .loadM2), (none, false, none),
          mkStStk L (Function.update (fun _ => []) .main acc)⟩ =
        some ⟨some (.inr (SubTM code).main), (none, false, none),
          mkStStk (Function.update L .aux []) (Function.update (fun _ => []) .main acc)⟩ := by
      change some (TM2.stepAux (stProgLocal code .loadM2) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, haux, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, updStLocal]
      rfl
    simpa using StStepsTo.one code hstep
  | cons b xs ih =>
    intro acc L haux
    let L1 := Function.update L .aux xs
    let g := if b then Γ'.bit1 else Γ'.bit0
    have hstep : (stageTM code).step
        ⟨some (.inl .loadM2), (none, false, none),
          mkStStk L (Function.update (fun _ => []) .main acc)⟩ =
        some ⟨some (.inl .loadM2), (none, false, none),
          mkStStk L1 (Function.update (fun _ => []) .main (g :: acc))⟩ := by
      change some (TM2.stepAux (stProgLocal code .loadM2) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, haux, List.head?_cons, Option.isSome_some,
        Option.getD_some, Bool.cond_true, List.tail_cons, updStLocal, updStSub,
        Function.update_self, Function.update_idem]
      rfl
    have hrest := ih (g :: acc) L1 (by simp [L1])
    have heqL : Function.update L1 .aux [] = Function.update L .aux [] := by
      funext k; cases k <;> simp [L1]
    have heqR : xs.reverse.map (fun b => if b then Γ'.bit1 else Γ'.bit0) ++ g :: acc =
        (b :: xs).reverse.map (fun b => if b then Γ'.bit1 else Γ'.bit0) ++ acc := by
      simp [g, List.reverse_cons, List.map_append, List.append_assoc]
    rw [heqL, heqR] at hrest
    exact ((StStepsTo.one code hstep).trans code hrest).weaken code (by simp; omega)

theorem st_step_subReturn (ans : Bool) (L : SLocK → List Bool) :
    (stageTM code).step
      ⟨some (.inl .subReturn), (none, false, none),
        mkStStk L (Function.update (fun _ => []) .main (trList [if ans then 1 else 0]))⟩ =
      some ⟨some (.inl .clrInp), (none, ans, none), mkStStk L (fun _ => [])⟩ := by
  change some (TM2.stepAux (stProgLocal code .subReturn) _ _) = _
  cases ans with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, trList_zero, stProgLocal, TM2.stepAux, mkStStk,
      Function.update_self, List.head?_cons, Option.some.injEq, reduceCtorEq, decide_false,
      Bool.cond_false, List.tail_cons, updStSub, Function.update_idem]
    congr 3
    funext k; cases k <;> rfl
  | true =>
    simp only [↓reduceIte, trList_one, stProgLocal, TM2.stepAux, mkStStk,
      Function.update_self, List.head?_cons, decide_true, Bool.cond_true, List.tail_cons,
      updStSub, Function.update_idem]
    congr 3
    funext k; cases k <;> rfl

end StageMachine

/-! ### 7. Proof of `fpt_stage_diagS` and main disproof theorem `not_t_b211059b7c83` -/

theorem fpt_stage_diagS : Fpt (Stage (B_of diagS)) := by
  open Turing.PartrecToTM2 in
  rcases exists_code_stageCheck with ⟨code, hcode⟩
  -- Extract step count function `Tsub m r` for `finPartrecTM code` on `[m, r]`
  have hsub_ex : ∀ m r : ℕ, ∃ T : ℕ,
      (flip bind (SubTM code).step)^[T] (some (initList (SubTM code) (trList [m, r]))) =
        some (haltList (SubTM code) (trList [stageCheckNat m r])) :=
    fun m r => finPartrecTM_eval code [m, r] [stageCheckNat m r] (hcode m r)
  let Tsub : ℕ → ℕ → ℕ := fun m r => Classical.choose (hsub_ex m r)
  have hTsub : ∀ m r : ℕ,
      (flip bind (SubTM code).step)^[Tsub m r] (some (initList (SubTM code) (trList [m, r]))) =
        some (haltList (SubTM code) (trList [stageCheckNat m r])) :=
    fun m r => Classical.choose_spec (hsub_ex m r)
  let maxSub : ℕ → ℕ := fun m => (Finset.range (m + 3)).sup (Tsub m)
  have hTsub_le : ∀ m r : ℕ, r ≤ m + 2 → Tsub m r ≤ maxSub m := fun m r hr =>
    Finset.le_sup (f := Tsub m) (Finset.mem_range.2 (by omega))
  -- Define the FPT bound `f m * (y.length ^ 2 + 1)`
  let f : ℕ → ℕ := fun m => maxSub m + 10 * m ^ 2 + 60 * m + 120
  let dec : List Bool × ℕ → Bool := fun p =>
    if h : ∃ n : ℕ, p.1.length = tri1 n then
      stageCheck diagS p.2 (min (Classical.choose h) (p.2 + 2))
    else false
  have hdec : ∀ p : List Bool × ℕ, p ∈ Stage (B_of diagS) ↔ dec p = true := by
    intro p
    rw [mem_stage_B_of]
    unfold dec
    by_cases h : ∃ n : ℕ, p.1.length = tri1 n
    · rw [dif_pos h]
      have hn := Classical.choose_spec h
      constructor
      · rintro ⟨n, hlen, hsc⟩
        have heq : n = Classical.choose h := tri1_inj (hlen.symm.trans hn)
        subst heq; exact hsc
      · intro hsc
        exact ⟨Classical.choose h, hn, hsc⟩
    · rw [dif_neg h]
      constructor
      · rintro ⟨n, hlen, _⟩; exact absurd ⟨n, hlen⟩ h
      · intro hf; cases hf
  refine ⟨f, 2, dec, ⟨stageTM code, Equiv.refl Bool, Equiv.refl Bool⟩, hdec, fun ⟨y, m⟩ => ?_⟩
  -- Prove `StStepsTo code (initList (stageTM code) (encodeNat m ++ y)) (haltList (stageTM code) [dec (y, m)]) (f m * (y.length ^ 2 + 1))`
  have hrun_full : StStepsTo code
      (initList (stageTM code) (encodeNat m ++ y))
      (haltList (stageTM code) [dec (y, m)])
      (f m * (y.length ^ 2 + 1)) := by
    have hparse := st_phase_parseM code y m
    let L0 : SLocK → List Bool := Function.update (Function.update (fun _ => []) .inp y) .mbits (Nat.bits m)
    let L1 : SLocK → List Bool := Function.update L0 .step [false]
    have hinitTri : (stageTM code).step
        ⟨some (.inl .initTri), (none, false, none), mkStStk L0 (fun _ => [])⟩ =
        some ⟨some (.inl .triLoop), (none, false, none), mkStStk L1 (fun _ => [])⟩ := by
      change some (TM2.stepAux (stProgLocal code .initTri) _ _) = _
      simp only [stProgLocal, TM2.stepAux, mkStStk, updStLocal, L1, L0,
        Function.update_apply, reduceCtorEq, ↓reduceIte]
      rfl
    have htri := st_phase_triLoop code y.length y.length y 0 rfl (by simp [tri1]) L1
      (by simp [L1]) (by simp [L1, L0]) (by simp [L1, L0]) (by simp [L1, L0])
    have hL1len : stLocalLen L1 ≤ y.length + m + 1 := by
      simp only [stLocalLen, L1, L0, Function.update_apply, reduceCtorEq, ↓reduceIte,
        List.length_nil, List.length_singleton]
      have := bits_length_le m
      omega
    by_cases hex : ∃ n : ℕ, y.length = tri1 n
    · -- Case 1: y.length = tri1 n
      set n := Classical.choose hex
      have hn_eq : tri1 n = y.length := (Classical.choose_spec hex).symm
      have hdec_eq : dec (y, m) = stageCheck diagS m (min n (m + 2)) := by
        simp only [dec, hex, ↓reduceDIte, n]
      have hn_le : n ≤ y.length := by have := tri1_ge n; omega
      have htri_ok := htri.1 n hn_eq
      let L2 := Function.update (Function.update (Function.update L1 .step (List.replicate (n + 1) false))
        .inp []) .ncnt (List.replicate n false)
      -- Phase 3: copyM1 + copyM2 + decLoop + addTwo
      have hcp1 := st_phase_pour code .mbits .aux (by decide) .copyM1 .copyM2 rfl false L2 (fun _ => [])
      set L3 := Function.update (Function.update L2 .mbits []) .aux ((L2 .mbits).reverse ++ L2 .aux)
      have hcp2 := st_phase_pourCopy code .aux .mbits .mcopy (by decide) (by decide) (by decide)
        .copyM2 .decM rfl false L3
      set L4 := Function.update (Function.update (Function.update L3 .aux [])
        .mbits ((L3 .aux).reverse ++ L3 .mbits)) .mcopy ((L3 .aux).reverse ++ L3 .mcopy)
      have hL4_mb : L4 .mbits = Nat.bits m := by simp [L4, L3, L2, L1, L0]
      have hL4_mc : L4 .mcopy = Nat.bits m := by simp [L4, L3, L2, L1, L0]
      have hL4_mu : L4 .munary = [] := by simp [L4, L3, L2, L1, L0]
      have hL4_nc : L4 .ncnt = List.replicate n false := by simp [L4, L3, L2, L1, L0]
      have hL4_rb : L4 .rbits = [] := by simp [L4, L3, L2, L1, L0]
      have hL4_ax : L4 .aux = [] := by simp [L4, L3, L2, L1, L0]
      have hL4_out : L4 .out = [] := by simp [L4, L3, L2, L1, L0]
      have hdecLoop := st_phase_decLoop code m 0 L4 hL4_mc (by simp [hL4_mu]) hL4_ax
      let L5 := Function.update (Function.update L4 .mcopy []) .munary (List.replicate (m + 0 + 2) false)
      -- Phase 4: minLoop
      rcases st_phase_minLoop code n (m + 2) 0 L5
        (by simp [L5, hL4_nc]) (by simp [L5]) (by simp [L5, hL4_rb]) (by simp [L5, hL4_ax]) with
        ⟨L6, hL6_out, hL6_mb, hL6_rb, hL6_ax, hL6_len, hmin⟩
      set r := min n (m + 2)
      have hr_le : r ≤ m + 2 := Nat.min_le_right n (m + 2)
      have hL6_rb' : L6 .rbits = Nat.bits r := by simpa [r] using hL6_rb
      have hL6_mb' : L6 .mbits = Nat.bits m := by simpa [L5, hL4_mb] using hL6_mb
      have hL6_out' : L6 .out = [] := by simpa [L5, hL4_out] using hL6_out
      -- Phase 5: loadR1 + loadR1b + loadR2 + loadM1 + loadM2
      have hldR1 : (stageTM code).step
          ⟨some (.inl .loadR1), (none, false, none), mkStStk L6 (fun _ => [])⟩ =
          some ⟨some (.inl .loadR1b), (none, false, none),
            mkStStk L6 (Function.update (fun _ => []) .main [.cons])⟩ := by
        change some (TM2.stepAux (stProgLocal code .loadR1) _ _) = _
        simp only [stProgLocal, TM2.stepAux, mkStStk, updStSub]
        rfl
      have hldR1b := st_phase_pour code .rbits .aux (by decide) .loadR1b .loadR2 rfl false L6
        (Function.update (fun _ => []) .main [.cons])
      set L7 := Function.update (Function.update L6 .rbits []) .aux ((L6 .rbits).reverse ++ L6 .aux)
      have hldR2 := st_phase_loadR2 code (Nat.bits r).reverse [.cons] L7 (by simp [L7, hL6_rb', hL6_ax])
      set L8 := Function.update L7 .aux []
      have hldM1 := st_phase_pour code .mbits .aux (by decide) .loadM1 .loadM2 rfl false L8
        (Function.update (fun _ => []) .main (.cons :: (trNat r ++ [.cons])))
      set L9 := Function.update (Function.update L8 .mbits []) .aux ((L8 .mbits).reverse ++ L8 .aux)
      have hldM2 := st_phase_loadM2 code (Nat.bits m).reverse (.cons :: (trNat r ++ [.cons])) L9
        (by simp [L9, L8, L7, hL6_mb', hL6_ax])
      set L10 := Function.update L9 .aux []
      have hR2_eq : (Nat.bits r).reverse.reverse.map (fun b => if b then Γ'.bit1 else Γ'.bit0) ++ [.cons] =
          trNat r ++ [.cons] := by
        rw [List.reverse_reverse, trNat_eq_bits]
      rw [hR2_eq] at hldR2
      have hM2_eq : (Nat.bits m).reverse.reverse.map (fun b => if b then Γ'.bit1 else Γ'.bit0) ++
          .cons :: (trNat r ++ [.cons]) = trList [m, r] := by
        rw [List.reverse_reverse, ← trNat_eq_bits, trList_pair]
      rw [hM2_eq] at hldM2
      -- Phase 6: runSub + subReturn + clearAll
      have hsub := runStSub code false L10 (trList [m, r]) (trList [stageCheckNat m r]) (Tsub m r) (hTsub m r)
      have hret := st_step_subReturn code (stageCheck diagS m r) L10
      have hclr := st_phase_clearAll code (stageCheck diagS m r) L10 (by simp [L10, L9, L8, L7, hL6_out'])
      -- Chain all phases!
      have hall := (((((((((((((hparse.trans code (StStepsTo.one code hinitTri)).trans code htri_ok).trans code hcp1).trans code hcp2).trans code hdecLoop).trans code hmin).trans code (StStepsTo.one code hldR1)).trans code hldR1b).trans code hldR2).trans code hldM1).trans code hldM2).trans code hsub).trans code (StStepsTo.one code hret)).trans code hclr
      rw [← hdec_eq] at hall
      refine hall.weaken code ?_
      -- Bound total steps by `f m * (y.length ^ 2 + 1)`
      have hbm : (Nat.bits m).length ≤ m := bits_length_le m
      have hbr : (Nat.bits r).length ≤ r := bits_length_le r
      have hL2_mb : (L2 .mbits).length ≤ m := by simp [L2, L1, L0]; exact hbm
      have hL3_ax : (L3 .aux).length ≤ m := by simp [L3, L2, L1, L0]; exact hbm
      have hL5_len : stLocalLen L5 ≤ 2 * y.length + 2 * m + 4 := by
        simp only [stLocalLen, L5, L4, L3, L2, L1, L0, Function.update_apply, reduceCtorEq, ↓reduceIte,
          List.length_nil, List.length_replicate, List.length_append, List.length_reverse]
        omega
      have hL6_rb_len : (L6 .rbits).length ≤ m + 2 := by
        rw [hL6_rb']; exact le_trans hbr hr_le
      have hL8_mb_len : (L8 .mbits).length ≤ m := by
        simp only [L8, L7, Function.update_apply, reduceCtorEq, ↓reduceIte, hL6_mb']
        exact hbm
      have hL10_len : stLocalLen L10 ≤ stLocalLen L6 := by
        simp only [stLocalLen, L10, L9, L8, L7, Function.update_apply, reduceCtorEq, ↓reduceIte,
          List.length_nil]
        omega
      have hsub_le : Tsub m r ≤ maxSub m := hTsub_le m r hr_le
      have htri_bd : (n - 0) * (2 * n + 6) + 1 ≤ 2 * y.length ^ 2 + 6 * y.length + 1 := by
        rw [Nat.sub_zero]
        have hsq : n * n ≤ y.length * y.length := Nat.mul_le_mul hn_le hn_le
        have : n * (2 * n + 6) = 2 * (n * n) + 6 * n := by ring
        have hsq2 : y.length ^ 2 = y.length * y.length := by ring
        omega
      have hmin_bd : r * (2 * (0 + r) + 4) + 1 ≤ 2 * (m + 2) ^ 2 + 4 * (m + 2) + 1 := by
        have hsq : r * r ≤ (m + 2) * (m + 2) := Nat.mul_le_mul hr_le hr_le
        have : r * (2 * (0 + r) + 4) = 2 * (r * r) + 4 * r := by ring
        have hsq2 : (m + 2) ^ 2 = (m + 2) * (m + 2) := by ring
        omega
      have hdec_bd : m * (2 * m + 5) + 2 = 2 * m ^ 2 + 5 * m + 2 := by ring
      have hlin_y : y.length ≤ y.length ^ 2 + 1 := by
        cases y.length with
        | zero => omega
        | succ k =>
          have : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
          have hsq : (k + 1) ^ 2 = (k + 1) * (k + 1) := by ring
          omega
      have hfm : f m = maxSub m + 10 * m ^ 2 + 60 * m + 120 := rfl
      have hexp : (maxSub m + 10 * m ^ 2 + 60 * m + 120) * (y.length ^ 2 + 1) =
          maxSub m * (y.length ^ 2 + 1) + 10 * m ^ 2 * (y.length ^ 2 + 1) +
          60 * m * (y.length ^ 2 + 1) + 120 * (y.length ^ 2 + 1) := by ring
      have h1 : maxSub m ≤ maxSub m * (y.length ^ 2 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : 10 * m ^ 2 ≤ 10 * m ^ 2 * (y.length ^ 2 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : 60 * m ≤ 60 * m * (y.length ^ 2 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h4 : 2 * (m + 2) ^ 2 + 4 * (m + 2) + 1 = 2 * m ^ 2 + 12 * m + 17 := by ring
      have hL10_bd : stLocalLen L10 ≤ 2 * y.length + 3 * m + 7 := by omega
      simp only [List.length_reverse]
      rw [hfm, hexp]
      omega
    · -- Case 2: y.length is not of the form tri1 n
      have hdec_eq : dec (y, m) = false := by simp only [dec, hex, ↓reduceDIte]
      have hno : ∀ n : ℕ, tri1 n ≠ y.length := fun n h => hex ⟨n, h.symm⟩
      rcases htri.2 hno with ⟨L', hout', hlen', hfail⟩
      have hclr := st_phase_clearAll code false L' (by simpa [L1, L0] using hout')
      have hall := ((hparse.trans code (StStepsTo.one code hinitTri)).trans code hfail).trans code hclr
      rw [← hdec_eq] at hall
      refine hall.weaken code ?_
      have hbm : (Nat.bits m).length ≤ m := bits_length_le m
      have hfail_bd : (y.length + 1 - 0) * (2 * y.length + 8) + 1 =
          2 * y.length ^ 2 + 10 * y.length + 9 := by
        rw [Nat.sub_zero]; ring
      have hlin_y : y.length ≤ y.length ^ 2 + 1 := by
        cases y.length with
        | zero => omega
        | succ k =>
          have : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
          have hsq : (k + 1) ^ 2 = (k + 1) * (k + 1) := by ring
          omega
      have hfm : f m = maxSub m + 10 * m ^ 2 + 60 * m + 120 := rfl
      have hexp : (maxSub m + 10 * m ^ 2 + 60 * m + 120) * (y.length ^ 2 + 1) =
          maxSub m * (y.length ^ 2 + 1) + 10 * m ^ 2 * (y.length ^ 2 + 1) +
          60 * m * (y.length ^ 2 + 1) + 120 * (y.length ^ 2 + 1) := by ring
      have h3 : 60 * m ≤ 60 * m * (y.length ^ 2 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      rw [hfm, hexp]
      omega
  rcases hrun_full with ⟨steps, hle, hrun⟩
  refine ⟨⟨⟨steps, ?_⟩, hle⟩⟩
  have hm1 : (encodeNat m ++ y).map (Equiv.refl Bool).invFun = encodeNat m ++ y := List.map_id _
  have hm2 : (Computability.encodeBool (dec (y, m))).map (Equiv.refl Bool).invFun = [dec (y, m)] := rfl
  change (flip bind (stageTM code).step)^[steps]
    (some (initList (stageTM code) ((encodeNat m ++ y).map (Equiv.refl Bool).invFun))) =
    some (haltList (stageTM code) ((Computability.encodeBool (dec (y, m))).map (Equiv.refl Bool).invFun))
  first
  | (erw [hm1, hm2]; exact hrun)
  | (simp only [hm1, hm2]; exact hrun)
  | (have e : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => List.map_id l; simp only [e]; exact hrun)
  | (convert hrun using 2 <;> simp_all)
  | (convert hrun using 3 <;> simp_all)
  | (convert hrun using 5 <;> simp_all)
  | (exact (by simpa [hm1, hm2] using hrun))

end ChordalStageDisproof

/-- **Main Theorem (Disproof of OpenGoat Truth row `b211059b7c83`).**
The exact byte-for-byte statement of `stmt-b211.txt` is **FALSE**: the language
`B = ChordalStageDisproof.B_of ChordalStageDisproof.diagS` satisfies `Fpt (Stage B)` while
failing `Fpt (Target B)`. -/
theorem not_t_b211059b7c83 : ¬ (
  open Finset PEqualNP.CircuitLowerBounds Classical in
  let Lang := Set (List Bool × ℕ)
  let Code (n : ℕ) := Fin (n*(n-1)/2) → Bool
  let V (n : ℕ) := Finset (Fin n)
  let Fpt (A : Lang) := ∃ (f : ℕ → ℕ) (c : ℕ),
    DecidableWithin (fun p : List Bool × ℕ => encodeNat p.2 ++ p.1) A
      (fun p => f p.2 * (p.1.length ^ c + 1))
  let ask (A : Lang) {n : ℕ} (x : Code n) (U P : V n) (t k : ℕ) :=
    (encodeNat n ++ List.ofFn x ++ List.ofFn (fun i => decide (i ∈ U)) ++
      List.ofFn (fun i => decide (i ∈ P)) ++ encodeNat t,k) ∈ A
  let readSet (B : Lang) {n : ℕ} (x : Code n) (U W : V n) (k : ℕ) : Option (V n) :=
    if ask B x U W 0 k then some (univ.filter fun i => ask B x U W (i.val+1) k) else none
  let pre (n t : ℕ) : V n := univ.filter fun i => i.val < t
  let run (B : Lang) {n : ℕ} (x : Code n) (k : ℕ) :=
    Nat.rec (motive := fun _ => Option (V n)) (some ∅) fun t r =>
      r.bind fun D => readSet B x (pre n (t+1)) (D ∪ (pre n (t+1) \ pre n t)) k
  let Stage (B : Lang) : Lang := {p | ∃ (n : ℕ) (x : Code n) (D : V n) (t j k : ℕ),
    p.1 = List.ofFn x ++ List.ofFn (fun i => decide (i ∈ D)) ∧ p.2 = Nat.pair k (Nat.pair t j) ∧
    Option.elim (readSet B x (pre n (t+1)) (D ∪ (pre n (t+1) \ pre n t)) k)
     False (fun E => j = 0 ∨ ∃ i : Fin n, j = i.val + 1 ∧ i ∈ E)}
  ∀ B, Fpt (Stage B) → Fpt {p | ∃ (n : ℕ) (x : Code n),
    p.1 = List.ofFn x ∧ (run B x p.2 n).isSome}
) := by
  intro h
  exact ChordalStageDisproof.not_fpt_target_diagS
    (h (ChordalStageDisproof.B_of ChordalStageDisproof.diagS) ChordalStageDisproof.fpt_stage_diagS)

#print axioms not_t_b211059b7c83


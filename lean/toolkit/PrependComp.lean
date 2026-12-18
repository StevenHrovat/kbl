import Mathlib

/-!
# Poly-Time Composition with Input Prepending (fun x => g (x ++ f x))

Offline proof of OpenGoat pnp task 4d265cafb195 (KT17 piece 4 of 4, L2 t0 30p):
for any polynomial-time computable binary string functions f, g : List Bool -> List Bool,
the function fun x => g (x ++ f x) is polynomial-time computable.

DMP / PDL IM frame:
- COUNT: 4 phases in prependTM (split, restore, run, prepend) taking n1 + 3*|x| + 3 steps;
  4 phases in compTM (c1, copyA, copyB, c2) taking n2 + 2*|B| + 2 + n1 steps;
  1 output-length bound |B| <= |x| + n1 * maxPush.
- WHY-LINKS:
  1. prependTM duplicates input x onto two auxiliary stacks (sRev, sCopy), restores x
     to c1.tm.k0, simulates c1, and pops sCopy = x.reverse onto c1.tm.k1 to yield
     x ++ f x in n1 + 3*|x| + 3 steps.
  2. compTM (vETM brick, lean/toolkit/vETM/VETM.lean) chains prependTM c1 and c2,
     combining step counts and output-length polynomial bounds via maxPush and poly_eval_le.
  3. Since PEqualNP.Library.ComputableInPolyTime ea eb h is definitionally
     Nonempty (Turing.TM2ComputableInPolyTime ea eb h), tm2_prepend_comp closes the task
     statement directly with zero external rests.
- TICKS: 3 (prependTM simulation, compTM simulation, polynomial budget arithmetic).
- BREAK: checked k0 = k1 case (handled uniformly by Function.update and haltList_stk);
  checked empty input x = [] (each copy phase takes 0 + 1 = 1 step); checked 0 warnings
  and standard axioms only (propext, Classical.choice, Quot.sound).
-/

namespace PrependComp

open Turing

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-! ### Generic flip bind iteration helpers -/

private theorem iter_none {σ : Type} (f : σ → Option σ) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private theorem iter_trans {σ : Type} (f : σ → Option σ) {n m : ℕ} {a b c : Option σ}
    (h₁ : (flip bind f)^[n] a = b) (h₂ : (flip bind f)^[m] b = c) :
    (flip bind f)^[m + n] a = c := by
  rw [Function.iterate_add_apply, h₁, h₂]

private theorem iter_sim {σ τ : Type} (f : σ → Option σ) (F : τ → Option τ) (φ : σ → τ)
    (hs : ∀ c c', f c = some c' → F (φ c) = some (φ c')) :
    ∀ (n : ℕ) (c c' : σ), (flip bind f)^[n] (some c) = some c' →
      (flip bind F)^[n] (some (φ c)) = some (φ c') := by
  intro n
  induction n with
  | zero => intro c c' h; cases h; rfl
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f c) = some c' at h
    change (flip bind F)^[n] (F (φ c)) = some (φ c')
    cases hc : f c with
    | none => rw [hc, iter_none] at h; cases h
    | some c₂ => rw [hc] at h; rw [hs c c₂ hc]; exact ih c₂ c' h

/-! ### Output-length bound per step (maxPush) -/

private def total {K : Type} [Fintype K] {Γ : K → Type} (S : ∀ k, List (Γ k)) : ℕ :=
  Finset.univ.sum fun k => (S k).length

private theorem total_update {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (L : List (Γ k)) :
    total (Function.update S k L) + (S k).length = total S + L.length := by
  unfold total
  have h1 := Finset.add_sum_erase Finset.univ (fun j => (Function.update S k L j).length)
    (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => (S j).length) (Finset.mem_univ k)
  have heq : (Finset.univ.erase k).sum (fun j => (Function.update S k L j).length) =
      (Finset.univ.erase k).sum (fun j => (S j).length) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self] at h1
  omega

private def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

private def maxPush (M : FinTM2) : ℕ :=
  Finset.univ.sum fun l => pushes (M.m l)

private theorem total_stepAux {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)),
      total (TM2.stepAux q v S).stk ≤ total S + pushes q := by
  induction q with
  | push k f q ih =>
    intro v S
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := total_update S k (f v :: S k)
    simp only [List.length_cons] at h2
    simp only [TM2.stepAux, pushes]
    omega
  | peek k f q ih =>
    intro v S
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    intro v S
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := total_update S k (S k).tail
    have h3 : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
    simp only [TM2.stepAux, pushes]
    omega
  | load f q ih => intro v S; exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [TM2.stepAux, pushes]
    cases p v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => intro v S; simp [TM2.stepAux, pushes]
  | halt => intro v S; simp [TM2.stepAux, pushes]

private theorem total_run (M : FinTM2) : ∀ (n : ℕ) (c c' : M.Cfg),
    (flip bind M.step)^[n] (some c) = some c' →
      total c'.stk ≤ total c.stk + n * maxPush M := by
  intro n
  induction n with
  | zero => intro c c' h; cases h; simp
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none => rw [show flip bind M.step (some ⟨none, v, S⟩) = none from rfl, iter_none] at h; cases h
    | some l =>
      change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some c' at h
      have h1 := ih _ _ h
      have h2 := total_stepAux (M.m l) v S
      have h3 : pushes (M.m l) ≤ maxPush M :=
        Finset.single_le_sum (f := fun l => pushes (M.m l)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)
      change total (TM2.stepAux (M.m l) v S).stk ≤ total S + pushes (M.m l) at h2
      change total c'.stk ≤ total S + (n + 1) * maxPush M
      rw [Nat.succ_mul]
      omega

private theorem initList_stk (M : FinTM2) (L : List (M.Γ M.k₀)) :
    (initList M L).stk = Function.update (fun _ => []) M.k₀ L := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

private theorem haltList_stk (M : FinTM2) (L : List (M.Γ M.k₁)) :
    (haltList M L).stk = Function.update (fun _ => []) M.k₁ L := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp [haltList]
  · simp [haltList, h]

private theorem total_single {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} (k : K)
    (L : List (Γ k)) : total (Function.update (fun j => ([] : List (Γ j))) k L) = L.length := by
  have := total_update (fun j => ([] : List (Γ j))) k L
  unfold total at this ⊢
  simp only [List.length_nil, Finset.sum_const_zero, add_zero, zero_add] at this
  exact this

private theorem out_len (M : FinTM2) (L0 : List (M.Γ M.k₀)) (Lo : List (M.Γ M.k₁)) (n : ℕ)
    (e : (flip bind M.step)^[n] (some (initList M L0)) = some (haltList M Lo)) :
    Lo.length ≤ L0.length + n * maxPush M := by
  have h := total_run M n _ _ e
  rw [initList_stk, haltList_stk, total_single, total_single] at h
  exact h

/-! ### Machine 1: prependTM (computes fun x => x ++ f x from c computing f) -/

section Prepend

variable (c : TM2ComputableAux Bool Bool)

abbrev PK := c.tm.K ⊕ Bool

@[reducible] def PΓ : PK c → Type
  | .inl k => c.tm.Γ k
  | .inr _ => Bool

abbrev PΛ := c.tm.Λ ⊕ Fin 3
abbrev Pσ := c.tm.σ × Option Bool

def liftP : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → TM2.Stmt (PΓ c) (PΛ c) (Pσ c)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftP q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftP q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftP q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftP q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftP q₁) (liftP q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr 2)

def splitStmt : TM2.Stmt (PΓ c) (PΛ c) (Pσ c) :=
  .pop (.inl c.tm.k₀) (fun s o => (s.1, o.map c.inputAlphabet))
    (.branch (fun s => s.2.isSome)
      (.push (.inr false) (fun s => s.2.getD false)
        (.push (.inr true) (fun s => s.2.getD false)
          (.load (fun s => (s.1, none)) (.goto fun _ => .inr 0))))
      (.goto fun _ => .inr 1))

def restoreStmt : TM2.Stmt (PΓ c) (PΛ c) (Pσ c) :=
  .pop (.inr false) (fun s o => (s.1, o))
    (.branch (fun s => s.2.isSome)
      (.push (.inl c.tm.k₀) (fun s => c.inputAlphabet.symm (s.2.getD false))
        (.load (fun s => (s.1, none)) (.goto fun _ => .inr 1)))
      (.goto fun _ => .inl c.tm.main))

def prependStmt : TM2.Stmt (PΓ c) (PΛ c) (Pσ c) :=
  .pop (.inr true) (fun s o => (s.1, o))
    (.branch (fun s => s.2.isSome)
      (.push (.inl c.tm.k₁) (fun s => c.outputAlphabet.symm (s.2.getD false))
        (.load (fun s => (s.1, none)) (.goto fun _ => .inr 2)))
      .halt)

def prependProg : PΛ c → TM2.Stmt (PΓ c) (PΛ c) (Pσ c)
  | .inl l => liftP c (c.tm.m l)
  | .inr 0 => splitStmt c
  | .inr 1 => restoreStmt c
  | .inr 2 => prependStmt c

def prependTM : FinTM2 where
  K := PK c
  k₀ := .inl c.tm.k₀
  k₁ := .inl c.tm.k₁
  Γ := PΓ c
  Λ := PΛ c
  main := .inr 0
  σ := Pσ c
  initialState := (c.tm.initialState, none)
  Γk₀Fin := c.tm.Γk₀Fin
  m := prependProg c

def mkPStk (S : ∀ k, List (c.tm.Γ k)) (sRev sCopy : List Bool) : ∀ k : PK c, List (PΓ c k)
  | .inl k => S k
  | .inr false => sRev
  | .inr true => sCopy

private theorem updP1 [DecidableEq (PK c)] (S : ∀ k, List (c.tm.Γ k)) (sRev sCopy : List Bool)
    (k : c.tm.K) (L : List (c.tm.Γ k)) :
    Function.update (mkPStk c S sRev sCopy) (.inl k) L =
      mkPStk c (Function.update S k L) sRev sCopy := by
  funext j
  rcases j with j | b
  · by_cases h : j = k
    · subst h; exact (Function.update_self _ _ _).trans (Function.update_self j L S).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective e)) _ _).trans
        (Function.update_of_ne h _ _).symm
  · cases b <;> exact Function.update_of_ne Sum.inr_ne_inl _ _

private theorem updPRev [DecidableEq (PK c)] (S : ∀ k, List (c.tm.Γ k)) (sRev sCopy L : List Bool) :
    Function.update (mkPStk c S sRev sCopy) (.inr false) L = mkPStk c S L sCopy := by
  funext j; rcases j with j | b
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · cases b
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (by simp) _ _

private theorem updPCopy [DecidableEq (PK c)] (S : ∀ k, List (c.tm.Γ k)) (sRev sCopy L : List Bool) :
    Function.update (mkPStk c S sRev sCopy) (.inr true) L = mkPStk c S sRev L := by
  funext j; rcases j with j | b
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · cases b
    · exact Function.update_of_ne (by simp) _ _
    · exact Function.update_self _ _ _

def liftCfgP (sRev sCopy : List Bool) (d : c.tm.Cfg) : (prependTM c).Cfg :=
  ⟨match d.l with
    | some l => some (.inl l)
    | none => some (.inr 2), (d.var, none), mkPStk c d.stk sRev sCopy⟩

private theorem stepAux_liftP (sRev sCopy : List Bool) (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) :
    ∀ (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)),
      TM2.stepAux (liftP c q) (v, none) (mkPStk c S sRev sCopy) =
        liftCfgP c sRev sCopy (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih =>
    intro v S
    exact (congrArg (TM2.stepAux (liftP c q) (v, none)) (updP1 c S sRev sCopy k _)).trans (ih _ _)
  | peek k f q ih => intro v S; exact ih _ _
  | pop k f q ih =>
    intro v S
    exact (congrArg (TM2.stepAux (liftP c q) (f v (S k).head?, none))
      (updP1 c S sRev sCopy k _)).trans (ih _ _)
  | load f q ih => intro v S; simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftP, TM2.stepAux]
    cases hp : p v <;> simp only [Bool.cond_false, Bool.cond_true]
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

private theorem simP (sRev sCopy : List Bool) (d d' : c.tm.Cfg) (h : c.tm.step d = some d') :
    (prependTM c).step (liftCfgP c sRev sCopy d) = some (liftCfgP c sRev sCopy d') := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (c.tm.m l) v S) = some d' at h
    cases h
    exact congrArg some (stepAux_liftP c sRev sCopy _ v S)

private theorem phaseSplit (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k))
    (xs : List (c.tm.Γ c.tm.k₀)) : ∀ acc : List Bool,
    (flip bind (prependTM c).step)^[xs.length + 1]
      (some ⟨some (.inr 0), (i, none), mkPStk c (Function.update S c.tm.k₀ xs) acc acc⟩) =
      some ⟨some (.inr 1), (i, none), mkPStk c (Function.update S c.tm.k₀ [])
        ((xs.map c.inputAlphabet).reverseAux acc) ((xs.map c.inputAlphabet).reverseAux acc)⟩ := by
  induction xs with
  | nil =>
    intro acc
    change some (TM2.stepAux (splitStmt c) _ _) = _
    simp [splitStmt, TM2.stepAux, mkPStk, updP1] ; rfl
  | cons x xs ih =>
    intro acc
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (prependTM c).step
        (some ⟨some (.inr 0), (i, none), mkPStk c (Function.update S c.tm.k₀ (x :: xs)) acc acc⟩) =
        some ⟨some (.inr 0), (i, none), mkPStk c (Function.update S c.tm.k₀ xs)
          (c.inputAlphabet x :: acc) (c.inputAlphabet x :: acc)⟩ := by
      change some (TM2.stepAux (splitStmt c) _ _) = _
      simp [splitStmt, TM2.stepAux, mkPStk, updP1, updPRev, updPCopy] ; rfl
    rw [hs, ih]
    rfl

private theorem phaseRestore (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k))
    (sCopy : List Bool) (zs : List Bool) : ∀ ys : List (c.tm.Γ c.tm.k₀),
    (flip bind (prependTM c).step)^[zs.length + 1]
      (some ⟨some (.inr 1), (i, none), mkPStk c (Function.update S c.tm.k₀ ys) zs sCopy⟩) =
      some ⟨some (.inl c.tm.main), (i, none),
        mkPStk c (Function.update S c.tm.k₀ ((zs.map c.inputAlphabet.symm).reverseAux ys)) [] sCopy⟩ := by
  induction zs with
  | nil =>
    intro ys
    change some (TM2.stepAux (restoreStmt c) _ _) = _
    simp [restoreStmt, TM2.stepAux, mkPStk, updPRev] ; rfl
  | cons z zs ih =>
    intro ys
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (prependTM c).step
        (some ⟨some (.inr 1), (i, none), mkPStk c (Function.update S c.tm.k₀ ys) (z :: zs) sCopy⟩) =
        some ⟨some (.inr 1), (i, none),
          mkPStk c (Function.update S c.tm.k₀ (c.inputAlphabet.symm z :: ys)) zs sCopy⟩ := by
      change some (TM2.stepAux (restoreStmt c) _ _) = _
      simp [restoreStmt, TM2.stepAux, mkPStk, updP1, updPRev] ; rfl
    rw [hs, ih]
    rfl

private theorem phasePrepend (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k))
    (zs : List Bool) : ∀ ys : List (c.tm.Γ c.tm.k₁),
    (flip bind (prependTM c).step)^[zs.length + 1]
      (some ⟨some (.inr 2), (i, none), mkPStk c (Function.update S c.tm.k₁ ys) [] zs⟩) =
      some ⟨none, (i, none),
        mkPStk c (Function.update S c.tm.k₁ ((zs.map c.outputAlphabet.symm).reverseAux ys)) [] []⟩ := by
  induction zs with
  | nil =>
    intro ys
    change some (TM2.stepAux (prependStmt c) _ _) = _
    simp [prependStmt, TM2.stepAux, mkPStk, updPCopy] ; rfl
  | cons z zs ih =>
    intro ys
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (prependTM c).step
        (some ⟨some (.inr 2), (i, none), mkPStk c (Function.update S c.tm.k₁ ys) [] (z :: zs)⟩) =
        some ⟨some (.inr 2), (i, none),
          mkPStk c (Function.update S c.tm.k₁ (c.outputAlphabet.symm z :: ys)) [] zs⟩ := by
      change some (TM2.stepAux (prependStmt c) _ _) = _
      simp [prependStmt, TM2.stepAux, mkPStk, updP1, updPCopy] ; rfl
    rw [hs, ih]
    rfl

private def prepend_run (x y : List Bool) (n : ℕ)
    (e : (flip bind c.tm.step)^[n] (some (initList c.tm (x.map c.inputAlphabet.symm))) =
      some (haltList c.tm (y.map c.outputAlphabet.symm))) :
    Σ' N, N ≤ n + 3 * x.length + 3 ∧
      (flip bind (prependTM c).step)^[N] (some (initList (prependTM c) (x.map c.inputAlphabet.symm))) =
        some (haltList (prependTM c) ((x ++ y).map c.outputAlphabet.symm)) := by
  have hI : initList (prependTM c) (x.map c.inputAlphabet.symm) =
      ⟨some (.inr 0), (c.tm.initialState, none),
        mkPStk c (Function.update (fun _ => []) c.tm.k₀ (x.map c.inputAlphabet.symm)) [] []⟩ := by
    show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1; funext j; rcases j with j | b
    · by_cases h : j = c.tm.k₀
      · subst h; simp [mkPStk, prependTM]; rfl
      · simp [mkPStk, prependTM, h]
    · cases b <;> simp [mkPStk, prependTM]
  have s1 := phaseSplit c c.tm.initialState (fun _ => []) (x.map c.inputAlphabet.symm) []
  have hx1 : ((x.map c.inputAlphabet.symm).map c.inputAlphabet).reverseAux [] = x.reverse := by
    simp [List.reverseAux_eq, List.map_map, Function.comp_def]
  rw [hx1] at s1
  have s2 := phaseRestore c c.tm.initialState (fun _ => []) x.reverse x.reverse []
  have hx2 : (x.reverse.map c.inputAlphabet.symm).reverseAux [] = x.map c.inputAlphabet.symm := by
    simp [List.reverseAux_eq, List.map_reverse]
  rw [hx2] at s2
  have hMid : (⟨some (.inl c.tm.main), (c.tm.initialState, none),
      mkPStk c (Function.update (fun _ => []) c.tm.k₀ (x.map c.inputAlphabet.symm)) [] x.reverse⟩ : (prependTM c).Cfg) =
      liftCfgP c [] x.reverse (initList c.tm (x.map c.inputAlphabet.symm)) := by
    unfold liftCfgP; rw [initList_stk]; rfl
  rw [hMid] at s2
  have s3 := iter_sim _ _ _ (simP c [] x.reverse) n _ _ e
  have hH3 : liftCfgP c [] x.reverse (haltList c.tm (y.map c.outputAlphabet.symm)) =
      ⟨some (.inr 2), (c.tm.initialState, none),
        mkPStk c (Function.update (fun _ => []) c.tm.k₁ (y.map c.outputAlphabet.symm)) [] x.reverse⟩ := by
    unfold liftCfgP; rw [haltList_stk]; rfl
  rw [hH3] at s3
  have s4 := phasePrepend c c.tm.initialState (fun _ => []) x.reverse (y.map c.outputAlphabet.symm)
  have hxy : (x.reverse.map c.outputAlphabet.symm).reverseAux (y.map c.outputAlphabet.symm) =
      (x ++ y).map c.outputAlphabet.symm := by
    simp [List.reverseAux_eq, List.map_reverse, List.map_append]
  rw [hxy] at s4
  have hF : (⟨none, (c.tm.initialState, none),
      mkPStk c (Function.update (fun _ => []) c.tm.k₁ ((x ++ y).map c.outputAlphabet.symm)) [] []⟩ : (prependTM c).Cfg) =
      haltList (prependTM c) ((x ++ y).map c.outputAlphabet.symm) := by
    show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1; funext j; rcases j with j | b
    · by_cases h : j = c.tm.k₁
      · subst h; simp [mkPStk, prependTM]; rfl
      · simp [mkPStk, prependTM, h]
    · cases b <;> simp [mkPStk, prependTM]
  rw [hF] at s4
  have h12 := iter_trans _ s1 s2
  have h123 := iter_trans _ h12 s3
  have h1234 := iter_trans _ h123 s4
  rw [← hI] at h1234
  refine ⟨_, ?_, h1234⟩
  simp only [List.length_map, List.length_reverse]
  omega

end Prepend

/-! ### Machine 2: compTM (vETM sequential composition brick) -/

section Comp

variable (c₁ c₂ : TM2ComputableAux Bool Bool)

abbrev CK := c₁.tm.K ⊕ (c₂.tm.K ⊕ Unit)

@[reducible] def CΓ : CK c₁ c₂ → Type
  | .inl k => c₁.tm.Γ k
  | .inr (.inl k) => c₂.tm.Γ k
  | .inr (.inr _) => Bool

abbrev CΛ := c₁.tm.Λ ⊕ (c₂.tm.Λ ⊕ Bool)
abbrev Cσ := c₁.tm.σ × c₂.tm.σ × Option Bool

def lift₁ : TM2.Stmt c₁.tm.Γ c₁.tm.Λ c₁.tm.σ → TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (lift₁ q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (lift₁ q₁) (lift₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (.inr false))

def lift₂ : TM2.Stmt c₂.tm.Γ c₂.tm.Λ c₂.tm.σ → TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (lift₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (lift₂ q)
  | .branch p q₁ q₂ => .branch (fun s => p s.2.1) (lift₂ q₁) (lift₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

def copyA : TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂) :=
  .pop (.inl c₁.tm.k₁) (fun s o => (s.1, s.2.1, o.map c₁.outputAlphabet))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inr ())) (fun s => s.2.2.getD false)
        (.load (fun s => (s.1, s.2.1, none)) (.goto fun _ => .inr (.inr false))))
      (.goto fun _ => .inr (.inr true)))

def copyB : TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂) :=
  .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inl c₂.tm.k₀)) (fun s => c₂.inputAlphabet.symm (s.2.2.getD false))
        (.load (fun s => (s.1, s.2.1, none)) (.goto fun _ => .inr (.inr true))))
      (.goto fun _ => .inr (.inl c₂.tm.main)))

def compProg : CΛ c₁ c₂ → TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂)
  | .inl l => lift₁ c₁ c₂ (c₁.tm.m l)
  | .inr (.inl l) => lift₂ c₁ c₂ (c₂.tm.m l)
  | .inr (.inr false) => copyA c₁ c₂
  | .inr (.inr true) => copyB c₁ c₂

def compTM : FinTM2 where
  K := CK c₁ c₂
  k₀ := .inl c₁.tm.k₀
  k₁ := .inr (.inl c₂.tm.k₁)
  Γ := CΓ c₁ c₂
  Λ := CΛ c₁ c₂
  main := .inl c₁.tm.main
  σ := Cσ c₁ c₂
  initialState := (c₁.tm.initialState, c₂.tm.initialState, none)
  Γk₀Fin := c₁.tm.Γk₀Fin
  m := compProg c₁ c₂

def mkStk (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool) :
    ∀ k : CK c₁ c₂, List (CΓ c₁ c₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => x

private theorem upd1 [DecidableEq (CK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool) (k : c₁.tm.K) (L : List (c₁.tm.Γ k)) :
    Function.update (mkStk c₁ c₂ S₁ S₂ x) (.inl k) L = mkStk c₁ c₂ (Function.update S₁ k L) S₂ x := by
  funext j; rcases j with j | j | j
  · by_cases h : j = k
    · subst h; exact (Function.update_self _ _ _).trans (Function.update_self j L S₁).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective e)) _ _).trans
        (Function.update_of_ne h _ _).symm
  · exact Function.update_of_ne Sum.inr_ne_inl _ _
  · exact Function.update_of_ne Sum.inr_ne_inl _ _

private theorem upd2 [DecidableEq (CK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool) (k : c₂.tm.K) (L : List (c₂.tm.Γ k)) :
    Function.update (mkStk c₁ c₂ S₁ S₂ x) (.inr (.inl k)) L = mkStk c₁ c₂ S₁ (Function.update S₂ k L) x := by
  funext j; rcases j with j | j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · by_cases h : j = k
    · subst h; exact (Function.update_self _ _ _).trans (Function.update_self j L S₂).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective (Sum.inr_injective e))) _ _).trans
        (Function.update_of_ne h _ _).symm
  · exact Function.update_of_ne (fun e => Sum.inr_ne_inl (Sum.inr_injective e)) _ _

private theorem upd3 [DecidableEq (CK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (x L : List Bool) :
    Function.update (mkStk c₁ c₂ S₁ S₂ x) (.inr (.inr ())) L = mkStk c₁ c₂ S₁ S₂ L := by
  funext j; rcases j with j | j | j <;> simp [mkStk]

def liftCfg₁ (r : c₂.tm.σ × Option Bool) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool)
    (c : c₁.tm.Cfg) : (compTM c₁ c₂).Cfg :=
  ⟨match c.l with | some l => some (.inl l) | none => some (.inr (.inr false)),
    (c.var, r), mkStk c₁ c₂ c.stk S₂ x⟩

private theorem stepAux_lift₁ (r : c₂.tm.σ × Option Bool) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool)
    (q : TM2.Stmt c₁.tm.Γ c₁.tm.Λ c₁.tm.σ) : ∀ (v : c₁.tm.σ) (S₁ : ∀ k, List (c₁.tm.Γ k)),
      TM2.stepAux (lift₁ c₁ c₂ q) (v, r) (mkStk c₁ c₂ S₁ S₂ x) =
        liftCfg₁ c₁ c₂ r S₂ x (TM2.stepAux q v S₁) := by
  induction q with
  | push k f q ih => intro v S₁; exact (congrArg (TM2.stepAux (lift₁ c₁ c₂ q) (v, r)) (upd1 c₁ c₂ S₁ S₂ x k _)).trans (ih _ _)
  | peek k f q ih => intro v S₁; exact ih _ _
  | pop k f q ih => intro v S₁; exact (congrArg (TM2.stepAux (lift₁ c₁ c₂ q) (f v (S₁ k).head?, r)) (upd1 c₁ c₂ S₁ S₂ x k _)).trans (ih _ _)
  | load f q ih => intro v S₁; simp only [lift₁, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S₁; simp only [lift₁, TM2.stepAux]; cases hp : p v <;> simp only [Bool.cond_false, Bool.cond_true]
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S₁; rfl
  | halt => intro v S₁; rfl

private theorem sim₁ (r : c₂.tm.σ × Option Bool) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool)
    (c c' : c₁.tm.Cfg) (h : c₁.tm.step c = some c') :
    (compTM c₁ c₂).step (liftCfg₁ c₁ c₂ r S₂ x c) = some (liftCfg₁ c₁ c₂ r S₂ x c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l => change some (TM2.stepAux (c₁.tm.m l) v S) = some c' at h; cases h; exact congrArg some (stepAux_lift₁ c₁ c₂ r S₂ x _ v S)

def liftCfg₂ (v₁ : c₁.tm.σ) (o : Option Bool) (S₁ : ∀ k, List (c₁.tm.Γ k)) (x : List Bool)
    (c : c₂.tm.Cfg) : (compTM c₁ c₂).Cfg :=
  ⟨c.l.map (fun l => .inr (.inl l)), (v₁, c.var, o), mkStk c₁ c₂ S₁ c.stk x⟩

private theorem stepAux_lift₂ (v₁ : c₁.tm.σ) (o : Option Bool) (S₁ : ∀ k, List (c₁.tm.Γ k)) (x : List Bool)
    (q : TM2.Stmt c₂.tm.Γ c₂.tm.Λ c₂.tm.σ) : ∀ (v : c₂.tm.σ) (S₂ : ∀ k, List (c₂.tm.Γ k)),
      TM2.stepAux (lift₂ c₁ c₂ q) (v₁, v, o) (mkStk c₁ c₂ S₁ S₂ x) =
        liftCfg₂ c₁ c₂ v₁ o S₁ x (TM2.stepAux q v S₂) := by
  induction q with
  | push k f q ih => intro v S₂; exact (congrArg (TM2.stepAux (lift₂ c₁ c₂ q) (v₁, v, o)) (upd2 c₁ c₂ S₁ S₂ x k _)).trans (ih _ _)
  | peek k f q ih => intro v S₂; exact ih _ _
  | pop k f q ih => intro v S₂; exact (congrArg (TM2.stepAux (lift₂ c₁ c₂ q) (v₁, f v (S₂ k).head?, o)) (upd2 c₁ c₂ S₁ S₂ x k _)).trans (ih _ _)
  | load f q ih => intro v S₂; simp only [lift₂, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S₂; simp only [lift₂, TM2.stepAux]; cases hp : p v <;> simp only [Bool.cond_false, Bool.cond_true]
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S₂; rfl
  | halt => intro v S₂; rfl

private theorem sim₂ (v₁ : c₁.tm.σ) (o : Option Bool) (S₁ : ∀ k, List (c₁.tm.Γ k)) (x : List Bool)
    (c c' : c₂.tm.Cfg) (h : c₂.tm.step c = some c') :
    (compTM c₁ c₂).step (liftCfg₂ c₁ c₂ v₁ o S₁ x c) = some (liftCfg₂ c₁ c₂ v₁ o S₁ x c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l => change some (TM2.stepAux (c₂.tm.m l) v S) = some c' at h; cases h; exact congrArg some (stepAux_lift₂ c₁ c₂ v₁ o S₁ x _ v S)

private theorem phaseA (i₁ : c₁.tm.σ) (i₂ : c₂.tm.σ) (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (xs : List (c₁.tm.Γ c₁.tm.k₁)) : ∀ acc : List Bool,
    (flip bind (compTM c₁ c₂).step)^[xs.length + 1]
      (some ⟨some (.inr (.inr false)), (i₁, i₂, none),
        mkStk c₁ c₂ (Function.update S₁ c₁.tm.k₁ xs) S₂ acc⟩) =
      some ⟨some (.inr (.inr true)), (i₁, i₂, none),
        mkStk c₁ c₂ (Function.update S₁ c₁.tm.k₁ []) S₂ ((xs.map c₁.outputAlphabet).reverseAux acc)⟩ := by
  induction xs with
  | nil =>
    intro acc; change some (TM2.stepAux (copyA c₁ c₂) _ _) = _
    simp [copyA, TM2.stepAux, mkStk, upd1] ; rfl
  | cons x xs ih =>
    intro acc; rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (compTM c₁ c₂).step (some ⟨some (.inr (.inr false)), (i₁, i₂, none),
        mkStk c₁ c₂ (Function.update S₁ c₁.tm.k₁ (x :: xs)) S₂ acc⟩) =
        some ⟨some (.inr (.inr false)), (i₁, i₂, none),
          mkStk c₁ c₂ (Function.update S₁ c₁.tm.k₁ xs) S₂ (c₁.outputAlphabet x :: acc)⟩ := by
      change some (TM2.stepAux (copyA c₁ c₂) _ _) = _
      simp [copyA, TM2.stepAux, mkStk, upd1, upd3] ; rfl
    rw [hs, ih]; rfl

private theorem phaseB (i₁ : c₁.tm.σ) (i₂ : c₂.tm.σ) (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (zs : List Bool) : ∀ ys : List (c₂.tm.Γ c₂.tm.k₀),
    (flip bind (compTM c₁ c₂).step)^[zs.length + 1]
      (some ⟨some (.inr (.inr true)), (i₁, i₂, none),
        mkStk c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ ys) zs⟩) =
      some ⟨some (.inr (.inl c₂.tm.main)), (i₁, i₂, none),
        mkStk c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ ((zs.map c₂.inputAlphabet.symm).reverseAux ys)) []⟩ := by
  induction zs with
  | nil =>
    intro ys; change some (TM2.stepAux (copyB c₁ c₂) _ _) = _
    simp [copyB, TM2.stepAux, mkStk, upd3] ; rfl
  | cons z zs ih =>
    intro ys; rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (compTM c₁ c₂).step (some ⟨some (.inr (.inr true)), (i₁, i₂, none),
        mkStk c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ ys) (z :: zs)⟩) =
        some ⟨some (.inr (.inr true)), (i₁, i₂, none),
          mkStk c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ (c₂.inputAlphabet.symm z :: ys)) zs⟩ := by
      change some (TM2.stepAux (copyB c₁ c₂) _ _) = _
      simp [copyB, TM2.stepAux, mkStk, upd2, upd3] ; rfl
    rw [hs, ih]; rfl

private def comp_run (L0 : List (c₁.tm.Γ c₁.tm.k₀)) (B : List Bool) (Lo : List (c₂.tm.Γ c₂.tm.k₁))
    (n₁ n₂ : ℕ)
    (e₁ : (flip bind c₁.tm.step)^[n₁] (some (initList c₁.tm L0)) =
      some (haltList c₁.tm (B.map c₁.outputAlphabet.symm)))
    (e₂ : (flip bind c₂.tm.step)^[n₂] (some (initList c₂.tm (B.map c₂.inputAlphabet.symm))) =
      some (haltList c₂.tm Lo)) :
    Σ' N, N ≤ n₂ + 2 * B.length + 2 + n₁ ∧
      (flip bind (compTM c₁ c₂).step)^[N] (some (initList (compTM c₁ c₂) L0)) =
        some (haltList (compTM c₁ c₂) Lo) := by
  have hI : initList (compTM c₁ c₂) L0 =
      liftCfg₁ c₁ c₂ (c₂.tm.initialState, none) (fun _ => []) [] (initList c₁.tm L0) := by
    show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1; funext j; rcases j with j | j | j
    · by_cases h : j = c₁.tm.k₀
      · subst h; simp [initList, mkStk, compTM]; congr 1
      · have h' : Sum.inl j ≠ (Sum.inl c₁.tm.k₀ : CK c₁ c₂) := fun e => h (Sum.inl_injective e)
        simp [initList, mkStk, compTM, h, h']
    · have h' : (Sum.inr (Sum.inl j) : CK c₁ c₂) ≠ Sum.inl c₁.tm.k₀ := Sum.inr_ne_inl
      simp [mkStk, compTM, h']
    · have h' : (Sum.inr (Sum.inr j) : CK c₁ c₂) ≠ Sum.inl c₁.tm.k₀ := Sum.inr_ne_inl
      simp [mkStk, compTM, h']
  have s1 := iter_sim _ _ _ (sim₁ c₁ c₂ (c₂.tm.initialState, none) (fun _ => []) []) n₁ _ _ e₁
  have hH : liftCfg₁ c₁ c₂ (c₂.tm.initialState, none) (fun _ => []) []
      (haltList c₁.tm (B.map c₁.outputAlphabet.symm)) =
      ⟨some (.inr (.inr false)), (c₁.tm.initialState, c₂.tm.initialState, none),
        mkStk c₁ c₂ (Function.update (fun _ => []) c₁.tm.k₁ (B.map c₁.outputAlphabet.symm))
          (fun _ => []) []⟩ := by
    unfold liftCfg₁; rw [haltList_stk]; rfl
  rw [hH] at s1
  have s2 := phaseA c₁ c₂ c₁.tm.initialState c₂.tm.initialState (fun _ => []) (fun _ => [])
    (B.map c₁.outputAlphabet.symm) []
  have hB : ((B.map c₁.outputAlphabet.symm).map c₁.outputAlphabet).reverseAux [] = B.reverse := by
    simp [List.reverseAux_eq, List.map_map, Function.comp_def]
  rw [hB] at s2
  have s3 := phaseB c₁ c₂ c₁.tm.initialState c₂.tm.initialState
    (Function.update (fun _ => []) c₁.tm.k₁ []) (fun _ => []) B.reverse []
  have e2 : Function.update (fun j => ([] : List (c₂.tm.Γ j))) c₂.tm.k₀ [] = fun _ => [] := by
    funext j; simp
  rw [e2] at s3
  have hB2 : (B.reverse.map c₂.inputAlphabet.symm).reverseAux [] = B.map c₂.inputAlphabet.symm := by
    simp [List.reverseAux_eq, List.map_reverse]
  rw [hB2] at s3
  have s4 := iter_sim _ _ _ (sim₂ c₁ c₂ c₁.tm.initialState none (Function.update (fun _ => []) c₁.tm.k₁ []) []) n₂ _ _ e₂
  have hS4 : liftCfg₂ c₁ c₂ c₁.tm.initialState none (Function.update (fun _ => []) c₁.tm.k₁ []) []
      (initList c₂.tm (B.map c₂.inputAlphabet.symm)) =
      ⟨some (.inr (.inl c₂.tm.main)), (c₁.tm.initialState, c₂.tm.initialState, none),
        mkStk c₁ c₂ (Function.update (fun _ => []) c₁.tm.k₁ [])
          (Function.update (fun _ => []) c₂.tm.k₀ (B.map c₂.inputAlphabet.symm)) []⟩ := by
    unfold liftCfg₂; rw [initList_stk]; rfl
  have hF : liftCfg₂ c₁ c₂ c₁.tm.initialState none (Function.update (fun _ => []) c₁.tm.k₁ []) []
      (haltList c₂.tm Lo) = haltList (compTM c₁ c₂) Lo := by
    show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1; funext j; rcases j with j | j | j
    · simp [mkStk, compTM]
    · by_cases h : j = c₂.tm.k₁
      · subst h; simp [haltList, mkStk, compTM]; congr 1
      · have h' : (Sum.inr (Sum.inl j) : CK c₁ c₂) ≠ Sum.inr (Sum.inl c₂.tm.k₁) :=
          fun e => h (Sum.inl_injective (Sum.inr_injective e))
        simp [haltList, mkStk, compTM, h, h']
    · simp [mkStk, compTM]
  rw [hS4, hF] at s4
  refine ⟨_, ?_, hI ▸ iter_trans _ (iter_trans _ (iter_trans _ s1 s2) s3) s4⟩
  simp only [List.length_map, List.length_reverse]
  omega

end Comp

/-! ### Polynomial budget arithmetic and main theorem -/

private theorem poly_eval_le (p : Polynomial ℕ) : ∃ c k : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c₁, k₁, h₁⟩ := hp
    obtain ⟨c₂, k₂, h₂⟩ := hq
    refine ⟨c₁ + c₂, max k₁ k₂, fun n => ?_⟩
    have e₁ : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have e₂ : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    rw [Polynomial.eval_add]
    calc p.eval n + q.eval n ≤ c₁ * (n + 1) ^ k₁ + c₂ * (n + 1) ^ k₂ :=
          Nat.add_le_add (h₁ n) (h₂ n)
      _ ≤ c₁ * (n + 1) ^ max k₁ k₂ + c₂ * (n + 1) ^ max k₁ k₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left _ e₁) (Nat.mul_le_mul_left _ e₂)
      _ = (c₁ + c₂) * (n + 1) ^ max k₁ k₂ := by ring
  | monomial i a =>
    refine ⟨a, i, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) i)

theorem tm2_prepend_comp (f g : List Bool → List Bool)
    (hf : Nonempty (TM2ComputableInPolyTime id id f))
    (hg : Nonempty (TM2ComputableInPolyTime id id g)) :
    Nonempty (TM2ComputableInPolyTime id id (fun x => g (x ++ f x))) := by
  obtain ⟨c₁⟩ := hf
  obtain ⟨c₂⟩ := hg
  let a₁ : TM2ComputableAux Bool Bool :=
    ⟨prependTM c₁.toTM2ComputableAux, c₁.inputAlphabet, c₁.outputAlphabet⟩
  let a₂ : TM2ComputableAux Bool Bool := c₂.toTM2ComputableAux
  obtain ⟨C₁, K₁, hP₁⟩ := poly_eval_le c₁.time
  obtain ⟨C₂, K₂, hP₂⟩ := poly_eval_le c₂.time
  let M := maxPush c₁.tm
  let D := 2 + C₁ * M + 1
  let P : Polynomial ℕ :=
    Polynomial.C C₂ * (Polynomial.C D * (Polynomial.X + 1) ^ (K₁ + 1)) ^ K₂ +
    Polynomial.C (2 * M + 1) * c₁.time + Polynomial.C 7 * Polynomial.X + Polynomial.C 5
  refine ⟨{
    toTM2ComputableAux := ⟨compTM a₁ a₂, a₁.inputAlphabet, a₂.outputAlphabet⟩
    time := P
    outputsFun := fun x => by
      obtain ⟨⟨n₁, e₁⟩, b₁⟩ := c₁.outputsFun x
      obtain ⟨⟨n₂, e₂⟩, b₂⟩ := c₂.outputsFun (x ++ f x)
      change n₁ ≤ c₁.time.eval x.length at b₁
      change n₂ ≤ c₂.time.eval (x ++ f x).length at b₂
      have hfl := out_len c₁.tm _ _ n₁ e₁
      simp only [List.length_map] at hfl
      obtain ⟨N₁, hN₁, hrun₁⟩ := prepend_run c₁.toTM2ComputableAux x (f x) n₁ e₁
      obtain ⟨N, hN, hrun⟩ := comp_run a₁ a₂ (x.map c₁.inputAlphabet.symm) (x ++ f x)
        ((g (x ++ f x)).map c₂.outputAlphabet.symm) N₁ n₂ hrun₁ e₂
      refine ⟨⟨N, hrun⟩, ?_⟩
      change N ≤ P.eval x.length
      have hfx : (f x).length ≤ x.length + c₁.time.eval x.length * M := by
        simp only [id_eq] at *
        dsimp only [M] at *
        have : n₁ * M ≤ c₁.time.eval x.length * M := Nat.mul_le_mul_right M b₁
        dsimp only [M] at *
        omega
      have hpow1 : 1 ≤ (x.length + 1) ^ K₁ := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow2 : (x.length + 1) ^ K₁ ≤ (x.length + 1) ^ (K₁ + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
      have hxle : x.length + 1 ≤ (x.length + 1) ^ (K₁ + 1) := by
        calc x.length + 1 = (x.length + 1) ^ 1 := (pow_one _).symm
          _ ≤ (x.length + 1) ^ (K₁ + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le _))
      have hlen : (x ++ f x).length + 1 ≤ D * (x.length + 1) ^ (K₁ + 1) := by
        rw [List.length_append]
        have ht1 := hP₁ x.length
        have hm1 : c₁.time.eval x.length * M ≤ C₁ * M * (x.length + 1) ^ (K₁ + 1) := by
          calc c₁.time.eval x.length * M ≤ (C₁ * (x.length + 1) ^ K₁) * M := Nat.mul_le_mul_right M ht1
            _ = C₁ * M * (x.length + 1) ^ K₁ := by ring
            _ ≤ C₁ * M * (x.length + 1) ^ (K₁ + 1) := Nat.mul_le_mul_left _ hpow2
        dsimp only [D]
        nlinarith
      have hn₂ : n₂ ≤ C₂ * (D * (x.length + 1) ^ (K₁ + 1)) ^ K₂ :=
        b₂.trans ((hP₂ _).trans (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left hlen K₂)))
      have hPev : P.eval x.length =
          C₂ * (D * (x.length + 1) ^ (K₁ + 1)) ^ K₂ +
          (2 * M + 1) * c₁.time.eval x.length + 7 * x.length + 5 := by
        simp [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hPev]
      rw [List.length_append] at hN
      nlinarith
  }⟩

end PrependComp

theorem t_4d265cafb195 :
    ∀ f g : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id f) →
      Nonempty (Turing.TM2ComputableInPolyTime id id g) →
      Nonempty (Turing.TM2ComputableInPolyTime id id (fun x => g (x ++ f x))) := by
  intro f g hf hg
  exact PrependComp.tm2_prepend_comp f g hf hg

#print axioms t_4d265cafb195

import Mathlib

namespace PEqualNP.ProofComplexity.Frege
end PEqualNP.ProofComplexity.Frege

/-!
# DMP / PDL Verbose IM Frame (4b30928b10a6 — Universal Degree-6 PC Impossibility for 5-Coloring)

- **COUNT:** 22 canonical ordered reduction shapes of degree ≤ 6 (6 of degree ≤ 5, 16 of degree 6) over arbitrary vertex count n and arbitrary modulus M = q + 2 ≥ 2; 34 universal shift-commutation cases on ≤ 4 ordered variables (Fin 4).
- **WHY-LINKS:**
  1. Every monomial m : List Nat of length n maps to its strictly sorted sparse representation toSparse m : List (Nat × Nat) preserving degree and converting polyShift b into insertVar b.
  2. Define the support-preserving, order-equivariant Z-linear normal-form operator redSparse : SparseMon → List (SparseMon × Int) via the 22-shape ruleTable (unit ±1 pivots over Z, valid over every modulus M = q + 2 ≥ 2, including characteristic 2).
  3. redSparse vanishes identically on vertPoly u = x_u^5 - 1 (mod M) and on edgePoly u v = ∑_{k=0}^4 x_u^k x_v^{4-k} for every u ≠ v (guaranteed by looplessness adj u u = false).
  4. Order-equivariance reduces the universal shift-commutation identity R(x_b · m) = R(x_b · R(m)) for all deg(m) ≤ 5 and all b < n to 34 finite ground identities on ≤ 4 ordered variables (verified by kernel decide).
  5. By induction on steps, every derived line p has all monomials of length n and satisfies (M : Int) ∣ evalR p t for every target t. In particular, p cannot have polyCoeff p mon = if mon = zeroMon then 1 % M else 0, since that forces (M : Int) ∣ evalR p [] - 1, contradicting M = q + 2 ≥ 2.
- **TICKS:** 22-rule Z-integral ordered syzygy map + 34-case kernel decide + linear induction on steps; 0 sorry, no native_decide, standard axioms only.
- **BREAK:** A naive scalar functional Φ : Mon_{≤6} → Z fails to be inductive under polyShift when degree-6 linear combinations cancel to degree ≤ 5; lifting to the normal-form operator redSparse with R(x_b · m) = R(x_b · R(m)) closes cancellation at every step and works uniformly over Z for all M ≥ 2.
- **BRICK:** PC5ColDeg6 (standalone, zero rest imports, defs: none).
-/

namespace PC5ColDeg6

abbrev SparseMon := List (Nat × Nat)
abbrev SparsePoly := List (SparseMon × Int)

def ruleTable : List Nat → Option (List (List (Nat × Nat) × Int))
  | [1, 3] => some [([(0, 2), (1, 2)], -1), ([(0, 3), (1, 1)], -1), ([(0, 4)], -1), ([(1, 4)], -1)]
  | [1, 1, 3] => some [([], 1), ([(0, 2), (1, 1), (2, 2)], -1), ([(0, 3), (1, 1), (2, 1)], -1), ([(0, 4), (1, 1)], -1), ([(1, 2), (2, 3)], 1), ([(1, 3), (2, 2)], 1), ([(1, 4), (2, 1)], 1)]
  | [1, 2, 2] => some [([], 1), ([(0, 2), (1, 1), (2, 2)], 1), ([(0, 2), (1, 2), (2, 1)], 1), ([(0, 2), (1, 3)], 1), ([(0, 2), (2, 3)], 1), ([(0, 3), (1, 1), (2, 1)], 2), ([(0, 3), (1, 2)], 1), ([(0, 3), (2, 2)], 1), ([(0, 4), (1, 1)], 2), ([(0, 4), (2, 1)], 2), ([(1, 2), (2, 3)], -1), ([(1, 3), (2, 2)], -1)]
  | [1, 3, 1] => some [([(0, 2), (1, 2), (2, 1)], -1), ([(0, 3), (1, 1), (2, 1)], -1), ([(0, 4), (2, 1)], -1), ([(1, 4), (2, 1)], -1)]
  | [1, 4] => some [([], -1), ([(0, 2), (1, 3)], -1), ([(0, 3), (1, 2)], -1), ([(0, 4), (1, 1)], -1)]
  | [5] => some [([], 1)]
  | [1, 1, 1, 3] => some [([(0, 2), (1, 1), (2, 1), (3, 2)], -1), ([(0, 3), (1, 1), (2, 1), (3, 1)], -1), ([(0, 4), (1, 1), (2, 1)], -1), ([(1, 1)], 3), ([(1, 2), (2, 3), (3, 1)], -1), ([(1, 3), (2, 1), (3, 2)], 3), ([(1, 3), (2, 2), (3, 1)], 2), ([(1, 3), (2, 3)], 2), ([(1, 3), (3, 3)], 2), ([(1, 4), (2, 1), (3, 1)], 3), ([(1, 4), (2, 2)], 3), ([(1, 4), (3, 2)], 3), ([(2, 1)], 3), ([(2, 3), (3, 3)], -1), ([(3, 1)], 2)]
  | [1, 1, 2, 2] => some [([(0, 1)], 6), ([(0, 2), (1, 1), (2, 1), (3, 2)], 1), ([(0, 2), (1, 1), (2, 2), (3, 1)], 1), ([(0, 2), (1, 3), (2, 1)], -1), ([(0, 2), (1, 3), (3, 1)], -1), ([(0, 3), (1, 1), (2, 1), (3, 1)], 2), ([(0, 3), (1, 1), (2, 2)], 3), ([(0, 3), (1, 1), (3, 2)], 3), ([(0, 3), (1, 2), (2, 1)], 2), ([(0, 3), (1, 2), (3, 1)], 2), ([(0, 3), (1, 3)], 4), ([(0, 3), (2, 3)], 2), ([(0, 3), (3, 3)], 2), ([(0, 4), (1, 1), (2, 1)], 4), ([(0, 4), (1, 1), (3, 1)], 4), ([(0, 4), (1, 2)], 6), ([(0, 4), (2, 2)], 3), ([(0, 4), (3, 2)], 3), ([(1, 1)], 3), ([(1, 3), (2, 1), (3, 2)], -3), ([(1, 3), (2, 2), (3, 1)], -3), ([(1, 3), (2, 3)], -3), ([(1, 3), (3, 3)], -3), ([(1, 4), (2, 1), (3, 1)], -4), ([(1, 4), (2, 2)], -3), ([(1, 4), (3, 2)], -3), ([(2, 1)], -1), ([(2, 3), (3, 3)], 1), ([(3, 1)], -1)]
  | [1, 1, 3, 1] => some [([(0, 2), (1, 1), (2, 2), (3, 1)], -1), ([(0, 3), (1, 1), (2, 1), (3, 1)], -1), ([(0, 4), (1, 1), (3, 1)], -1), ([(1, 2), (2, 3), (3, 1)], 1), ([(1, 3), (2, 2), (3, 1)], 1), ([(1, 4), (2, 1), (3, 1)], 1), ([(3, 1)], 1)]
  | [1, 1, 4] => some [([(0, 1)], -3), ([(0, 2), (1, 3), (2, 1)], 1), ([(0, 3), (1, 1), (2, 2)], -3), ([(0, 3), (1, 2), (2, 1)], -2), ([(0, 3), (1, 3)], -2), ([(0, 3), (2, 3)], -2), ([(0, 4), (1, 1), (2, 1)], -3), ([(0, 4), (1, 2)], -3), ([(0, 4), (2, 2)], -3), ([(1, 1)], -3), ([(1, 3), (2, 3)], 1), ([(2, 1)], -2)]
  | [1, 2, 1, 2] => some [([(0, 1)], 3), ([(0, 2), (1, 1), (2, 1), (3, 2)], 1), ([(0, 2), (1, 2), (2, 1), (3, 1)], 1), ([(0, 2), (1, 3), (2, 1)], 1), ([(0, 2), (2, 3), (3, 1)], -1), ([(0, 3), (1, 1), (2, 1), (3, 1)], 2), ([(0, 3), (1, 2), (2, 1)], 1), ([(0, 3), (2, 1), (3, 2)], 3), ([(0, 3), (2, 2), (3, 1)], 2), ([(0, 3), (2, 3)], 2), ([(0, 3), (3, 3)], 2), ([(0, 4), (1, 1), (2, 1)], 2), ([(0, 4), (2, 1), (3, 1)], 4), ([(0, 4), (2, 2)], 3), ([(0, 4), (3, 2)], 3), ([(1, 1)], -3), ([(1, 2), (2, 3), (3, 1)], 1), ([(1, 3), (2, 1), (3, 2)], -3), ([(1, 3), (2, 2), (3, 1)], -2), ([(1, 3), (2, 3)], -2), ([(1, 3), (3, 3)], -2), ([(1, 4), (2, 1), (3, 1)], -2), ([(1, 4), (2, 2)], -3), ([(1, 4), (3, 2)], -3), ([(2, 1)], 1)]
  | [1, 2, 2, 1] => some [([(0, 2), (1, 1), (2, 2), (3, 1)], 1), ([(0, 2), (1, 2), (2, 1), (3, 1)], 1), ([(0, 2), (1, 3), (3, 1)], 1), ([(0, 2), (2, 3), (3, 1)], 1), ([(0, 3), (1, 1), (2, 1), (3, 1)], 2), ([(0, 3), (1, 2), (3, 1)], 1), ([(0, 3), (2, 2), (3, 1)], 1), ([(0, 4), (1, 1), (3, 1)], 2), ([(0, 4), (2, 1), (3, 1)], 2), ([(1, 2), (2, 3), (3, 1)], -1), ([(1, 3), (2, 2), (3, 1)], -1), ([(3, 1)], 1)]
  | [1, 2, 3] => some [([(0, 1)], 1), ([(0, 3), (1, 1), (2, 2)], 2), ([(0, 3), (1, 2), (2, 1)], 1), ([(0, 3), (1, 3)], 1), ([(0, 3), (2, 3)], 1), ([(0, 4), (1, 1), (2, 1)], 2), ([(0, 4), (1, 2)], 1), ([(0, 4), (2, 2)], 2), ([(1, 1)], 2), ([(1, 4), (2, 2)], 1), ([(2, 1)], 2)]
  | [1, 3, 1, 1] => some [([(0, 2), (1, 2), (2, 1), (3, 1)], -1), ([(0, 3), (1, 1), (2, 1), (3, 1)], -1), ([(0, 4), (2, 1), (3, 1)], -1), ([(1, 4), (2, 1), (3, 1)], -1)]
  | [1, 3, 2] => some [([(0, 1)], 1), ([(0, 3), (1, 1), (2, 2)], 1), ([(0, 3), (1, 2), (2, 1)], 2), ([(0, 3), (1, 3)], 1), ([(0, 3), (2, 3)], 1), ([(0, 4), (1, 1), (2, 1)], 2), ([(0, 4), (1, 2)], 2), ([(0, 4), (2, 2)], 1), ([(1, 1)], 1), ([(1, 3), (2, 3)], -1), ([(1, 4), (2, 2)], -1), ([(2, 1)], 1)]
  | [1, 4, 1] => some [([(0, 2), (1, 3), (2, 1)], -1), ([(0, 3), (1, 2), (2, 1)], -1), ([(0, 4), (1, 1), (2, 1)], -1), ([(2, 1)], -1)]
  | [1, 5] => some [([(0, 1)], 1)]
  | [2, 1, 3] => some [([(0, 1)], 3), ([(0, 2), (1, 3), (2, 1)], -1), ([(0, 3), (1, 1), (2, 2)], 2), ([(0, 3), (1, 2), (2, 1)], 2), ([(0, 3), (1, 3)], 2), ([(0, 3), (2, 3)], 2), ([(0, 4), (1, 1), (2, 1)], 2), ([(0, 4), (1, 2)], 3), ([(0, 4), (2, 2)], 3), ([(1, 1)], 2), ([(1, 3), (2, 3)], -1), ([(2, 1)], 2)]
  | [2, 2, 2] => some [([(0, 1)], -1), ([(0, 3), (1, 1), (2, 2)], -2), ([(0, 3), (1, 2), (2, 1)], -2), ([(0, 3), (1, 3)], -1), ([(0, 3), (2, 3)], -1), ([(0, 4), (1, 1), (2, 1)], -2), ([(0, 4), (1, 2)], -2), ([(0, 4), (2, 2)], -2), ([(1, 1)], -1), ([(1, 3), (2, 3)], 1), ([(2, 1)], -1)]
  | [2, 4] => some [([(0, 1)], -1), ([(0, 3), (1, 3)], -1), ([(0, 4), (1, 2)], -1), ([(1, 1)], -1)]
  | [5, 1] => some [([(1, 1)], 1)]
  | [6] => some [([(0, 1)], 1)]
  | _ => none

def instantiate (vars : List Nat) (terms : SparseMon) : SparseMon :=
  terms.map (fun p => (vars.getD p.1 0, p.2))

def redSparse (s : SparseMon) : SparsePoly :=
  match ruleTable (s.map Prod.snd) with
  | none => [(s, 1)]
  | some rhs => rhs.map (fun tc => (instantiate (s.map Prod.fst) tc.1, tc.2))

def listCoeff (l : SparsePoly) (t : SparseMon) : Int :=
  l.foldl (fun acc p => if p.1 == t then acc + p.2 else acc) 0

def redCoeff (s t : SparseMon) : Int :=
  listCoeff (redSparse s) t

def insertVar (b : Nat) : SparseMon → SparseMon
  | [] => [(b, 1)]
  | (v, e) :: rest =>
    if b < v then (b, 1) :: (v, e) :: rest
    else if b == v then (v, e + 1) :: rest
    else (v, e) :: insertVar b rest

def mapVars (f : Nat → Nat) (s : SparseMon) : SparseMon :=
  s.map (fun p => (f p.1, p.2))

def mapPolyVars (f : Nat → Nat) (l : SparsePoly) : SparsePoly :=
  l.map (fun p => (mapVars f p.1, p.2))

-- ============================================================
-- Section 1: Basic foldl / listCoeff / mapVars lemmas
-- ============================================================

lemma listCoeff_eq_sum (l : SparsePoly) (t : SparseMon) :
    listCoeff l t = (l.map (fun p => if p.1 == t then p.2 else 0)).sum := by
  unfold listCoeff
  suffices ∀ (acc : Int) (l : SparsePoly),
      l.foldl (fun a p => if p.1 == t then a + p.2 else a) acc =
      acc + (l.map (fun p => if p.1 == t then p.2 else 0)).sum by
    simpa using this 0 l
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs <;> rw [ih] <;> ring

lemma listCoeff_nil (t : SparseMon) : listCoeff [] t = 0 := rfl

lemma listCoeff_cons (p : SparseMon × Int) (tl : SparsePoly) (t : SparseMon) :
    listCoeff (p :: tl) t = (if p.1 == t then p.2 else 0) + listCoeff tl t := by
  simp [listCoeff_eq_sum]

lemma listCoeff_append (l1 l2 : SparsePoly) (t : SparseMon) :
    listCoeff (l1 ++ l2) t = listCoeff l1 t + listCoeff l2 t := by
  simp [listCoeff_eq_sum]

lemma mapVars_snd (f : Nat → Nat) (s : SparseMon) :
    (mapVars f s).map Prod.snd = s.map Prod.snd := by
  induction s with
  | nil => rfl
  | cons hd tl ih => simp [mapVars]

lemma mapVars_fst (f : Nat → Nat) (s : SparseMon) :
    (mapVars f s).map Prod.fst = (s.map Prod.fst).map f := by
  induction s with
  | nil => rfl
  | cons hd tl ih => simp [mapVars]

lemma getD_map_lt {α β : Type} (l : List α) (f : α → β) (i : Nat) (d1 : α) (d2 : β)
    (hi : i < l.length) :
    (l.map f).getD i d2 = f (l.getD i d1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih i' (by simpa using hi)

def allPosLt (k : Nat) (terms : SparseMon) : Bool :=
  terms.all (fun p => decide (p.1 < k))

def ruleWellFormed (shape : List Nat) : Bool :=
  match ruleTable shape with
  | none => true
  | some rhs => rhs.all (fun tc => allPosLt shape.length tc.1) && decide (rhs.map Prod.fst).Nodup

def ruleShapes : List (List Nat) :=
  [[1, 3], [1, 1, 3], [1, 2, 2], [1, 3, 1], [1, 4], [5],
   [1, 1, 1, 3], [1, 1, 2, 2], [1, 1, 3, 1], [1, 1, 4], [1, 2, 1, 2],
   [1, 2, 2, 1], [1, 2, 3], [1, 3, 1, 1], [1, 3, 2], [1, 4, 1], [1, 5],
   [2, 1, 3], [2, 2, 2], [2, 4], [5, 1], [6]]

lemma allRulesWellFormed :
    ∀ s ∈ ruleShapes, ruleWellFormed s = true := by decide

lemma ruleWellFormed_all (shape : List Nat) : ruleWellFormed shape = true := by
  unfold ruleWellFormed
  cases h : ruleTable shape with
  | none => rfl
  | some rhs =>
    have hmem : shape ∈ ruleShapes := by
      unfold ruleTable at h
      split at h <;> simp_all [ruleShapes]
    have hwf := allRulesWellFormed shape hmem
    unfold ruleWellFormed at hwf
    rw [h] at hwf
    exact hwf

lemma instantiate_map (f : Nat → Nat) (vars : List Nat) (terms : SparseMon)
    (hlt : allPosLt vars.length terms = true) :
    instantiate (vars.map f) terms = mapVars f (instantiate vars terms) := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    simp only [allPosLt, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt
    simp only [instantiate, mapVars, List.map_cons]
    congr 1
    · congr 1
      exact getD_map_lt vars f hd.1 0 0 hlt.1
    · exact ih hlt.2

lemma redSparse_mapVars (f : Nat → Nat) (s : SparseMon) :
    redSparse (mapVars f s) = mapPolyVars f (redSparse s) := by
  unfold redSparse
  rw [mapVars_snd, mapVars_fst]
  have hwf := ruleWellFormed_all (s.map Prod.snd)
  unfold ruleWellFormed at hwf
  cases h : ruleTable (s.map Prod.snd) with
  | none => rfl
  | some rhs =>
    rw [h] at hwf
    simp only [Bool.and_eq_true] at hwf
    simp only [mapPolyVars, List.map_map]
    apply List.map_congr_left
    intro tc htc
    simp only [Function.comp_apply]
    have hlt : allPosLt (s.map Prod.fst).length tc.1 = true := by
      rw [List.length_map]
      have := List.all_eq_true.mp hwf.1 tc htc
      simpa [List.length_map] using this
    have hcomp : List.map (f ∘ Prod.fst) s = List.map f (s.map Prod.fst) := (List.map_map).symm
    rw [hcomp, instantiate_map f (s.map Prod.fst) tc.1 hlt]

lemma insertVar_mapVars (f : Nat → Nat) (b : Nat) (s : SparseMon)
    (hmono : ∀ p ∈ s, (b < p.1 ↔ f b < f p.1) ∧ (b = p.1 ↔ f b = f p.1)) :
    insertVar (f b) (mapVars f s) = mapVars f (insertVar b s) := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := hmono hd (List.mem_cons_self)
    have htl : ∀ p ∈ tl, (b < p.1 ↔ f b < f p.1) ∧ (b = p.1 ↔ f b = f p.1) :=
      fun p hp => hmono p (List.mem_cons_of_mem _ hp)
    simp only [mapVars, List.map_cons, insertVar]
    by_cases hlt : b < hd.1
    · have hflt : f b < f hd.1 := hhd.1.mp hlt
      simp [hlt, hflt]
    · have hflt : ¬ f b < f hd.1 := fun h => hlt (hhd.1.mpr h)
      by_cases heq : b = hd.1
      · have hfeq : f b = f hd.1 := hhd.2.mp heq
        simp [heq]
      · have hfeq : f b ≠ f hd.1 := fun h => heq (hhd.2.mpr h)
        simp only [hlt, hflt, beq_iff_eq, heq, hfeq, ite_false]
        simp only [List.map_cons]
        congr 1
        exact ih htl

-- ============================================================
-- Section 2: Canonical comparison & 34-case shift identity
-- ============================================================

def polyVarsBounded (k : Nat) (l : SparsePoly) : Bool :=
  l.all (fun p => p.1.all (fun ve => decide (ve.1 < k)))

lemma mapVars_inj_on (f : Nat → Nat) (k : Nat)
    (hinj : ∀ i j, i < k → j < k → f i = f j → i = j)
    (s1 s2 : SparseMon)
    (h1 : s1.all (fun ve => decide (ve.1 < k)) = true)
    (h2 : s2.all (fun ve => decide (ve.1 < k)) = true)
    (heq : mapVars f s1 = mapVars f s2) : s1 = s2 := by
  induction s1 generalizing s2 with
  | nil =>
    cases s2 with
    | nil => rfl
    | cons _ _ => simp [mapVars] at heq
  | cons a1 t1 ih =>
    cases s2 with
    | nil => simp [mapVars] at heq
    | cons a2 t2 =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      simp only [mapVars, List.map_cons, List.cons.injEq, Prod.mk.injEq] at heq
      have hf : a1.1 = a2.1 := hinj a1.1 a2.1 h1.1 h2.1 heq.1.1
      have ha : a1 = a2 := Prod.ext hf heq.1.2
      rw [ha, ih t2 h1.2 h2.2 heq.2]

lemma listCoeff_mapPolyVars_eq (f : Nat → Nat) (k : Nat)
    (hinj : ∀ i j, i < k → j < k → f i = f j → i = j)
    (l1 l2 : SparsePoly)
    (hb1 : polyVarsBounded k l1 = true)
    (hb2 : polyVarsBounded k l2 = true)
    (heq : ∀ m ∈ l1.map Prod.fst ++ l2.map Prod.fst, listCoeff l1 m = listCoeff l2 m)
    (t : SparseMon) :
    listCoeff (mapPolyVars f l1) t = listCoeff (mapPolyVars f l2) t := by
  have hkey : ∀ (l : SparsePoly), polyVarsBounded k l = true →
      ∀ m, m.all (fun ve => decide (ve.1 < k)) = true →
        listCoeff (mapPolyVars f l) (mapVars f m) = listCoeff l m := by
    intro l hbl m hm
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [polyVarsBounded, List.all_cons, Bool.and_eq_true] at hbl
      change listCoeff ((mapVars f hd.1, hd.2) :: mapPolyVars f tl) (mapVars f m) = _
      rw [listCoeff_cons, listCoeff_cons, ih hbl.2]
      have hiff : (mapVars f hd.1 == mapVars f m) = (hd.1 == m) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨mapVars_inj_on f k hinj hd.1 m hbl.1 hm, fun h => by rw [h]⟩
      rw [hiff]
  have hzero : ∀ (l : SparsePoly), (∀ p ∈ l, mapVars f p.1 ≠ t) →
      listCoeff (mapPolyVars f l) t = 0 := by
    intro l hne
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      change listCoeff ((mapVars f hd.1, hd.2) :: mapPolyVars f tl) t = 0
      rw [listCoeff_cons, ih (fun p hp => hne p (List.mem_cons_of_mem _ hp))]
      have h1 : mapVars f hd.1 ≠ t := hne hd List.mem_cons_self
      simp [beq_false_of_ne h1]
  by_cases hex : ∃ m ∈ l1.map Prod.fst ++ l2.map Prod.fst, mapVars f m = t
  · rcases hex with ⟨m, hm, rfl⟩
    have hmb : m.all (fun ve => decide (ve.1 < k)) = true := by
      rw [List.mem_append, List.mem_map, List.mem_map] at hm
      rcases hm with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact List.all_eq_true.mp hb1 p hp
      · exact List.all_eq_true.mp hb2 p hp
    rw [hkey l1 hb1 m hmb, hkey l2 hb2 m hmb]
    exact heq m hm
  · push Not at hex
    have h1 : listCoeff (mapPolyVars f l1) t = 0 :=
      hzero l1 (fun p hp => hex p.1 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    have h2 : listCoeff (mapPolyVars f l2) t = 0 :=
      hzero l2 (fun p hp => hex p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    rw [h1, h2]

def expandShift (s : SparseMon) (b : Nat) : SparsePoly :=
  (redSparse s).flatMap (fun tc =>
    (redSparse (insertVar b tc.1)).map (fun tc2 => (tc2.1, tc.2 * tc2.2)))

lemma listCoeff_expandShift (s : SparseMon) (b : Nat) (t : SparseMon) :
    listCoeff (expandShift s b) t =
      (redSparse s).foldl (fun acc tc => acc + tc.2 * redCoeff (insertVar b tc.1) t) 0 := by
  unfold expandShift redCoeff
  suffices ∀ (acc : Int) (l : SparsePoly),
      acc + listCoeff (l.flatMap (fun tc =>
        (redSparse (insertVar b tc.1)).map (fun tc2 => (tc2.1, tc.2 * tc2.2)))) t =
      l.foldl (fun a tc => a + tc.2 * listCoeff (redSparse (insertVar b tc.1)) t) acc by
    simpa using (this 0 (redSparse s))
  intro acc l
  induction l generalizing acc with
  | nil => simp [listCoeff_nil]
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.foldl_cons, listCoeff_append]
    have hmul : listCoeff ((redSparse (insertVar b hd.1)).map (fun tc2 => (tc2.1, hd.2 * tc2.2))) t =
        hd.2 * listCoeff (redSparse (insertVar b hd.1)) t := by
      simp only [listCoeff_eq_sum, List.map_map, Function.comp_def]
      induction (redSparse (insertVar b hd.1)) with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.sum_cons, ihx]
        split_ifs <;> ring
    rw [hmul, ← add_assoc]
    exact ih (acc + hd.2 * listCoeff (redSparse (insertVar b hd.1)) t)

def shiftCaseOk (k : Nat) (s0 : SparseMon) (b0 : Nat) : Bool :=
  let l1 := redSparse (insertVar b0 s0)
  let l2 := expandShift s0 b0
  polyVarsBounded k l1 && polyVarsBounded k l2 &&
    (l1.map Prod.fst ++ l2.map Prod.fst).all (fun m => decide (listCoeff l1 m = listCoeff l2 m))

lemma shift_5 :
    shiftCaseOk 2 [(1, 5)] 0 = true ∧
    shiftCaseOk 1 [(0, 5)] 0 = true ∧
    shiftCaseOk 2 [(0, 5)] 1 = true := by decide

lemma shift_13 :
    shiftCaseOk 3 [(1, 1), (2, 3)] 0 = true ∧
    shiftCaseOk 2 [(0, 1), (1, 3)] 0 = true ∧
    shiftCaseOk 3 [(0, 1), (2, 3)] 1 = true ∧
    shiftCaseOk 2 [(0, 1), (1, 3)] 1 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 3)] 2 = true := by decide

lemma shift_14 :
    shiftCaseOk 3 [(1, 1), (2, 4)] 0 = true ∧
    shiftCaseOk 2 [(0, 1), (1, 4)] 0 = true ∧
    shiftCaseOk 3 [(0, 1), (2, 4)] 1 = true ∧
    shiftCaseOk 2 [(0, 1), (1, 4)] 1 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 4)] 2 = true := by decide

lemma shift_131 :
    shiftCaseOk 4 [(1, 1), (2, 3), (3, 1)] 0 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 3), (2, 1)] 0 = true ∧
    shiftCaseOk 4 [(0, 1), (2, 3), (3, 1)] 1 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 3), (2, 1)] 1 = true ∧
    shiftCaseOk 4 [(0, 1), (1, 3), (3, 1)] 2 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 3), (2, 1)] 2 = true ∧
    shiftCaseOk 4 [(0, 1), (1, 3), (2, 1)] 3 = true := by decide

lemma shift_113 :
    shiftCaseOk 4 [(1, 1), (2, 1), (3, 3)] 0 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 1), (2, 3)] 0 = true ∧
    shiftCaseOk 4 [(0, 1), (2, 1), (3, 3)] 1 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 1), (2, 3)] 1 = true ∧
    shiftCaseOk 4 [(0, 1), (1, 1), (3, 3)] 2 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 1), (2, 3)] 2 = true ∧
    shiftCaseOk 4 [(0, 1), (1, 1), (2, 3)] 3 = true := by decide

set_option maxRecDepth 4000 in
lemma shift_122 :
    shiftCaseOk 4 [(1, 1), (2, 2), (3, 2)] 0 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 2), (2, 2)] 0 = true ∧
    shiftCaseOk 4 [(0, 1), (2, 2), (3, 2)] 1 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 2), (2, 2)] 1 = true ∧
    shiftCaseOk 4 [(0, 1), (1, 2), (3, 2)] 2 = true ∧
    shiftCaseOk 3 [(0, 1), (1, 2), (2, 2)] 2 = true ∧
    shiftCaseOk 4 [(0, 1), (1, 2), (2, 2)] 3 = true := by decide

lemma expandShift_mapVars (f : Nat → Nat) (k : Nat)
    (hmono : ∀ i j, i < k → j < k → (i < j ↔ f i < f j))
    (s0 : SparseMon) (b0 : Nat)
    (hs0 : s0.all (fun p => decide (p.1 < k)) = true) (hb0 : b0 < k) :
    expandShift (mapVars f s0) (f b0) = mapPolyVars f (expandShift s0 b0) := by
  have hmono_eq : ∀ i j, i < k → j < k → (i = j ↔ f i = f j) := by
    intro i j hi hj
    constructor
    · intro h; rw [h]
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_lt ((hmono i j hi hj).mp hlt))
      · exact absurd h (ne_of_gt ((hmono j i hj hi).mp hgt))
  unfold expandShift
  rw [redSparse_mapVars]
  simp only [mapPolyVars, List.flatMap_map, List.map_flatMap]
  have hred_b : ∀ tc ∈ redSparse s0, tc.1.all (fun p => decide (p.1 < k)) = true := by
    intro tc htc
    unfold redSparse at htc
    have hwf := ruleWellFormed_all (s0.map Prod.snd)
    unfold ruleWellFormed at hwf
    cases h : ruleTable (s0.map Prod.snd) with
    | none =>
      rw [h] at htc
      simp only [List.mem_singleton] at htc
      subst htc; exact hs0
    | some rhs =>
      rw [h] at htc hwf
      simp only [Bool.and_eq_true] at hwf
      rw [List.mem_map] at htc
      rcases htc with ⟨r, hr, rfl⟩
      have hrw := List.all_eq_true.mp hwf.1 r hr
      rw [List.all_eq_true]
      intro ve hve
      unfold instantiate at hve
      rw [List.mem_map] at hve
      rcases hve with ⟨pe, hpe, rfl⟩
      have hpe_lt : pe.1 < s0.length := by
        have := List.all_eq_true.mp hrw pe hpe
        simpa [List.length_map] using this
      simp only [decide_eq_true_eq]
      have hget : (s0.map Prod.fst).getD pe.1 0 = (s0[pe.1]'hpe_lt).1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hpe_lt)]
        simp
      rw [hget]
      have hmem : s0[pe.1]'hpe_lt ∈ s0 := List.getElem_mem hpe_lt
      simpa using List.all_eq_true.mp hs0 _ hmem
  apply List.flatMap_congr
  intro tc htc
  have htcb := hred_b tc htc
  have hins : insertVar (f b0) (mapVars f tc.1) = mapVars f (insertVar b0 tc.1) := by
    apply insertVar_mapVars f b0 tc.1
    intro p hp
    have hpk : p.1 < k := by simpa using List.all_eq_true.mp htcb p hp
    exact ⟨hmono b0 p.1 hb0 hpk, hmono_eq b0 p.1 hb0 hpk⟩
  rw [hins, redSparse_mapVars]
  simp [mapPolyVars, List.map_map, Function.comp_def]

lemma shift_from_case (f : Nat → Nat) (k : Nat)
    (hmono : ∀ i j, i < k → j < k → (i < j ↔ f i < f j))
    (s0 : SparseMon) (b0 : Nat)
    (hs0 : s0.all (fun p => decide (p.1 < k)) = true) (hb0 : b0 < k)
    (hok : shiftCaseOk k s0 b0 = true)
    (t : SparseMon) :
    redCoeff (insertVar (f b0) (mapVars f s0)) t =
      (redSparse (mapVars f s0)).foldl
        (fun acc tc => acc + tc.2 * redCoeff (insertVar (f b0) tc.1) t) 0 := by
  have hmono_eq : ∀ i j, i < k → j < k → (i = j ↔ f i = f j) := by
    intro i j hi hj
    constructor
    · intro h; rw [h]
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_lt ((hmono i j hi hj).mp hlt))
      · exact absurd h (ne_of_gt ((hmono j i hj hi).mp hgt))
  have hinj : ∀ i j, i < k → j < k → f i = f j → i = j :=
    fun i j hi hj h => (hmono_eq i j hi hj).mpr h
  rw [← listCoeff_expandShift, expandShift_mapVars f k hmono s0 b0 hs0 hb0]
  have hins : insertVar (f b0) (mapVars f s0) = mapVars f (insertVar b0 s0) := by
    apply insertVar_mapVars f b0 s0
    intro p hp
    have hpk : p.1 < k := by simpa using List.all_eq_true.mp hs0 p hp
    exact ⟨hmono b0 p.1 hb0 hpk, hmono_eq b0 p.1 hb0 hpk⟩
  unfold redCoeff
  rw [hins, redSparse_mapVars]
  unfold shiftCaseOk at hok
  simp only [Bool.and_eq_true] at hok
  apply listCoeff_mapPolyVars_eq f k hinj _ _ hok.1.1 hok.1.2
  intro m hm
  have := List.all_eq_true.mp hok.2 m hm
  simpa using this

def listStrictMono (vs : List Nat) : Prop :=
  ∀ i j, (hi : i < vs.length) → (hj : j < vs.length) → (i < j ↔ vs.getD i 0 < vs.getD j 0)

lemma listStrictMono_1 (a : Nat) : listStrictMono [a] := by
  intro i j hi hj
  have : i = 0 := by simp at hi; omega
  have : j = 0 := by simp at hj; omega
  subst_vars; simp

lemma listStrictMono_2 (a b : Nat) (hab : a < b) : listStrictMono [a, b] := by
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> simp [hab]; omega

lemma listStrictMono_3 (a b c : Nat) (hab : a < b) (hbc : b < c) : listStrictMono [a, b, c] := by
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> simp [hab, hbc] <;> omega

lemma listStrictMono_4 (a b c d : Nat) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    listStrictMono [a, b, c, d] := by
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> simp [hab, hbc, hcd] <;> omega

def sparseDeg (s : SparseMon) : Nat :=
  s.foldl (fun acc p => acc + p.2) 0

lemma sparseDeg_eq_sum (s : SparseMon) :
    sparseDeg s = (s.map Prod.snd).sum := by
  unfold sparseDeg
  suffices ∀ acc (l : List (Nat × Nat)), l.foldl (fun a p => a + p.2) acc = acc + (l.map Prod.snd).sum by
    simpa using this 0 s
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih => simp [ih, add_assoc]

lemma redCoeff_shift_universal (s : SparseMon) (b : Nat) (t : SparseMon)
    (hsort : s.Pairwise (fun x y => x.1 < y.1))
    (hdeg : sparseDeg s ≤ 5) :
    redCoeff (insertVar b s) t =
      (redSparse s).foldl (fun acc tc => acc + tc.2 * redCoeff (insertVar b tc.1) t) 0 := by
  by_cases hnone : ruleTable (s.map Prod.snd) = none
  · unfold redSparse
    rw [hnone]
    simp
  · rw [sparseDeg_eq_sum] at hdeg
    have hshape : s.map Prod.snd = [5] ∨ s.map Prod.snd = [1, 3] ∨ s.map Prod.snd = [1, 4] ∨
        s.map Prod.snd = [1, 3, 1] ∨ s.map Prod.snd = [1, 1, 3] ∨ s.map Prod.snd = [1, 2, 2] := by
      unfold ruleTable at hnone
      split at hnone
      · right; left; assumption
      · right; right; right; right; left; assumption
      · right; right; right; right; right; assumption
      · right; right; right; left; assumption
      · right; right; left; assumption
      · left; assumption
      all_goals
        first | (exfalso; exact hnone rfl) | (rename_i heq; rw [heq] at hdeg; norm_num at hdeg)
    rcases hshape with h | h | h | h | h | h
    · rcases s with _ | ⟨⟨v0, e0⟩, _ | _⟩ <;> simp at h
      subst h
      rcases lt_trichotomy b v0 with hlt | rfl | hgt
      · exact shift_from_case (fun i => [b, v0].getD i 0) 2 (listStrictMono_2 b v0 hlt) [(1, 5)] 0 (by decide) (by omega) shift_5.1 t
      · exact shift_from_case (fun i => [b].getD i 0) 1 (listStrictMono_1 b) [(0, 5)] 0 (by decide) (by omega) shift_5.2.1 t
      · exact shift_from_case (fun i => [v0, b].getD i 0) 2 (listStrictMono_2 v0 b hgt) [(0, 5)] 1 (by decide) (by omega) shift_5.2.2 t
    · rcases s with _ | ⟨⟨v0, e0⟩, _ | ⟨⟨v1, e1⟩, _ | _⟩⟩ <;> simp at h
      rcases h with ⟨rfl, rfl⟩
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hsort
      have h01 : v0 < v1 := hsort.1
      rcases lt_trichotomy b v0 with h1 | rfl | h1
      · exact shift_from_case (fun i => [b, v0, v1].getD i 0) 3 (listStrictMono_3 b v0 v1 h1 h01) [(1, 1), (2, 3)] 0 (by decide) (by omega) shift_13.1 t
      · exact shift_from_case (fun i => [b, v1].getD i 0) 2 (listStrictMono_2 b v1 h01) [(0, 1), (1, 3)] 0 (by decide) (by omega) shift_13.2.1 t
      · rcases lt_trichotomy b v1 with h2 | rfl | h2
        · exact shift_from_case (fun i => [v0, b, v1].getD i 0) 3 (listStrictMono_3 v0 b v1 h1 h2) [(0, 1), (2, 3)] 1 (by decide) (by omega) shift_13.2.2.1 t
        · exact shift_from_case (fun i => [v0, b].getD i 0) 2 (listStrictMono_2 v0 b h1) [(0, 1), (1, 3)] 1 (by decide) (by omega) shift_13.2.2.2.1 t
        · exact shift_from_case (fun i => [v0, v1, b].getD i 0) 3 (listStrictMono_3 v0 v1 b h01 h2) [(0, 1), (1, 3)] 2 (by decide) (by omega) shift_13.2.2.2.2 t
    · rcases s with _ | ⟨⟨v0, e0⟩, _ | ⟨⟨v1, e1⟩, _ | _⟩⟩ <;> simp at h
      rcases h with ⟨rfl, rfl⟩
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hsort
      have h01 : v0 < v1 := hsort.1
      rcases lt_trichotomy b v0 with h1 | rfl | h1
      · exact shift_from_case (fun i => [b, v0, v1].getD i 0) 3 (listStrictMono_3 b v0 v1 h1 h01) [(1, 1), (2, 4)] 0 (by decide) (by omega) shift_14.1 t
      · exact shift_from_case (fun i => [b, v1].getD i 0) 2 (listStrictMono_2 b v1 h01) [(0, 1), (1, 4)] 0 (by decide) (by omega) shift_14.2.1 t
      · rcases lt_trichotomy b v1 with h2 | rfl | h2
        · exact shift_from_case (fun i => [v0, b, v1].getD i 0) 3 (listStrictMono_3 v0 b v1 h1 h2) [(0, 1), (2, 4)] 1 (by decide) (by omega) shift_14.2.2.1 t
        · exact shift_from_case (fun i => [v0, b].getD i 0) 2 (listStrictMono_2 v0 b h1) [(0, 1), (1, 4)] 1 (by decide) (by omega) shift_14.2.2.2.1 t
        · exact shift_from_case (fun i => [v0, v1, b].getD i 0) 3 (listStrictMono_3 v0 v1 b h01 h2) [(0, 1), (1, 4)] 2 (by decide) (by omega) shift_14.2.2.2.2 t
    · rcases s with _ | ⟨⟨v0, e0⟩, _ | ⟨⟨v1, e1⟩, _ | ⟨⟨v2, e2⟩, _ | _⟩⟩⟩ <;> simp at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsort
      have h01 : v0 < v1 := hsort.1.1
      have h12 : v1 < v2 := hsort.2.1.1
      rcases lt_trichotomy b v0 with h1 | rfl | h1
      · exact shift_from_case (fun i => [b, v0, v1, v2].getD i 0) 4 (listStrictMono_4 b v0 v1 v2 h1 h01 h12) [(1, 1), (2, 3), (3, 1)] 0 (by decide) (by omega) shift_131.1 t
      · exact shift_from_case (fun i => [b, v1, v2].getD i 0) 3 (listStrictMono_3 b v1 v2 h01 h12) [(0, 1), (1, 3), (2, 1)] 0 (by decide) (by omega) shift_131.2.1 t
      · rcases lt_trichotomy b v1 with h2 | rfl | h2
        · exact shift_from_case (fun i => [v0, b, v1, v2].getD i 0) 4 (listStrictMono_4 v0 b v1 v2 h1 h2 h12) [(0, 1), (2, 3), (3, 1)] 1 (by decide) (by omega) shift_131.2.2.1 t
        · exact shift_from_case (fun i => [v0, b, v2].getD i 0) 3 (listStrictMono_3 v0 b v2 h1 h12) [(0, 1), (1, 3), (2, 1)] 1 (by decide) (by omega) shift_131.2.2.2.1 t
        · rcases lt_trichotomy b v2 with h3 | rfl | h3
          · exact shift_from_case (fun i => [v0, v1, b, v2].getD i 0) 4 (listStrictMono_4 v0 v1 b v2 h01 h2 h3) [(0, 1), (1, 3), (3, 1)] 2 (by decide) (by omega) shift_131.2.2.2.2.1 t
          · exact shift_from_case (fun i => [v0, v1, b].getD i 0) 3 (listStrictMono_3 v0 v1 b h01 h2) [(0, 1), (1, 3), (2, 1)] 2 (by decide) (by omega) shift_131.2.2.2.2.2.1 t
          · exact shift_from_case (fun i => [v0, v1, v2, b].getD i 0) 4 (listStrictMono_4 v0 v1 v2 b h01 h12 h3) [(0, 1), (1, 3), (2, 1)] 3 (by decide) (by omega) shift_131.2.2.2.2.2.2 t
    · rcases s with _ | ⟨⟨v0, e0⟩, _ | ⟨⟨v1, e1⟩, _ | ⟨⟨v2, e2⟩, _ | _⟩⟩⟩ <;> simp at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsort
      have h01 : v0 < v1 := hsort.1.1
      have h12 : v1 < v2 := hsort.2.1.1
      rcases lt_trichotomy b v0 with h1 | rfl | h1
      · exact shift_from_case (fun i => [b, v0, v1, v2].getD i 0) 4 (listStrictMono_4 b v0 v1 v2 h1 h01 h12) [(1, 1), (2, 1), (3, 3)] 0 (by decide) (by omega) shift_113.1 t
      · exact shift_from_case (fun i => [b, v1, v2].getD i 0) 3 (listStrictMono_3 b v1 v2 h01 h12) [(0, 1), (1, 1), (2, 3)] 0 (by decide) (by omega) shift_113.2.1 t
      · rcases lt_trichotomy b v1 with h2 | rfl | h2
        · exact shift_from_case (fun i => [v0, b, v1, v2].getD i 0) 4 (listStrictMono_4 v0 b v1 v2 h1 h2 h12) [(0, 1), (2, 1), (3, 3)] 1 (by decide) (by omega) shift_113.2.2.1 t
        · exact shift_from_case (fun i => [v0, b, v2].getD i 0) 3 (listStrictMono_3 v0 b v2 h1 h12) [(0, 1), (1, 1), (2, 3)] 1 (by decide) (by omega) shift_113.2.2.2.1 t
        · rcases lt_trichotomy b v2 with h3 | rfl | h3
          · exact shift_from_case (fun i => [v0, v1, b, v2].getD i 0) 4 (listStrictMono_4 v0 v1 b v2 h01 h2 h3) [(0, 1), (1, 1), (3, 3)] 2 (by decide) (by omega) shift_113.2.2.2.2.1 t
          · exact shift_from_case (fun i => [v0, v1, b].getD i 0) 3 (listStrictMono_3 v0 v1 b h01 h2) [(0, 1), (1, 1), (2, 3)] 2 (by decide) (by omega) shift_113.2.2.2.2.2.1 t
          · exact shift_from_case (fun i => [v0, v1, v2, b].getD i 0) 4 (listStrictMono_4 v0 v1 v2 b h01 h12 h3) [(0, 1), (1, 1), (2, 3)] 3 (by decide) (by omega) shift_113.2.2.2.2.2.2 t
    · rcases s with _ | ⟨⟨v0, e0⟩, _ | ⟨⟨v1, e1⟩, _ | ⟨⟨v2, e2⟩, _ | _⟩⟩⟩ <;> simp at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsort
      have h01 : v0 < v1 := hsort.1.1
      have h12 : v1 < v2 := hsort.2.1.1
      rcases lt_trichotomy b v0 with h1 | rfl | h1
      · exact shift_from_case (fun i => [b, v0, v1, v2].getD i 0) 4 (listStrictMono_4 b v0 v1 v2 h1 h01 h12) [(1, 1), (2, 2), (3, 2)] 0 (by decide) (by omega) shift_122.1 t
      · exact shift_from_case (fun i => [b, v1, v2].getD i 0) 3 (listStrictMono_3 b v1 v2 h01 h12) [(0, 1), (1, 2), (2, 2)] 0 (by decide) (by omega) shift_122.2.1 t
      · rcases lt_trichotomy b v1 with h2 | rfl | h2
        · exact shift_from_case (fun i => [v0, b, v1, v2].getD i 0) 4 (listStrictMono_4 v0 b v1 v2 h1 h2 h12) [(0, 1), (2, 2), (3, 2)] 1 (by decide) (by omega) shift_122.2.2.1 t
        · exact shift_from_case (fun i => [v0, b, v2].getD i 0) 3 (listStrictMono_3 v0 b v2 h1 h12) [(0, 1), (1, 2), (2, 2)] 1 (by decide) (by omega) shift_122.2.2.2.1 t
        · rcases lt_trichotomy b v2 with h3 | rfl | h3
          · exact shift_from_case (fun i => [v0, v1, b, v2].getD i 0) 4 (listStrictMono_4 v0 v1 b v2 h01 h2 h3) [(0, 1), (1, 2), (3, 2)] 2 (by decide) (by omega) shift_122.2.2.2.2.1 t
          · exact shift_from_case (fun i => [v0, v1, b].getD i 0) 3 (listStrictMono_3 v0 v1 b h01 h2) [(0, 1), (1, 2), (2, 2)] 2 (by decide) (by omega) shift_122.2.2.2.2.2.1 t
          · exact shift_from_case (fun i => [v0, v1, v2, b].getD i 0) 4 (listStrictMono_4 v0 v1 v2 b h01 h12 h3) [(0, 1), (1, 2), (2, 2)] 3 (by decide) (by omega) shift_122.2.2.2.2.2.2 t

lemma redSparse_nodup (s : SparseMon) (hsort : s.Pairwise (fun x y => x.1 < y.1)) :
    ((redSparse s).map Prod.fst).Nodup := by
  unfold redSparse
  have hwf := ruleWellFormed_all (s.map Prod.snd)
  unfold ruleWellFormed at hwf
  cases h : ruleTable (s.map Prod.snd) with
  | none => simp
  | some rhs =>
    rw [h] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hinj_getD : ∀ i j, i < s.length → j < s.length →
        (s.map Prod.fst).getD i 0 = (s.map Prod.fst).getD j 0 → i = j := by
      intro i j hi hj heq
      have hpw : (s.map Prod.fst).Pairwise (· < ·) := by
        rw [List.pairwise_map]; exact hsort
      have hgi : (s.map Prod.fst).getD i 0 = (s.map Prod.fst)[i]'(by simpa using hi) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]; simp
      have hgj : (s.map Prod.fst).getD j 0 = (s.map Prod.fst)[j]'(by simpa using hj) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]; simp
      rw [hgi, hgj] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd heq (ne_of_lt (List.pairwise_iff_getElem.mp hpw i j (by simpa using hi) (by simpa using hj) hlt))
      · exact absurd heq (ne_of_gt (List.pairwise_iff_getElem.mp hpw j i (by simpa using hj) (by simpa using hi) hgt))
    have hinj_inst : ∀ t1 ∈ rhs.map Prod.fst, ∀ t2 ∈ rhs.map Prod.fst,
        instantiate (s.map Prod.fst) t1 = instantiate (s.map Prod.fst) t2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 heq
      rw [List.mem_map] at ht1 ht2
      rcases ht1 with ⟨p1, hp1, rfl⟩
      rcases ht2 with ⟨p2, hp2, rfl⟩
      have hb1 : allPosLt s.length p1.1 = true := by
        have := List.all_eq_true.mp hwf.1 p1 hp1
        simpa [List.length_map] using this
      have hb2 : allPosLt s.length p2.1 = true := by
        have := List.all_eq_true.mp hwf.1 p2 hp2
        simpa [List.length_map] using this
      exact mapVars_inj_on (fun i => (s.map Prod.fst).getD i 0) s.length hinj_getD p1.1 p2.1 hb1 hb2 heq
    have hmap : (rhs.map (fun tc => (instantiate (s.map Prod.fst) tc.1, tc.2))).map Prod.fst =
        (rhs.map Prod.fst).map (instantiate (s.map Prod.fst)) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact List.Nodup.map_on hinj_inst hwf.2

-- ============================================================
-- Section 3: Dense-to-sparse bridge (toSparse)
-- ============================================================

def toSparseAux : Nat → List Nat → SparseMon
  | _, [] => []
  | i, e :: rest => if e == 0 then toSparseAux (i + 1) rest else (i, e) :: toSparseAux (i + 1) rest

def toSparse (m : List Nat) : SparseMon := toSparseAux 0 m

lemma toSparseAux_ge (i : Nat) (m : List Nat) :
    ∀ p ∈ toSparseAux i m, i ≤ p.1 := by
  induction m generalizing i with
  | nil => intro p hp; simp [toSparseAux] at hp
  | cons e rest ih =>
    intro p hp
    unfold toSparseAux at hp
    split_ifs at hp with h0
    · exact Nat.le_of_succ_le (ih (i + 1) p hp)
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact le_rfl
      · exact Nat.le_of_succ_le (ih (i + 1) p htl)

lemma toSparseAux_pairwise (i : Nat) (m : List Nat) :
    (toSparseAux i m).Pairwise (fun x y => x.1 < y.1) := by
  induction m generalizing i with
  | nil => simp [toSparseAux]
  | cons e rest ih =>
    unfold toSparseAux
    split_ifs
    · exact ih (i + 1)
    · rw [List.pairwise_cons]
      exact ⟨fun p hp => Nat.lt_of_succ_le (toSparseAux_ge (i + 1) rest p hp), ih (i + 1)⟩

lemma toSparse_pairwise (m : List Nat) :
    (toSparse m).Pairwise (fun x y => x.1 < y.1) :=
  toSparseAux_pairwise 0 m

lemma toSparseAux_deg (i : Nat) (m : List Nat) :
    sparseDeg (toSparseAux i m) = m.foldl (· + ·) 0 := by
  rw [sparseDeg_eq_sum]
  have hfold : ∀ acc (l : List Nat), l.foldl (· + ·) acc = acc + l.sum := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons a t ih => simp [ih, add_assoc]
  rw [hfold 0 m, zero_add]
  induction m generalizing i with
  | nil => simp [toSparseAux]
  | cons e rest ih =>
    unfold toSparseAux
    split_ifs with h0
    · simp only [beq_iff_eq] at h0
      subst h0
      simp [ih (i + 1)]
    · simp [ih (i + 1)]

lemma toSparse_deg (m : List Nat) :
    sparseDeg (toSparse m) = m.foldl (· + ·) 0 :=
  toSparseAux_deg 0 m

lemma toSparseAux_replicate_zero (i n : Nat) :
    toSparseAux i (List.replicate n 0) = [] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [toSparseAux, beq_self_eq_true, ite_true]
    exact ih (i + 1)

lemma toSparse_replicate_zero (n : Nat) :
    toSparse (List.replicate n 0) = [] :=
  toSparseAux_replicate_zero 0 n

def unitMonAux (i len idx e : Nat) : List Nat :=
  match len with
  | 0 => []
  | len' + 1 => (if Nat.beq i idx then e else 0) :: unitMonAux (i + 1) len' idx e

lemma finRange_map_eq_unitMonAux (n idx e : Nat) :
    (List.finRange n).map (fun i => if Nat.beq i.val idx then e else 0) =
    unitMonAux 0 n idx e := by
  have h : ∀ (k : Nat) (f : Nat → Nat),
      (List.finRange k).map (fun i => f i.val) = (List.range k).map f := by
    intro k f
    rw [List.finRange_eq_pmap_range, List.map_pmap]
    simp
  rw [h n (fun i => if Nat.beq i idx then e else 0)]
  suffices ∀ (start len : Nat),
      (List.range' start len).map (fun i => if Nat.beq i idx then e else 0) =
      unitMonAux start len idx e by
    simpa [List.range_eq_range'] using this 0 n
  intro start len
  induction len generalizing start with
  | zero => rfl
  | succ len' ih =>
    rw [List.range'_succ, List.map_cons, unitMonAux, ih (start + 1)]

lemma natBeq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma toSparseAux_unitMonAux (i len idx e : Nat) (he : e ≠ 0) :
    toSparseAux i (unitMonAux i len idx e) =
      if i ≤ idx ∧ idx < i + len then [(idx, e)] else [] := by
  induction len generalizing i with
  | zero => simp [unitMonAux, toSparseAux]
  | succ len' ih =>
    simp only [unitMonAux, toSparseAux]
    by_cases h1 : i = idx
    · subst h1
      have hne : (e == 0) = false := beq_false_of_ne he
      simp only [Nat.beq_refl, ite_true, hne, Bool.false_eq_true, ite_false]
      rw [ih (i + 1)]
      have hok : i ≤ i ∧ i < i + (len' + 1) := by omega
      simp [hok]
    · have hbeq : Nat.beq i idx = false := natBeq_false_of_ne h1
      simp only [hbeq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
      rw [ih (i + 1)]
      exact if_congr (by omega) rfl rfl

lemma toSparse_unitMon (n idx e : Nat) (hidx : idx < n) (he : e ≠ 0) :
    toSparse ((List.finRange n).map (fun i => if Nat.beq i.val idx then e else 0)) = [(idx, e)] := by
  unfold toSparse
  rw [finRange_map_eq_unitMonAux, toSparseAux_unitMonAux 0 n idx e he]
  simp [hidx]

lemma toSparseAux_zipWith_unitMonAux (i : Nat) (m : List Nat) (b : Nat)
    (hb : i ≤ b ∧ b < i + m.length) :
    toSparseAux i (List.zipWith (· + ·) m (unitMonAux i m.length b 1)) =
      insertVar b (toSparseAux i m) := by
  induction m generalizing i with
  | nil => simp at hb; omega
  | cons e rest ih =>
    simp only [List.length_cons, unitMonAux, List.zipWith_cons_cons, toSparseAux]
    by_cases h1 : i = b
    · subst h1
      simp only [Nat.beq_refl, ite_true]
      have hne : (e + 1 == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, ite_false]
      have hrest : List.zipWith (· + ·) rest (unitMonAux (i + 1) rest.length i 1) = rest := by
        clear ih hb hne
        suffices ∀ (k : Nat) (l : List Nat), i < k →
            List.zipWith (· + ·) l (unitMonAux k l.length i 1) = l by
          exact this (i + 1) rest (by omega)
        intro k l hk
        induction l generalizing k with
        | nil => rfl
        | cons a t iht =>
          have hne' : Nat.beq k i = false := natBeq_false_of_ne (by omega)
          simp [unitMonAux, hne', iht (k + 1) (by omega)]
      rw [hrest]
      by_cases he0 : e = 0
      · subst he0
        simp only [beq_self_eq_true, ite_true, zero_add]
        cases hsp : toSparseAux (i + 1) rest with
        | nil => rfl
        | cons p ps =>
          have hlt : i < p.1 := by
            have := toSparseAux_ge (i + 1) rest p (by rw [hsp]; exact List.mem_cons_self)
            omega
          simp [insertVar, hlt]
      · have hne0 : (e == 0) = false := beq_false_of_ne he0
        simp [hne0, insertVar]
    · have hbeq : Nat.beq i b = false := natBeq_false_of_ne h1
      simp only [hbeq, Bool.false_eq_true, ite_false, add_zero]
      simp only [List.length_cons] at hb
      have hb' : i + 1 ≤ b ∧ b < i + 1 + rest.length := by omega
      split_ifs with he0
      · exact ih (i + 1) hb'
      · have hlt : ¬ b < i := by omega
        have hne' : (b == i) = false := beq_false_of_ne (Ne.symm h1)
        simp only [insertVar, hlt, ite_false, hne', Bool.false_eq_true]
        rw [ih (i + 1) hb']

lemma toSparse_shift (n : Nat) (m : List Nat) (b : Nat) (hm : m.length = n) (hb : b < n) :
    toSparse (List.zipWith (· + ·) m ((List.finRange n).map (fun i => if Nat.beq i.val b then 1 else 0))) =
      insertVar b (toSparse m) := by
  unfold toSparse
  rw [finRange_map_eq_unitMonAux, ← hm]
  exact toSparseAux_zipWith_unitMonAux 0 m b ⟨Nat.zero_le _, by omega⟩

lemma toSparseAux_zipWith_twoUnits (i len u v e1 e2 : Nat)
    (huv : u ≠ v) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    toSparseAux i (List.zipWith (· + ·) (unitMonAux i len u e1) (unitMonAux i len v e2)) =
      if i ≤ u ∧ u < i + len then
        if i ≤ v ∧ v < i + len then
          if u < v then [(u, e1), (v, e2)] else [(v, e2), (u, e1)]
        else [(u, e1)]
      else if i ≤ v ∧ v < i + len then [(v, e2)] else [] := by
  induction len generalizing i with
  | zero =>
    have hu : ¬ (i ≤ u ∧ u < i) := by omega
    have hv : ¬ (i ≤ v ∧ v < i) := by omega
    simp [unitMonAux, toSparseAux, hu, hv]
  | succ len' ih =>
    simp only [unitMonAux, List.zipWith_cons_cons, toSparseAux]
    by_cases hiu : i = u
    · subst hiu
      have hiv : Nat.beq i v = false := natBeq_false_of_ne huv
      have he1f : (e1 == 0) = false := beq_false_of_ne he1
      simp only [Nat.beq_refl, ite_true, hiv, Bool.false_eq_true, ite_false, add_zero, he1f]
      rw [ih (i + 1)]
      split_ifs <;> first | rfl | omega
    · by_cases hiv : i = v
      · subst hiv
        have hiu' : Nat.beq i u = false := natBeq_false_of_ne hiu
        have he2f : (e2 == 0) = false := beq_false_of_ne he2
        simp only [hiu', Bool.false_eq_true, ite_false, Nat.beq_refl, ite_true, zero_add, he2f]
        rw [ih (i + 1)]
        split_ifs <;> first | rfl | omega
      · have hiu' : Nat.beq i u = false := natBeq_false_of_ne hiu
        have hiv' : Nat.beq i v = false := natBeq_false_of_ne hiv
        simp only [hiu', hiv', Bool.false_eq_true, ite_false, add_zero, beq_self_eq_true, ite_true]
        rw [ih (i + 1)]
        exact if_congr (by omega)
          (if_congr (by omega) rfl rfl)
          (if_congr (by omega) rfl rfl)

lemma toSparse_twoUnits (n u v e1 e2 : Nat)
    (hu : u < n) (hv : v < n) (huv : u ≠ v) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    toSparse (List.zipWith (· + ·)
      ((List.finRange n).map (fun i => if Nat.beq i.val u then e1 else 0))
      ((List.finRange n).map (fun i => if Nat.beq i.val v then e2 else 0))) =
      if u < v then [(u, e1), (v, e2)] else [(v, e2), (u, e1)] := by
  unfold toSparse
  rw [finRange_map_eq_unitMonAux, finRange_map_eq_unitMonAux,
      toSparseAux_zipWith_twoUnits 0 n u v e1 e2 huv he1 he2]
  simp [hu, hv]


-- ============================================================
-- Section 4: Polynomial list operations & evalR invariance
-- ============================================================

def listEq (a b : List Nat) : Bool :=
  Nat.beq a.length b.length &&
    (List.zipWith Nat.beq a b).foldl (fun acc ok => acc && ok) true

lemma foldl_and_eq_true (l : List Bool) (acc : Bool) :
    l.foldl (fun a b => a && b) acc = true ↔ acc = true ∧ ∀ x ∈ l, x = true := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

lemma listEq_eq_true (a b : List Nat) : listEq a b = true ↔ a = b := by
  unfold listEq
  rw [Bool.and_eq_true, foldl_and_eq_true]
  constructor
  · rintro ⟨hlen, _, hall⟩
    have hlen' : a.length = b.length := Nat.eq_of_beq_eq_true hlen
    clear hlen
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp at hlen'
    | cons x xs ih =>
      cases b with
      | nil => simp at hlen'
      | cons y ys =>
        simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at hall
        have hxy : x = y := Nat.eq_of_beq_eq_true hall.1
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen'
        rw [hxy, ih ys hall.2 hlen']
  · rintro rfl
    refine ⟨Nat.beq_refl _, rfl, ?_⟩
    intro x hx
    rw [List.mem_iff_get] at hx
    rcases hx with ⟨i, rfl⟩
    simp only [List.get_eq_getElem, List.getElem_zipWith]
    exact Nat.beq_refl _

lemma listEq_iff_eq (a b : List Nat) : listEq a b = decide (a = b) := by
  cases h : listEq a b
  · symm; rw [decide_eq_false_iff_not]
    intro heq; rw [← listEq_eq_true, h] at heq; exact Bool.noConfusion heq
  · symm; rw [decide_eq_true_iff]
    exact (listEq_eq_true a b).mp h

def evalR (p : List (List Nat × Nat)) (t : SparseMon) : Int :=
  (p.map (fun mc => (mc.2 : Int) * redCoeff (toSparse mc.1) t)).sum

@[simp] lemma evalR_nil (t : SparseMon) : evalR [] t = 0 := rfl

@[simp] lemma evalR_cons (mc : List Nat × Nat) (p : List (List Nat × Nat)) (t : SparseMon) :
    evalR (mc :: p) t = (mc.2 : Int) * redCoeff (toSparse mc.1) t + evalR p t := rfl

lemma evalR_append (p1 p2 : List (List Nat × Nat)) (t : SparseMon) :
    evalR (p1 ++ p2) t = evalR p1 t + evalR p2 t := by
  simp [evalR, List.map_append, List.sum_append]

lemma int_dvd_mod_sub (M x : Nat) : (M : Int) ∣ ((x % M : Nat) : Int) - (x : Int) := by
  refine ⟨-((x / M : Nat) : Int), ?_⟩
  have h : (M : Int) * ((x / M : Nat) : Int) + ((x % M : Nat) : Int) = (x : Int) := by
    exact_mod_cast Nat.div_add_mod x M
  linarith

lemma dvd_sub_trans {d a b c : Int} (h1 : d ∣ a - b) (h2 : d ∣ b - c) : d ∣ a - c := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]
  exact dvd_add h1 h2

lemma dvd_sub_add {d a1 b1 a2 b2 : Int} (h1 : d ∣ a1 - b1) (h2 : d ∣ a2 - b2) :
    d ∣ (a1 + a2) - (b1 + b2) := by
  have : (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) := by ring
  rw [this]
  exact dvd_add h1 h2

lemma dvd_list_sum {α : Type*} {d : Int} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, d ∣ f x) : d ∣ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact dvd_add (h hd List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

def insertStep (M : Nat) (mc : List Nat × Nat)
    (st : Bool × List (List Nat × Nat)) (item : List Nat × Nat) :
    Bool × List (List Nat × Nat) :=
  if listEq item.1 mc.1 then (true, (item.1, (item.2 + mc.2) % M) :: st.2)
  else (st.1, item :: st.2)

lemma insertStep_foldl_inv (M : Nat) (mc : List Nat × Nat)
    (l : List (List Nat × Nat)) (st : Bool × List (List Nat × Nat))
    (hnd_l : (l.map Prod.fst).Nodup)
    (hnd_s : (st.2.map Prod.fst).Nodup)
    (hdisj : ∀ x ∈ l, x.1 ∉ st.2.map Prod.fst)
    (hflag : st.1 = true → mc.1 ∈ st.2.map Prod.fst) :
    let res := l.foldl (insertStep M mc) st
    (res.2.map Prod.fst).Nodup ∧
    (∀ k, k ∈ res.2.map Prod.fst ↔ k ∈ l.map Prod.fst ∨ k ∈ st.2.map Prod.fst) ∧
    (res.1 = true ↔ st.1 = true ∨ mc.1 ∈ l.map Prod.fst) ∧
    (∀ t,
      if st.1 = false ∧ mc.1 ∈ l.map Prod.fst then
        (M : Int) ∣ evalR res.2 t - (evalR st.2 t + evalR l t + (mc.2 : Int) * redCoeff (toSparse mc.1) t)
      else
        evalR res.2 t = evalR st.2 t + evalR l t) := by
  induction l generalizing st with
  | nil =>
    refine ⟨hnd_s, ?_, ?_, ?_⟩
    · intro k; simp
    · simp
    · intro t; simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd_l
    have hhd_not_s : hd.1 ∉ st.2.map Prod.fst := hdisj hd List.mem_cons_self
    have htl_not_s : ∀ x ∈ tl, x.1 ∉ st.2.map Prod.fst :=
      fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    by_cases heq : hd.1 = mc.1
    · have hst1 : st.1 = false := by
        cases h : st.1
        · rfl
        · exfalso; exact hhd_not_s (heq ▸ hflag h)
      have hleq : listEq hd.1 mc.1 = true := (listEq_eq_true _ _).mpr heq
      have hstep : insertStep M mc st hd = (true, (hd.1, (hd.2 + mc.2) % M) :: st.2) := by
        unfold insertStep; simp [hleq]
      rw [hstep]
      have hnd_s' : (((hd.1, (hd.2 + mc.2) % M) :: st.2).map Prod.fst).Nodup := by
        simp [hnd_s, hhd_not_s]
      have hdisj' : ∀ x ∈ tl, x.1 ∉ (((hd.1, (hd.2 + mc.2) % M) :: st.2).map Prod.fst) := by
        intro x hx hmem
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · exact hnd_l.1 (h1 ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        · exact htl_not_s x hx h2
      have hflag' : true = true → mc.1 ∈ (((hd.1, (hd.2 + mc.2) % M) :: st.2).map Prod.fst) := by
        intro _; simp [heq]
      rcases ih (true, (hd.1, (hd.2 + mc.2) % M) :: st.2) hnd_l.2 hnd_s' hdisj' hflag' with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ?_, ?_, ?_⟩
      · intro k; rw [h2 k]; simp only [List.map_cons, List.mem_cons]; tauto
      · rw [h3]; simp [heq]
      · intro t
        have hcond : st.1 = false ∧ mc.1 ∈ (hd :: tl).map Prod.fst :=
          ⟨hst1, by simp [heq]⟩
        simp only [hcond, and_self, ite_true]
        have h4t := h4 t
        simp only [Bool.true_eq_false, false_and, ite_false] at h4t
        rw [h4t]
        simp only [evalR_cons, heq]
        have hmod := int_dvd_mod_sub M (hd.2 + mc.2)
        have hmul : (M : Int) ∣ (((hd.2 + mc.2) % M : Nat) : Int) * redCoeff (toSparse mc.1) t -
            ((hd.2 + mc.2 : Nat) : Int) * redCoeff (toSparse mc.1) t := by
          have : (((hd.2 + mc.2) % M : Nat) : Int) * redCoeff (toSparse mc.1) t -
              ((hd.2 + mc.2 : Nat) : Int) * redCoeff (toSparse mc.1) t =
              ((((hd.2 + mc.2) % M : Nat) : Int) - ((hd.2 + mc.2 : Nat) : Int)) *
                redCoeff (toSparse mc.1) t := by ring
          rw [this]
          exact dvd_mul_of_dvd_left hmod _
        have hrew : ((((hd.2 + mc.2) % M : Nat) : Int) * redCoeff (toSparse mc.1) t + evalR st.2 t +
            evalR tl t) - (evalR st.2 t + ((hd.2 : Int) * redCoeff (toSparse mc.1) t + evalR tl t) +
            (mc.2 : Int) * redCoeff (toSparse mc.1) t) =
            (((hd.2 + mc.2) % M : Nat) : Int) * redCoeff (toSparse mc.1) t -
            ((hd.2 + mc.2 : Nat) : Int) * redCoeff (toSparse mc.1) t := by push_cast; ring
        rw [hrew]
        exact hmul
    · have hleq : listEq hd.1 mc.1 = false := by
        cases h : listEq hd.1 mc.1
        · rfl
        · exact absurd ((listEq_eq_true _ _).mp h) heq
      have hstep : insertStep M mc st hd = (st.1, hd :: st.2) := by
        unfold insertStep; simp [hleq]
      rw [hstep]
      have hnd_s' : ((hd :: st.2).map Prod.fst).Nodup := by simp [hnd_s, hhd_not_s]
      have hdisj' : ∀ x ∈ tl, x.1 ∉ ((hd :: st.2).map Prod.fst) := by
        intro x hx hmem
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · exact hnd_l.1 (h1 ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        · exact htl_not_s x hx h2
      have hflag' : st.1 = true → mc.1 ∈ ((hd :: st.2).map Prod.fst) :=
        fun h => List.mem_cons_of_mem _ (hflag h)
      rcases ih (st.1, hd :: st.2) hnd_l.2 hnd_s' hdisj' hflag' with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ?_, ?_, ?_⟩
      · intro k; rw [h2 k]; simp only [List.map_cons, List.mem_cons]; tauto
      · rw [h3]; simp [Ne.symm heq]
      · intro t
        have h4t := h4 t
        have hmem_iff : mc.1 ∈ (hd :: tl).map Prod.fst ↔ mc.1 ∈ tl.map Prod.fst := by
          simp [Ne.symm heq]
        by_cases hc : st.1 = false ∧ mc.1 ∈ tl.map Prod.fst
        · have hc' : st.1 = false ∧ mc.1 ∈ (hd :: tl).map Prod.fst := ⟨hc.1, hmem_iff.mpr hc.2⟩
          simp only [hc] at h4t
          simp only [hc']
          simpa [evalR_cons, add_assoc, add_left_comm, add_comm] using h4t
        · have hc' : ¬ (st.1 = false ∧ mc.1 ∈ (hd :: tl).map Prod.fst) := fun h => hc ⟨h.1, hmem_iff.mp h.2⟩
          simp only [hc, ite_false] at h4t
          simp only [hc', ite_false]
          rw [h4t]
          simp [evalR_cons]; ring

def insertTerm (M : Nat) (acc : List (List Nat × Nat)) (mc : List Nat × Nat) :
    List (List Nat × Nat) :=
  let res := acc.foldl (insertStep M mc) (false, [])
  let out := if res.1 then res.2 else (mc.1, mc.2 % M) :: res.2
  out.filter (fun item => !(Nat.beq item.2 0))

lemma evalR_filter_nonzero (l : List (List Nat × Nat)) (t : SparseMon) :
    evalR (l.filter (fun item => !(Nat.beq item.2 0))) t = evalR l t := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons]
    cases h : Nat.beq hd.2 0
    · simp [evalR_cons, ih]
    · have h0 : hd.2 = 0 := Nat.eq_of_beq_eq_true h
      simp [evalR_cons, h0, ih]

lemma nodup_map_fst_filter (l : List (List Nat × Nat)) (p : List Nat × Nat → Bool)
    (h : (l.map Prod.fst).Nodup) : ((l.filter p).map Prod.fst).Nodup :=
  ((List.filter_sublist).map Prod.fst).nodup h

lemma insertTerm_props (n M : Nat) (acc : List (List Nat × Nat)) (mc : List Nat × Nat)
    (hnd : (acc.map Prod.fst).Nodup)
    (hlen : ∀ x ∈ acc, x.1.length = n) (hmc : mc.1.length = n) :
    ((insertTerm M acc mc).map Prod.fst).Nodup ∧
    (∀ x ∈ insertTerm M acc mc, x.1.length = n) ∧
    (∀ t, (M : Int) ∣ evalR (insertTerm M acc mc) t -
      (evalR acc t + (mc.2 : Int) * redCoeff (toSparse mc.1) t)) := by
  unfold insertTerm
  have hinv := insertStep_foldl_inv M mc acc (false, []) hnd List.nodup_nil
    (fun _ _ h => nomatch h) (fun h => Bool.noConfusion h)
  rcases hinv with ⟨h1, h2, h3, h4⟩
  set res := acc.foldl (insertStep M mc) (false, [])
  set out := if res.1 then res.2 else (mc.1, mc.2 % M) :: res.2
  have hnd_out : (out.map Prod.fst).Nodup := by
    by_cases hr : res.1 = true
    · simp [out, hr, h1]
    · have hrf : res.1 = false := Bool.eq_false_iff.mpr hr
      have hnotmem : mc.1 ∉ acc.map Prod.fst := by
        intro hm; exact hr (h3.mpr (Or.inr hm))
      have hnotres : mc.1 ∉ res.2.map Prod.fst := by
        rw [h2]; simp [hnotmem]
      simp [out, hrf, h1, hnotres]
  have hlen_out : ∀ x ∈ out, x.1.length = n := by
    intro x hx
    have hmem_res : ∀ y ∈ res.2, y.1.length = n := by
      intro y hy
      have hk : y.1 ∈ res.2.map Prod.fst := List.mem_map.mpr ⟨y, hy, rfl⟩
      rw [h2] at hk
      simp only [List.map_nil, List.not_mem_nil, or_false, List.mem_map] at hk
      rcases hk with ⟨z, hz, hzeq⟩
      rw [← hzeq]; exact hlen z hz
    by_cases hr : res.1 = true
    · simp only [out, hr, ite_true] at hx
      exact hmem_res x hx
    · have hrf : res.1 = false := Bool.eq_false_iff.mpr hr
      simp only [out, hrf, Bool.false_eq_true, ite_false, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hmc
      · exact hmem_res x hx
  refine ⟨nodup_map_fst_filter out _ hnd_out, ?_, ?_⟩
  · intro x hx
    exact hlen_out x (List.mem_of_mem_filter hx)
  · intro t
    rw [evalR_filter_nonzero]
    have h4t := h4 t
    by_cases hm : mc.1 ∈ acc.map Prod.fst
    · have hr : res.1 = true := h3.mpr (Or.inr hm)
      simp only [hr, ite_true]
      simp only [true_and, hm, ite_true, evalR_nil, zero_add] at h4t
      exact h4t
    · have hr : res.1 = false := by
        cases h : res.1
        · rfl
        · exfalso
          rcases h3.mp h with h0 | h0
          · exact Bool.noConfusion h0
          · exact hm h0
      simp only [hr, Bool.false_eq_true, ite_false, evalR_cons]
      simp only [true_and, hm, ite_false, evalR_nil, zero_add] at h4t
      rw [h4t]
      have hmod := int_dvd_mod_sub M mc.2
      have hrew : ((mc.2 % M : Nat) : Int) * redCoeff (toSparse mc.1) t + evalR acc t -
          (evalR acc t + (mc.2 : Int) * redCoeff (toSparse mc.1) t) =
          (((mc.2 % M : Nat) : Int) - (mc.2 : Int)) * redCoeff (toSparse mc.1) t := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_left hmod _

def cleanPoly (M : Nat) (p : List (List Nat × Nat)) : List (List Nat × Nat) :=
  p.foldl (insertTerm M) []

lemma cleanPoly_props (n M : Nat) (p : List (List Nat × Nat))
    (hlen : ∀ x ∈ p, x.1.length = n) :
    (∀ x ∈ cleanPoly M p, x.1.length = n) ∧
    (∀ t, (M : Int) ∣ evalR (cleanPoly M p) t - evalR p t) := by
  suffices ∀ (acc : List (List Nat × Nat)),
      (acc.map Prod.fst).Nodup →
      (∀ x ∈ acc, x.1.length = n) →
      (∀ x ∈ p.foldl (insertTerm M) acc, x.1.length = n) ∧
      (∀ t, (M : Int) ∣ evalR (p.foldl (insertTerm M) acc) t - (evalR acc t + evalR p t)) by
    have h := this [] List.nodup_nil (fun _ h => nomatch h)
    simpa [cleanPoly] using h
  induction p with
  | nil =>
    intro acc _ hacc
    exact ⟨hacc, fun t => by simp⟩
  | cons hd tl ih =>
    intro acc hnd hacc
    have hhd : hd.1.length = n := hlen hd List.mem_cons_self
    have htl : ∀ x ∈ tl, x.1.length = n := fun x hx => hlen x (List.mem_cons_of_mem _ hx)
    rcases insertTerm_props n M acc hd hnd hacc hhd with ⟨hnd', hlen', heval'⟩
    rcases ih htl (insertTerm M acc hd) hnd' hlen' with ⟨hlen_f, heval_f⟩
    refine ⟨hlen_f, fun t => ?_⟩
    have h1 := heval_f t
    have h2 := heval' t
    have hrew : evalR (tl.foldl (insertTerm M) (insertTerm M acc hd)) t -
        (evalR acc t + evalR (hd :: tl) t) =
        (evalR (tl.foldl (insertTerm M) (insertTerm M acc hd)) t -
          (evalR (insertTerm M acc hd) t + evalR tl t)) +
        (evalR (insertTerm M acc hd) t - (evalR acc t + (hd.2 : Int) * redCoeff (toSparse hd.1) t)) := by
      simp only [evalR_cons]; ring
    rw [List.foldl_cons, hrew]
    exact dvd_add h1 h2

def ValidPoly (n M : Nat) (p : List (List Nat × Nat)) : Prop :=
  (∀ mc ∈ p, mc.1.length = n) ∧ (∀ t : SparseMon, (M : Int) ∣ evalR p t)

lemma cleanPoly_valid (n M : Nat) (p : List (List Nat × Nat)) (hp : ValidPoly n M p) :
    ValidPoly n M (cleanPoly M p) := by
  rcases cleanPoly_props n M p hp.1 with ⟨hlen, heval⟩
  refine ⟨hlen, fun t => ?_⟩
  have h1 := heval t
  have h2 := hp.2 t
  have : evalR (cleanPoly M p) t = (evalR (cleanPoly M p) t - evalR p t) + evalR p t := by ring
  rw [this]
  exact dvd_add h1 h2

lemma polyAdd_valid (n M : Nat) (p1 p2 : List (List Nat × Nat))
    (h1 : ValidPoly n M p1) (h2 : ValidPoly n M p2) :
    ValidPoly n M (cleanPoly M (p1 ++ p2)) := by
  apply cleanPoly_valid
  refine ⟨?_, ?_⟩
  · intro mc hmc
    rw [List.mem_append] at hmc
    rcases hmc with hm | hm
    · exact h1.1 mc hm
    · exact h2.1 mc hm
  · intro t
    rw [evalR_append]
    exact dvd_add (h1.2 t) (h2.2 t)

lemma polyScale_valid (n M s : Nat) (p : List (List Nat × Nat)) (hp : ValidPoly n M p) :
    ValidPoly n M (cleanPoly M (p.map (fun mc => (mc.1, (s * mc.2) % M)))) := by
  apply cleanPoly_valid
  refine ⟨?_, ?_⟩
  · intro mc hmc
    rcases List.mem_map.mp hmc with ⟨x, hx, rfl⟩
    exact hp.1 x hx
  · intro t
    have hdiff : (M : Int) ∣ evalR (p.map (fun mc => (mc.1, (s * mc.2) % M))) t -
        (s : Int) * evalR p t := by
      unfold evalR
      rw [List.map_map]
      have hmul : (s : Int) * (p.map (fun mc => (mc.2 : Int) * redCoeff (toSparse mc.1) t)).sum =
          (p.map (fun mc => (s : Int) * ((mc.2 : Int) * redCoeff (toSparse mc.1) t))).sum := by
        clear hp
        induction p with
        | nil => simp
        | cons hd tl ih => simp [ih, mul_add]
      rw [hmul]
      have hsub : ∀ (l : List (List Nat × Nat)) (f g : List Nat × Nat → Int),
          (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
        intro l f g
        induction l with
        | nil => simp only [List.map_nil, List.sum_nil, sub_self]
        | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
      rw [hsub]
      apply dvd_list_sum
      intro x _
      simp only [Function.comp_apply]
      have hmod := int_dvd_mod_sub M (s * x.2)
      have hrew : (((s * x.2) % M : Nat) : Int) * redCoeff (toSparse x.1) t -
          (s : Int) * ((x.2 : Int) * redCoeff (toSparse x.1) t) =
          ((((s * x.2) % M : Nat) : Int) - ((s * x.2 : Nat) : Int)) * redCoeff (toSparse x.1) t := by
        push_cast; ring
      rw [hrew]
      exact dvd_mul_of_dvd_left hmod _
    have h2 : (M : Int) ∣ (s : Int) * evalR p t := dvd_mul_of_dvd_right (hp.2 t) _
    have : evalR (p.map (fun mc => (mc.1, (s * mc.2) % M))) t =
        (evalR (p.map (fun mc => (mc.1, (s * mc.2) % M))) t - (s : Int) * evalR p t) +
        (s : Int) * evalR p t := by ring
    rw [this]
    exact dvd_add hdiff h2

-- Degree helper for polyShift
def polyDeg (p : List (List Nat × Nat)) : Nat :=
  p.foldl (fun acc mc => max acc (mc.1.foldl (· + ·) 0)) 0

lemma polyDeg_ge (p : List (List Nat × Nat)) :
    ∀ mc ∈ p, mc.1.foldl (· + ·) 0 ≤ polyDeg p := by
  suffices ∀ (acc : Nat) (l : List (List Nat × Nat)),
      acc ≤ l.foldl (fun a mc => max a (mc.1.foldl (· + ·) 0)) acc ∧
      ∀ mc ∈ l, mc.1.foldl (· + ·) 0 ≤ l.foldl (fun a mc => max a (mc.1.foldl (· + ·) 0)) acc by
    exact (this 0 p).2
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases ih (max acc (hd.1.foldl (· + ·) 0)) with ⟨h1, h2⟩
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro mc hmc
    rcases List.mem_cons.mp hmc with rfl | htl
    · exact le_trans (le_max_right _ _) h1
    · exact h2 mc htl

-- Sum rearrangement helpers
lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih => simp [ih, add_assoc]

lemma listCoeff_nodup_sum (l : SparsePoly) (S : List SparseMon) (g : SparseMon → Int)
    (hnd_l : (l.map Prod.fst).Nodup)
    (hnd_S : S.Nodup)
    (hsub : ∀ x ∈ l, x.1 ∈ S) :
    (l.map (fun tc => tc.2 * g tc.1)).sum = (S.map (fun s => listCoeff l s * g s)).sum := by
  induction l with
  | nil =>
    simp [listCoeff]
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd_l
    have htl_sub : ∀ x ∈ tl, x.1 ∈ S := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hhd_S : hd.1 ∈ S := hsub hd List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, ih hnd_l.2 htl_sub]
    have hsplit : (S.map (fun s => listCoeff (hd :: tl) s * g s)).sum =
        (S.map (fun s => (if hd.1 == s then hd.2 else 0) * g s)).sum +
        (S.map (fun s => listCoeff tl s * g s)).sum := by
      clear ih hnd_l hnd_S hsub htl_sub hhd_S
      induction S with
      | nil => simp
      | cons s ss ihs =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            ihs, listCoeff_cons, add_mul]
        ring
    rw [hsplit]
    congr 1
    clear ih hnd_l htl_sub hsplit hsub
    induction S with
    | nil => cases hhd_S
    | cons s ss ihs =>
      simp only [List.nodup_cons] at hnd_S
      simp only [List.map_cons, List.sum_cons]
      by_cases hs : hd.1 = s
      · subst hs
        have hzero : (ss.map (fun x => (if hd.1 == x then hd.2 else 0) * g x)).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          have hne : hd.1 ≠ x := fun h => hnd_S.1 (h ▸ hx)
          simp [beq_false_of_ne hne]
        rw [beq_self_eq_true]; simp only [ite_true]; rw [hzero, add_zero]
      · have hmem' : hd.1 ∈ ss := by
          rcases List.mem_cons.mp hhd_S with h1 | h2
          · exact absurd h1 hs
          · exact h2
        simp [beq_false_of_ne hs, ihs hnd_S.2 hmem']

lemma sum_swap {α β : Type*} (la : List α) (lb : List β) (f : α → β → Int) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil => simp
  | cons a as iha =>
    simp only [List.map_cons, List.sum_cons, iha]
    clear iha
    induction lb with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ihb]; ring

lemma sum_mul_const {α : Type*} (l : List α) (f : α → Int) (c : Int) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih, add_mul]

lemma const_mul_sum {α : Type*} (l : List α) (f : α → Int) (c : Int) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih, mul_add]

lemma polyShift_valid (n M w : Nat) (p : List (List Nat × Nat))
    (hp : ValidPoly n M p) (hw : w < n) (hdeg : Nat.ble (polyDeg p) 5 = true) :
    ValidPoly n M (cleanPoly M (p.map (fun mc =>
      (List.zipWith (· + ·) mc.1
        ((List.finRange n).map (fun i => if Nat.beq i.val w then 1 else 0)), mc.2)))) := by
  have hdeg5 : polyDeg p ≤ 5 := Nat.le_of_ble_eq_true hdeg
  apply cleanPoly_valid
  refine ⟨?_, ?_⟩
  · intro mc hmc
    rcases List.mem_map.mp hmc with ⟨x, hx, rfl⟩
    simp [List.length_zipWith, hp.1 x hx]
  · intro t
    set S : List SparseMon :=
      (p.flatMap (fun mc => (redSparse (toSparse mc.1)).map Prod.fst)).dedup
    have hnd_S : S.Nodup := List.nodup_dedup _
    have heq : evalR (p.map (fun mc =>
        (List.zipWith (· + ·) mc.1
          ((List.finRange n).map (fun i => if Nat.beq i.val w then 1 else 0)), mc.2))) t =
        (S.map (fun s => evalR p s * redCoeff (insertVar w s) t)).sum := by
      unfold evalR
      rw [List.map_map]
      have hinner : ∀ mc ∈ p,
          (mc.2 : Int) * redCoeff (toSparse (List.zipWith (· + ·) mc.1
            ((List.finRange n).map (fun i => if Nat.beq i.val w then 1 else 0)))) t =
          (S.map (fun s => (mc.2 : Int) * redCoeff (toSparse mc.1) s * redCoeff (insertVar w s) t)).sum := by
        intro mc hmc
        have hlen := hp.1 mc hmc
        rw [toSparse_shift n mc.1 w hlen hw]
        have hsort : (toSparse mc.1).Pairwise (fun x y => x.1 < y.1) := toSparse_pairwise mc.1
        have hsdeg : sparseDeg (toSparse mc.1) ≤ 5 := by
          rw [toSparse_deg]
          exact le_trans (polyDeg_ge p mc hmc) hdeg5
        rw [redCoeff_shift_universal (toSparse mc.1) w t hsort hsdeg]
        rw [foldl_add_eq_sum, zero_add]
        have hsub : ∀ x ∈ redSparse (toSparse mc.1), x.1 ∈ S := by
          intro x hx
          rw [List.mem_dedup]
          exact List.mem_flatMap.mpr ⟨mc, hmc, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
        rw [listCoeff_nodup_sum (redSparse (toSparse mc.1)) S (fun s => redCoeff (insertVar w s) t)
          (redSparse_nodup (toSparse mc.1) hsort) hnd_S hsub]
        rw [const_mul_sum]
        apply congrArg List.sum
        apply List.map_congr_left
        intro s _
        simp only [redCoeff, mul_assoc]
      have hcongr : (p.map (fun mc => (mc.2 : Int) * redCoeff (toSparse (List.zipWith (· + ·) mc.1
          ((List.finRange n).map (fun i => if Nat.beq i.val w then 1 else 0)))) t)).sum =
          (p.map (fun mc => (S.map (fun s => (mc.2 : Int) * redCoeff (toSparse mc.1) s *
            redCoeff (insertVar w s) t)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro mc hmc
        exact hinner mc hmc
      exact hcongr.trans (by
        rw [sum_swap]
        apply congrArg List.sum
        apply List.map_congr_left
        intro s _
        exact sum_mul_const p (fun mc => (mc.2 : Int) * redCoeff (toSparse mc.1) s)
          (redCoeff (insertVar w s) t))
    rw [heq]
    apply dvd_list_sum
    intro s _
    exact dvd_mul_of_dvd_left (hp.2 s) _

-- Vertex and edge axiom validity
lemma vertPoly_valid (n q u : Nat) (hu : u < n) :
    ValidPoly n (q + 2)
      [(((List.finRange n).map (fun i => if Nat.beq i.val u then 5 else 0)), 1 % (q + 2)),
       (List.replicate n 0, q + 1)] := by
  refine ⟨?_, ?_⟩
  · intro mc hmc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmc
    rcases hmc with rfl | rfl <;> simp
  · intro t
    simp only [evalR_cons, evalR_nil, add_zero]
    rw [toSparse_unitMon n u 5 hu (by omega), toSparse_replicate_zero]
    have h1 : redCoeff [(u, 5)] t = redCoeff [] t := by
      simp [redCoeff, redSparse, ruleTable, instantiate, listCoeff]
    have hmod : 1 % (q + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, hmod]
    refine ⟨redCoeff [] t, ?_⟩
    push_cast; ring

lemma adjNat_ne (n : Nat) (adj : Fin n → Fin n → Bool)
    (hloopless : ∀ u : Fin n, adj u u = false) (u v : Nat)
    (h : (List.finRange n).foldl (fun ok1 i =>
      if Nat.beq i.val u then
        (List.finRange n).foldl (fun ok2 j =>
          if Nat.beq j.val v then adj i j else ok2) ok1
      else ok1) false = true) : u ≠ v := by
  intro huv
  subst huv
  suffices ∀ (l : List (Fin n)) (ok : Bool), ok = false →
      l.foldl (fun ok1 i =>
        if Nat.beq i.val u then
          (List.finRange n).foldl (fun ok2 j =>
            if Nat.beq j.val u then adj i j else ok2) ok1
        else ok1) ok = false by
    rw [this (List.finRange n) false rfl] at h
    exact Bool.noConfusion h
  intro l
  induction l with
  | nil => intro ok hok; exact hok
  | cons i tl ih =>
    intro ok hok
    simp only [List.foldl_cons]
    apply ih
    by_cases hiu : i.val = u
    · simp only [hiu, Nat.beq_refl, ite_true]
      suffices ∀ (l2 : List (Fin n)) (ok2 : Bool), ok2 = false →
          l2.foldl (fun ok2 j => if Nat.beq j.val u then adj i j else ok2) ok2 = false by
        exact this (List.finRange n) ok hok
      intro l2
      induction l2 with
      | nil => intro ok2 hok2; exact hok2
      | cons j tl2 ih2 =>
        intro ok2 hok2
        simp only [List.foldl_cons]
        apply ih2
        by_cases hju : j.val = u
        · have hij : i = j := Fin.ext (hiu.trans hju.symm)
          subst hij
          simp [hju, hloopless]
        · simp [natBeq_false_of_ne hju, hok2]
    · simp [natBeq_false_of_ne hiu, hok]

lemma edgePoly_evalR_zero (n u v : Nat) (hu : u < n) (hv : v < n) (huv : u ≠ v) (t : SparseMon) :
    evalR
      [(((List.finRange n).map (fun i => if Nat.beq i.val u then 4 else 0)), 1),
       (List.zipWith (· + ·)
         ((List.finRange n).map (fun i => if Nat.beq i.val u then 3 else 0))
         ((List.finRange n).map (fun i => if Nat.beq i.val v then 1 else 0)), 1),
       (List.zipWith (· + ·)
         ((List.finRange n).map (fun i => if Nat.beq i.val u then 2 else 0))
         ((List.finRange n).map (fun i => if Nat.beq i.val v then 2 else 0)), 1),
       (List.zipWith (· + ·)
         ((List.finRange n).map (fun i => if Nat.beq i.val u then 1 else 0))
         ((List.finRange n).map (fun i => if Nat.beq i.val v then 3 else 0)), 1),
       (((List.finRange n).map (fun i => if Nat.beq i.val v then 4 else 0)), 1)] t = 0 := by
  simp only [evalR_cons, evalR_nil, Nat.cast_one, one_mul, add_zero]
  rw [toSparse_unitMon n u 4 hu (by omega),
      toSparse_unitMon n v 4 hv (by omega),
      toSparse_twoUnits n u v 3 1 hu hv huv (by omega) (by omega),
      toSparse_twoUnits n u v 2 2 hu hv huv (by omega) (by omega),
      toSparse_twoUnits n u v 1 3 hu hv huv (by omega) (by omega)]
  by_cases hlt : u < v
  · simp only [hlt, ite_true]
    simp only [redCoeff, redSparse, ruleTable, instantiate, listCoeff, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.foldl]
    split_ifs <;> ring
  · simp only [hlt, ite_false]
    simp only [redCoeff, redSparse, ruleTable, instantiate, listCoeff, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.foldl]
    split_ifs <;> ring

lemma edgePoly_valid (n M u v : Nat) (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    ValidPoly n M (cleanPoly M
      [(((List.finRange n).map (fun i => if Nat.beq i.val u then 4 else 0)), 1),
       (List.zipWith (· + ·)
         ((List.finRange n).map (fun i => if Nat.beq i.val u then 3 else 0))
         ((List.finRange n).map (fun i => if Nat.beq i.val v then 1 else 0)), 1),
       (List.zipWith (· + ·)
         ((List.finRange n).map (fun i => if Nat.beq i.val u then 2 else 0))
         ((List.finRange n).map (fun i => if Nat.beq i.val v then 2 else 0)), 1),
       (List.zipWith (· + ·)
         ((List.finRange n).map (fun i => if Nat.beq i.val u then 1 else 0))
         ((List.finRange n).map (fun i => if Nat.beq i.val v then 3 else 0)), 1),
       (((List.finRange n).map (fun i => if Nat.beq i.val v then 4 else 0)), 1)]) := by
  apply cleanPoly_valid
  refine ⟨?_, fun t => by rw [edgePoly_evalR_zero n u v hu hv huv t]; exact dvd_zero _⟩
  intro mc hmc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmc
  rcases hmc with rfl | rfl | rfl | rfl | rfl <;> simp

-- ============================================================
-- Section 5: polyCoeff contradiction & trace induction
-- ============================================================

def polyCoeff (M : Nat) (p : List (List Nat × Nat)) (mon : List Nat) : Nat :=
  p.foldl (fun acc mc => if listEq mc.1 mon then (acc + mc.2) % M else acc) 0

def rawCoeff (p : List (List Nat × Nat)) (mon : List Nat) : Int :=
  (p.map (fun mc => if mc.1 = mon then (mc.2 : Int) else 0)).sum

lemma polyCoeff_mod_rawCoeff (M : Nat) (p : List (List Nat × Nat)) (mon : List Nat) :
    (M : Int) ∣ (polyCoeff M p mon : Int) - rawCoeff p mon := by
  unfold polyCoeff rawCoeff
  suffices ∀ (acc : Nat),
      (M : Int) ∣ ((p.foldl (fun (a : Nat) mc => if listEq mc.1 mon then (a + mc.2) % M else a) acc : Nat) : Int) -
        ((acc : Int) + (p.map (fun mc => if mc.1 = mon then (mc.2 : Int) else 0)).sum) by
    simpa using this 0
  induction p with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases h : hd.1 = mon
    · have hleq : listEq hd.1 mon = true := (listEq_eq_true _ _).mpr h
      rw [hleq]
      simp only [ite_true, h]
      have h1 := ih ((acc + hd.2) % M)
      have h2 := int_dvd_mod_sub M (acc + hd.2)
      have hrew : ((tl.foldl (fun (a : Nat) mc => if listEq mc.1 mon then (a + mc.2) % M else a) ((acc + hd.2) % M) : Nat) : Int) -
          ((acc : Int) + ((hd.2 : Int) + (tl.map (fun mc => if mc.1 = mon then (mc.2 : Int) else 0)).sum)) =
          (((tl.foldl (fun (a : Nat) mc => if listEq mc.1 mon then (a + mc.2) % M else a) ((acc + hd.2) % M) : Nat) : Int) -
            ((((acc + hd.2) % M : Nat) : Int) +
            (tl.map (fun mc => if mc.1 = mon then (mc.2 : Int) else 0)).sum)) +
          ((((acc + hd.2) % M : Nat) : Int) - ((acc + hd.2 : Nat) : Int)) := by push_cast; ring
      rw [hrew]
      exact dvd_add h1 h2
    · have hleq : listEq hd.1 mon = false := by
        cases hb : listEq hd.1 mon
        · rfl
        · exact absurd ((listEq_eq_true _ _).mp hb) h
      simp only [hleq, ite_false, h, zero_add]
      exact ih acc

lemma evalR_group_by_keys (p : List (List Nat × Nat)) (keys : List (List Nat)) (f : List Nat → Int)
    (hnd : keys.Nodup) (hsub : ∀ mc ∈ p, mc.1 ∈ keys) :
    (p.map (fun mc => (mc.2 : Int) * f mc.1)).sum =
    (keys.map (fun k => rawCoeff p k * f k)).sum := by
  induction p with
  | nil => simp [rawCoeff]
  | cons hd tl ih =>
    have hhd : hd.1 ∈ keys := hsub hd List.mem_cons_self
    have htl : ∀ mc ∈ tl, mc.1 ∈ keys := fun mc h => hsub mc (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.sum_cons, ih htl]
    have hsplit : (keys.map (fun k => rawCoeff (hd :: tl) k * f k)).sum =
        (keys.map (fun k => (if hd.1 = k then (hd.2 : Int) else 0) * f k)).sum +
        (keys.map (fun k => rawCoeff tl k * f k)).sum := by
      clear ih hnd hsub hhd htl
      have hrc : ∀ k, rawCoeff (hd :: tl) k = (if hd.1 = k then (hd.2 : Int) else 0) + rawCoeff tl k := fun _ => rfl
      induction keys with
      | nil => simp
      | cons k ks ihk =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            ihk, hrc, add_mul]
        ring
    rw [hsplit]
    congr 1
    clear ih hsub htl hsplit
    induction keys with
    | nil => cases hhd
    | cons k ks ihk =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hk : hd.1 = k
      · subst hk
        have hzero : (ks.map (fun x => (if hd.1 = x then (hd.2 : Int) else 0) * f x)).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          have hne : hd.1 ≠ x := fun h => hnd.1 (h ▸ hx)
          simp [hne]
        simp only [ite_true]; rw [hzero, add_zero]
      · have hmem' : hd.1 ∈ ks := by
          rcases List.mem_cons.mp hhd with h1 | h2
          · exact absurd h1 hk
          · exact h2
        simp [hk, ihk hnd.2 hmem']

lemma validPoly_not_one (n q : Nat) (p : List (List Nat × Nat))
    (hp : ValidPoly n (q + 2) p)
    (hone : ∀ mon : List Nat, mon.length = n →
      polyCoeff (q + 2) p mon = if listEq mon (List.replicate n 0) then 1 % (q + 2) else 0) :
    False := by
  set M : Nat := q + 2
  set z : List Nat := List.replicate n 0
  set keys : List (List Nat) := (z :: p.map Prod.fst).dedup
  have hnd : keys.Nodup := List.nodup_dedup _
  have hsub : ∀ mc ∈ p, mc.1 ∈ keys := by
    intro mc hmc
    rw [List.mem_dedup]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨mc, hmc, rfl⟩)
  have hz_mem : z ∈ keys := by rw [List.mem_dedup]; exact List.mem_cons_self
  have hkeys_len : ∀ k ∈ keys, k.length = n := by
    intro k hk
    rw [List.mem_dedup, List.mem_cons] at hk
    rcases hk with rfl | hk
    · simp [z]
    · rcases List.mem_map.mp hk with ⟨mc, hmc, rfl⟩
      exact hp.1 mc hmc
  have heval : evalR p [] = (keys.map (fun k => rawCoeff p k * redCoeff (toSparse k) [])).sum :=
    evalR_group_by_keys p keys (fun k => redCoeff (toSparse k) []) hnd hsub
  have hdvd_sub : (M : Int) ∣ evalR p [] - 1 := by
    rw [heval]
    have h1_eq : (1 : Int) = (keys.map (fun k => if k = z then (1 : Int) else 0)).sum := by
      clear heval hp hone hsub hkeys_len
      clear_value keys
      induction keys with
      | nil => cases hz_mem
      | cons k ks ihk =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases hk : k = z
        · subst hk
          have hzero : (ks.map (fun x => if x = z then (1 : Int) else 0)).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            have hne : x ≠ z := fun h => hnd.1 (h ▸ hx)
            simp [hne]
          simp only [ite_true]; rw [hzero, add_zero]
        · have hmem' : z ∈ ks := by
            rcases List.mem_cons.mp hz_mem with h1 | h2
            · exact absurd h1.symm hk
            · exact h2
          simp only [hk, ite_false, zero_add]
          exact ihk hnd.2 hmem'
    rw [h1_eq]
    have hsub_sum : ∀ (l : List (List Nat)) (f g : List Nat → Int),
        (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hsub_sum]
    apply dvd_list_sum
    intro k hk
    have hpc := polyCoeff_mod_rawCoeff M p k
    have hval := hone k (hkeys_len k hk)
    by_cases hkz : k = z
    · subst hkz
      have hleq : listEq z z = true := (listEq_eq_true _ _).mpr rfl
      have hmod1 : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hleq, ite_true, hmod1] at hval
      rw [hval] at hpc
      have hred : redCoeff (toSparse z) [] = 1 := by
        simp [z, toSparse_replicate_zero, redCoeff, redSparse, ruleTable, listCoeff]
      simp only [ite_true, hred, mul_one]
      exact dvd_neg.mp (by simpa [neg_sub] using hpc)
    · have hleq : listEq k z = false := by
        cases hb : listEq k z
        · rfl
        · exact absurd ((listEq_eq_true _ _).mp hb) hkz
      simp only [hleq, Bool.false_eq_true, ite_false] at hval
      rw [hval] at hpc
      simp only [Nat.cast_zero, zero_sub, dvd_neg] at hpc
      simp only [hkz, ite_false, sub_zero]
      exact dvd_mul_of_dvd_left hpc _
  have hdvd_0 : (M : Int) ∣ evalR p [] := hp.2 []
  have hdvd_1 : (M : Int) ∣ (1 : Int) := by
    have : (1 : Int) = evalR p [] - (evalR p [] - 1) := by ring
    rw [this]
    exact dvd_sub hdvd_0 hdvd_sub
  have hle := Int.le_of_dvd (by norm_num) hdvd_1
  omega

lemma array_getD_push {α : Type*} (arr : Array α) (v d : α) (idx : Nat) :
    (arr.push v).getD idx d = if idx = arr.size then v else arr.getD idx d := by
  simp only [Array.getD, Array.size_push]
  by_cases h1 : idx < arr.size
  · have hne : idx ≠ arr.size := by omega
    have hlt : idx < arr.size + 1 := by omega
    simp [h1, hne, hlt, Array.getElem_push_lt h1]
  · by_cases h2 : idx = arr.size
    · subst h2
      simp [Array.getElem_push_eq]
    · have hge : ¬ idx < arr.size + 1 := by omega
      simp [h1, h2, hge]

end PC5ColDeg6

theorem t_4b30928b10a6 :
    open PEqualNP.ProofComplexity.Frege in
    ∀ (n q : Nat),
      let M : Nat := q + 2
      let neg1 : Nat := q + 1
      ∀ (adj : Fin n → Fin n → Bool),
        (∀ u : Fin n, adj u u = false) →
        ∀ (steps : List (Nat × Nat × Nat × Nat × Nat)),
          let zeroMon : List Nat := List.replicate n 0
          let unitMon (idx e : Nat) : List Nat :=
            (List.finRange n).map (fun i => if Nat.beq i.val idx then e else 0)
          let listEq (a b : List Nat) : Bool :=
            Nat.beq a.length b.length &&
              (List.zipWith Nat.beq a b).foldl (fun acc ok => acc && ok) true
          let insertTerm (acc : List (List Nat × Nat)) (mc : List Nat × Nat) :
              List (List Nat × Nat) :=
            let res := acc.foldl (fun st item =>
              if listEq item.1 mc.1 then (true, (item.1, (item.2 + mc.2) % M) :: st.2)
              else (st.1, item :: st.2)) (false, [])
            let out := if res.1 then res.2 else (mc.1, mc.2 % M) :: res.2
            out.filter (fun item => !(Nat.beq item.2 0))
          let cleanPoly (p : List (List Nat × Nat)) : List (List Nat × Nat) :=
            p.foldl insertTerm []
          let polyAdd (p1 p2 : List (List Nat × Nat)) : List (List Nat × Nat) :=
            cleanPoly (p1 ++ p2)
          let polyScale (s : Nat) (p : List (List Nat × Nat)) : List (List Nat × Nat) :=
            cleanPoly (p.map (fun mc => (mc.1, (s * mc.2) % M)))
          let polyShift (w : Nat) (p : List (List Nat × Nat)) : List (List Nat × Nat) :=
            cleanPoly (p.map (fun mc => (List.zipWith (· + ·) mc.1 (unitMon w 1), mc.2)))
          let polyDeg (p : List (List Nat × Nat)) : Nat :=
            p.foldl (fun acc mc => max acc (mc.1.foldl (· + ·) 0)) 0
          let polyCoeff (p : List (List Nat × Nat)) (mon : List Nat) : Nat :=
            p.foldl (fun acc mc => if listEq mc.1 mon then (acc + mc.2) % M else acc) 0
          let vertPoly (u : Nat) : List (List Nat × Nat) :=
            [(unitMon u 5, 1 % M), (zeroMon, neg1)]
          let edgePoly (u v : Nat) : List (List Nat × Nat) :=
            cleanPoly
              [(unitMon u 4, 1),
               (List.zipWith (· + ·) (unitMon u 3) (unitMon v 1), 1),
               (List.zipWith (· + ·) (unitMon u 2) (unitMon v 2), 1),
               (List.zipWith (· + ·) (unitMon u 1) (unitMon v 3), 1),
               (unitMon v 4, 1)]
          let adjNat (u v : Nat) : Bool :=
            (List.finRange n).foldl (fun ok1 i =>
              if Nat.beq i.val u then
                (List.finRange n).foldl (fun ok2 j =>
                  if Nat.beq j.val v then adj i j else ok2) ok1
              else ok1) false
          let runTrace : Bool × Array (List (List Nat × Nat)) :=
            steps.foldl (fun st step =>
              let ok := st.1
              let lines := st.2
              let tag := step.1
              let a := step.2.1
              let b := step.2.2.1
              let c := step.2.2.2.1
              let d := step.2.2.2.2
              if Nat.beq tag 0 then
                (ok && Nat.blt a n, lines.push (vertPoly a))
              else if Nat.beq tag 1 then
                (ok && Nat.blt a n && Nat.blt b n && adjNat a b, lines.push (edgePoly a b))
              else if Nat.beq tag 2 then
                let p1 := lines.getD a []
                let p2 := lines.getD b []
                (ok && Nat.blt a lines.size && Nat.blt b lines.size,
                 lines.push (polyAdd (polyScale c p1) (polyScale d p2)))
              else
                let p1 := lines.getD a []
                (ok && Nat.blt a lines.size && Nat.blt b n && Nat.ble (polyDeg p1) 5,
                 lines.push (polyShift b p1))) (true, #[])
          runTrace.1 = true →
          ∀ idx : Nat, idx < runTrace.2.size →
            ¬ (∀ mon : List Nat, mon.length = n →
              polyCoeff (runTrace.2.getD idx []) mon = if listEq mon zeroMon then 1 % M else 0) := by
  intro n q M neg1 adj hloopless steps zeroMon unitMon listEq insertTerm cleanPoly
    polyAdd polyScale polyShift polyDeg polyCoeff vertPoly edgePoly adjNat
  have hinv : ∀ (st : Bool × Array (List (List Nat × Nat))),
      (st.1 = true → ∀ i < st.2.size, PC5ColDeg6.ValidPoly n M (st.2.getD i [])) →
      let res := steps.foldl (fun st step =>
        let ok := st.1
        let lines := st.2
        let tag := step.1
        let a := step.2.1
        let b := step.2.2.1
        let c := step.2.2.2.1
        let d := step.2.2.2.2
        if Nat.beq tag 0 then
          (ok && Nat.blt a n, lines.push (vertPoly a))
        else if Nat.beq tag 1 then
          (ok && Nat.blt a n && Nat.blt b n && adjNat a b, lines.push (edgePoly a b))
        else if Nat.beq tag 2 then
          let p1 := lines.getD a []
          let p2 := lines.getD b []
          (ok && Nat.blt a lines.size && Nat.blt b lines.size,
           lines.push (polyAdd (polyScale c p1) (polyScale d p2)))
        else
          let p1 := lines.getD a []
          (ok && Nat.blt a lines.size && Nat.blt b n && Nat.ble (polyDeg p1) 5,
           lines.push (polyShift b p1))) st
      res.1 = true → ∀ i < res.2.size, PC5ColDeg6.ValidPoly n M (res.2.getD i []) := by
    induction steps with
    | nil => intro st hst; exact hst
    | cons step rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      apply ih
      intro hok' i hi
      by_cases ht0 : Nat.beq step.1 0 = true
      · simp only [ht0, ite_true, Bool.and_eq_true] at hok' hi ⊢
        rw [PC5ColDeg6.array_getD_push]
        split_ifs with heq
        · exact PC5ColDeg6.vertPoly_valid n q step.2.1 (Nat.blt_eq.mp hok'.2)
        · rw [Array.size_push] at hi
          exact hst hok'.1 i (by omega)
      · have ht0f : Nat.beq step.1 0 = false := Bool.eq_false_iff.mpr ht0
        simp only [ht0f, Bool.false_eq_true, ite_false] at hok' hi ⊢
        by_cases ht1 : Nat.beq step.1 1 = true
        · simp only [ht1, ite_true, Bool.and_eq_true] at hok' hi ⊢
          rw [PC5ColDeg6.array_getD_push]
          split_ifs with heq
          · have ha : step.2.1 < n := Nat.blt_eq.mp hok'.1.1.2
            have hb : step.2.2.1 < n := Nat.blt_eq.mp hok'.1.2
            have hne : step.2.1 ≠ step.2.2.1 :=
              PC5ColDeg6.adjNat_ne n adj hloopless step.2.1 step.2.2.1 hok'.2
            exact PC5ColDeg6.edgePoly_valid n M step.2.1 step.2.2.1 ha hb hne
          · rw [Array.size_push] at hi
            exact hst hok'.1.1.1 i (by omega)
        · have ht1f : Nat.beq step.1 1 = false := Bool.eq_false_iff.mpr ht1
          simp only [ht1f, Bool.false_eq_true, ite_false] at hok' hi ⊢
          by_cases ht2 : Nat.beq step.1 2 = true
          · simp only [ht2, ite_true, Bool.and_eq_true] at hok' hi ⊢
            rw [PC5ColDeg6.array_getD_push]
            split_ifs with heq
            · have hp1 := hst hok'.1.1 step.2.1 (Nat.blt_eq.mp hok'.1.2)
              have hp2 := hst hok'.1.1 step.2.2.1 (Nat.blt_eq.mp hok'.2)
              exact PC5ColDeg6.polyAdd_valid n M _ _
                (PC5ColDeg6.polyScale_valid n M step.2.2.2.1 _ hp1)
                (PC5ColDeg6.polyScale_valid n M step.2.2.2.2 _ hp2)
            · rw [Array.size_push] at hi
              exact hst hok'.1.1 i (by omega)
          · have ht2f : Nat.beq step.1 2 = false := Bool.eq_false_iff.mpr ht2
            simp only [ht2f, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hok' hi ⊢
            rw [PC5ColDeg6.array_getD_push]
            split_ifs with heq
            · have hp1 := hst hok'.1.1.1 step.2.1 (Nat.blt_eq.mp hok'.1.1.2)
              have hb : step.2.2.1 < n := Nat.blt_eq.mp hok'.1.2
              exact PC5ColDeg6.polyShift_valid n M step.2.2.1 _ hp1 hb hok'.2
            · rw [Array.size_push] at hi
              exact hst hok'.1.1.1 i (by omega)
  intro runTrace hok idx hidx hone
  have hvalid : PC5ColDeg6.ValidPoly n M (runTrace.2.getD idx []) :=
    hinv (true, #[]) (fun _ i hi => by simp at hi) hok idx hidx
  exact PC5ColDeg6.validPoly_not_one n q (runTrace.2.getD idx []) hvalid hone


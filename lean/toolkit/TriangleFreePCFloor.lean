import Mathlib

/-!
# TriangleFreePCFloor — Universal triangle-free degree-4 floor for dynamic non-abelian S_3 reflection PC over ZMod 2

Row: 79e329e61e52 (L2 t0 r1 90p, owner lead-equal).
Brick: `TriangleFreePCFloor` (parity-decoupled coefficient-functional witness for degree-3 reflection PC over `ZMod 2`).
Quoted source: hub task 79e329e61e52 statement (dynamic non-abelian S_3 reflection Polynomial Calculus over `ZMod 2`,
extending static floor og-560801e7f2ee).

## DMP / PDL IM Frame
- COUNT: 1 finite simple graph `G : SimpleGraph V` (`[Fintype V] [DecidableEq V]`), 1 triangle-free hypothesis,
  4 linear coefficient equations defining the additive subspace `S : Set (FreeAlgebra (ZMod 2) V)`, 7 conjuncts to prove.
- WHY-LINKS:
  1. `FreeAlgebra.equivMonoidAlgebraFreeMonoid` exposes exact word coefficients `coeff p w : ZMod 2` with
     additive linearity and explicit multiplication on generators `ι v`.
  2. Even-length equations (1)-(3) pin the degree-0 and degree-2 part of `p ∈ S` to the span of `v^2 - 1`
     and `uv + vu - 1` (`G.Adj u v`), forcing `1 ∉ S`.
  3. Odd-length equation (4) uses a palindrome-symmetric map `triVal G t : V → V → V → ZMod 2` satisfying
     `triVal G t w v v = delta w t` and `triVal G t w u v + triVal G t w v u = delta w t` for `G.Adj u v`;
     on 3 distinct vertices `{a, b, c}`, triangle-freeness leaves at most 2 induced edges, so the edge-sum
     constraints never form an odd cycle.
  4. For degree ≤ 2 `p ∈ S`, equation (4) kills the degree-1 part `c1`, so `x_w * p` and `p * x_w` have zero
     even-length part and satisfy equation (4) by pairing `(u, v)` with `(v, u)` over `G.Adj u v`.
- TICKS: 1 injective index `idx : V → ℕ` (via `Fintype.equivFin V`), 1 closed-form `triVal`, 4 coefficient predicates,
  1 main theorem `t_79e329e61e52`.
- BREAK: If `G` contains a triangle `(u, v, w)`, then the 3 induced edge constraints
  `p_u + p_v = [w = t]`, `p_v + p_w = [u = t]`, `p_w + p_u = [v = t]` sum to `0 = 1` in `ZMod 2` for `t ∈ {u, v, w}`,
  breaking `triVal` (matching the known degree-3 refutation on K_4, W_5, Moser).
- GG: SAY (subspace `S` exists), COUNT (7 conjuncts), ANSWER (proved for all finite triangle-free `G`).
-/

namespace TriangleFreePCFloor

open scoped BigOperators

section Coeff

variable {V : Type}

/-- Linear word-coefficient extraction on `FreeAlgebra (ZMod 2) V`. -/
noncomputable def coeff (p : FreeAlgebra (ZMod 2) V) (l : List V) : ZMod 2 :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff (FreeMonoid.ofList l)

lemma coeff_zero (l : List V) : coeff (0 : FreeAlgebra (ZMod 2) V) l = 0 := by
  simp [coeff]

lemma coeff_add (p q : FreeAlgebra (ZMod 2) V) (l : List V) :
    coeff (p + q) l = coeff p l + coeff q l := by
  simp [coeff]

lemma coeff_sub (p q : FreeAlgebra (ZMod 2) V) (l : List V) :
    coeff (p - q) l = coeff p l - coeff q l := by
  simp [coeff]

lemma coeff_smul (r : ZMod 2) (p : FreeAlgebra (ZMod 2) V) (l : List V) :
    coeff (r • p) l = r * coeff p l := by
  simp [coeff]

lemma coeff_sum {α : Type*} (s : Finset α) (g : α → FreeAlgebra (ZMod 2) V) (l : List V) :
    coeff (∑ x ∈ s, g x) l = ∑ x ∈ s, coeff (g x) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, coeff_add, ih]

lemma equiv_one :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (1 : FreeAlgebra (ZMod 2) V) =
      MonoidAlgebra.single (1 : FreeMonoid V) (1 : ZMod 2) := by
  rw [map_one]
  rfl

lemma equiv_ι (v : V) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι (ZMod 2) v) =
      MonoidAlgebra.single (FreeMonoid.of v) (1 : ZMod 2) := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

lemma coeff_one [DecidableEq V] (l : List V) :
    coeff (1 : FreeAlgebra (ZMod 2) V) l = if l = [] then 1 else 0 := by
  classical
  unfold coeff
  rw [equiv_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h : ((1 : FreeMonoid V) = FreeMonoid.ofList l) ↔ l = [] := by
    constructor
    · intro h1
      have := congrArg FreeMonoid.toList h1
      simpa using this.symm
    · intro h1
      subst h1
      rfl
  by_cases hl : l = []
  · simp only [hl, h.mpr hl, ite_true]
  · simp only [hl, mt h.mp hl, ite_false]

lemma coeff_ι [DecidableEq V] (v : V) (l : List V) :
    coeff (FreeAlgebra.ι (ZMod 2) v) l = if l = [v] then 1 else 0 := by
  classical
  unfold coeff
  rw [equiv_ι, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h : (FreeMonoid.of v = FreeMonoid.ofList l) ↔ l = [v] := by
    constructor
    · intro h1
      have := congrArg FreeMonoid.toList h1
      simpa using this.symm
    · intro h1
      subst h1
      rfl
  by_cases hl : l = [v]
  · simp only [hl, h.mpr hl, ite_true]
  · simp only [hl, mt h.mp hl, ite_false]

lemma coeff_ι_mul_ι [DecidableEq V] (u v : V) (l : List V) :
    coeff (FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v) l =
      if l = [u, v] then 1 else 0 := by
  classical
  unfold coeff
  rw [map_mul, equiv_ι, equiv_ι, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h : (FreeMonoid.of u * FreeMonoid.of v = FreeMonoid.ofList l) ↔ l = [u, v] := by
    constructor
    · intro h1
      have := congrArg FreeMonoid.toList h1
      simpa using this.symm
    · intro h1
      subst h1
      rfl
  by_cases hl : l = [u, v]
  · simp only [hl, h.mpr hl, ite_true]
  · simp only [hl, mt h.mp hl, ite_false]

lemma coeff_ι_sq [DecidableEq V] (v : V) (l : List V) :
    coeff (FreeAlgebra.ι (ZMod 2) v ^ 2) l = if l = [v, v] then 1 else 0 := by
  rw [sq]
  exact coeff_ι_mul_ι v v l

lemma coeff_ι_mul_ι_mul_ι [DecidableEq V] (u v w : V) (l : List V) :
    coeff (FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) w) l =
      if l = [u, v, w] then 1 else 0 := by
  classical
  unfold coeff
  rw [map_mul, map_mul, equiv_ι, equiv_ι, equiv_ι,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, mul_one,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h : (FreeMonoid.of u * FreeMonoid.of v * FreeMonoid.of w = FreeMonoid.ofList l) ↔ l = [u, v, w] := by
    constructor
    · intro h1
      have := congrArg FreeMonoid.toList h1
      simpa using this.symm
    · intro h1
      subst h1
      rfl
  by_cases hl : l = [u, v, w]
  · simp only [hl, h.mpr hl, ite_true]
  · simp only [hl, mt h.mp hl, ite_false]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

end Coeff

section Witness

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Kronecker delta in `ZMod 2`. -/
def delta (a b : V) : ZMod 2 := if a = b then 1 else 0

/-- An injective linear index on `V` from `Fintype.equivFin V`. -/
noncomputable def idx (v : V) : ℕ := (Fintype.equivFin V v).val

omit [DecidableEq V] in
lemma idx_ne_of_ne {u v : V} (h : u ≠ v) : idx u ≠ idx v := by
  intro heq
  apply h
  apply (Fintype.equivFin V).injective
  exact Fin.ext heq

/-- Palindrome-symmetric degree-3 functional value `f_t(a, b, c)` for a triangle-free graph `G`. -/
noncomputable def triVal (G : SimpleGraph V) (t a b c : V) : ZMod 2 :=
  by
    classical
    exact
      if a = b ∧ b = c then delta a t
      else if b = c then delta a t
      else if a = b then delta c t
      else if a = c then delta a t + delta b t
      else
        if G.Adj a c then
          if G.Adj b a ∧ G.Adj b c then 0
          else if G.Adj b a then delta c t
          else if G.Adj b c then delta a t
          else 0
        else
          if G.Adj b a ∧ G.Adj b c then 0
          else if G.Adj b a then if idx b < idx a then delta c t else 0
          else if G.Adj b c then if idx b < idx c then delta a t else 0
          else 0

lemma triVal_symm (G : SimpleGraph V) (t a b c : V) :
    triVal G t a b c = triVal G t c b a := by
  classical
  unfold triVal
  by_cases h1 : a = b ∧ b = c
  · rcases h1 with ⟨rfl, rfl⟩
    simp
  · by_cases hbc : b = c
    · subst hbc
      have hab : a ≠ b := fun h => h1 ⟨h, rfl⟩
      simp [hab, Ne.symm hab]
    · by_cases hab : a = b
      · subst hab
        simp [hbc, Ne.symm hbc]
      · by_cases hac : a = c
        · subst hac
          simp [hab, Ne.symm hab]
        · have hcb : c ≠ b := Ne.symm hbc
          have hba : b ≠ a := Ne.symm hab
          have hca : c ≠ a := Ne.symm hac
          simp only [hbc, hab, hac, hcb, hba, hca, and_false, ite_false]
          have hsym : G.Adj a c ↔ G.Adj c a := G.adj_comm a c
          by_cases hGac : G.Adj a c
          · have hGca : G.Adj c a := hsym.mp hGac
            simp only [hGac, hGca, ite_true]
            by_cases hba_adj : G.Adj b a <;> by_cases hbc_adj : G.Adj b c <;>
              simp [hba_adj, hbc_adj]
          · have hGca : ¬ G.Adj c a := fun h => hGac (hsym.mpr h)
            simp only [hGac, hGca, ite_false]
            by_cases hba_adj : G.Adj b a <;> by_cases hbc_adj : G.Adj b c <;>
              simp [hba_adj, hbc_adj]

lemma triVal_sq (G : SimpleGraph V) (t w v : V) :
    triVal G t w v v = delta w t := by
  classical
  unfold triVal
  by_cases h : w = v <;> simp [h]

lemma triVal_edge (G : SimpleGraph V)
    (htf : ∀ u v w : V, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u))
    (t w u v : V) (huv : G.Adj u v) :
    triVal G t w u v + triVal G t w v u = delta w t := by
  classical
  have hne : u ≠ v := G.ne_of_adj huv
  have hvu : G.Adj v u := (G.adj_comm u v).mp huv
  by_cases hwu : w = u
  · subst hwu
    unfold triVal
    simp [hne, Ne.symm hne]
    rw [add_comm (delta w t) (delta v t), ← add_assoc, zmod2_add_self, zero_add]
  · by_cases hwv : w = v
    · subst hwv
      unfold triVal
      simp [hne, Ne.symm hne]
      rw [add_assoc, zmod2_add_self, add_zero]
    · have hvw : v ≠ w := Ne.symm hwv
      have hvne : v ≠ u := Ne.symm hne
      have h_no_both : ¬ (G.Adj u w ∧ G.Adj v w) := by
        intro ⟨huw_adj, hvw_adj⟩
        exact htf u v w ⟨huv, hvw_adj, (G.adj_comm u w).mp huw_adj⟩
      have hwu_sym : G.Adj w u ↔ G.Adj u w := G.adj_comm w u
      have hwv_sym : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
      unfold triVal
      simp only [hwu, hwv, hne, hvne, and_self, ite_false]
      by_cases hGwv : G.Adj w v
      · have hvw_adj : G.Adj v w := hwv_sym.mp hGwv
        have hGwu : ¬ G.Adj w u := fun h => h_no_both ⟨hwu_sym.mp h, hvw_adj⟩
        have huw_not : ¬ G.Adj u w := fun h => h_no_both ⟨h, hvw_adj⟩
        simp [hGwv, hGwu, huw_not, hvw_adj, huv, hvu]
      · have hvw_not : ¬ G.Adj v w := fun h => hGwv (hwv_sym.mpr h)
        by_cases hGwu : G.Adj w u
        · have huw_adj : G.Adj u w := hwu_sym.mp hGwu
          simp [hGwv, hGwu, huw_adj, hvw_not, huv, hvu]
        · have huw_not : ¬ G.Adj u w := fun h => hGwu (hwu_sym.mpr h)
          simp only [hGwv, hGwu, huw_not, hvw_not, huv, hvu, and_true, ite_false, ite_true]
          have hidx_ne : idx u ≠ idx v := idx_ne_of_ne hne
          rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
          · have hnot : ¬ idx v < idx u := not_lt_of_gt hlt
            simp [hlt, hnot]
          · have hnot : ¬ idx u < idx v := not_lt_of_gt hgt
            simp [hgt, hnot]

/-- The even-degree functional `Φ_0`. -/
noncomputable def phi0 (G : SimpleGraph V) (p : FreeAlgebra (ZMod 2) V) : ZMod 2 :=
  by
    classical
    exact coeff p [] + ∑ v : V, coeff p [v, v] +
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then coeff p [u, v] else 0

/-- The odd-degree functional `Φ_1`, indexed by target vertex `t : V`. -/
noncomputable def phi1 (G : SimpleGraph V) (p : FreeAlgebra (ZMod 2) V) (t : V) : ZMod 2 :=
  coeff p [t] + ∑ a : V, ∑ b : V, ∑ c : V, coeff p [a, b, c] * triVal G t a b c

/-- The witness additive subspace `S`. -/
def witnessSet (G : SimpleGraph V) : Set (FreeAlgebra (ZMod 2) V) :=
  { p |
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → coeff p [u, v] = 0) ∧
    (∀ u v : V, G.Adj u v → coeff p [u, v] = coeff p [v, u]) ∧
    phi0 G p = 0 ∧
    (∀ t : V, phi1 G p t = 0) }

omit [DecidableEq V] in
lemma phi0_zero (G : SimpleGraph V) : phi0 G 0 = 0 := by
  classical
  simp [phi0, coeff_zero]

omit [DecidableEq V] in
lemma phi0_add (G : SimpleGraph V) (p q : FreeAlgebra (ZMod 2) V) :
    phi0 G (p + q) = phi0 G p + phi0 G q := by
  classical
  unfold phi0
  simp only [coeff_add]
  have h1 : (∑ v : V, (coeff p [v, v] + coeff q [v, v])) =
      (∑ v : V, coeff p [v, v]) + (∑ v : V, coeff q [v, v]) := Finset.sum_add_distrib
  have h2 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then coeff p [u, v] + coeff q [u, v] else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then coeff p [u, v] else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then coeff q [u, v] else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [h1, h2]
  ring

lemma phi1_zero (G : SimpleGraph V) (t : V) : phi1 G 0 t = 0 := by
  simp [phi1, coeff_zero]

lemma phi1_add (G : SimpleGraph V) (p q : FreeAlgebra (ZMod 2) V) (t : V) :
    phi1 G (p + q) t = phi1 G p t + phi1 G q t := by
  unfold phi1
  simp only [coeff_add, add_mul, Finset.sum_add_distrib]
  ring

lemma mem_witness_zero (G : SimpleGraph V) : (0 : FreeAlgebra (ZMod 2) V) ∈ witnessSet G := by
  refine ⟨?_, ?_, phi0_zero G, phi1_zero G⟩
  · intro u v _ _; exact coeff_zero _
  · intro u v _; simp [coeff_zero]

lemma mem_witness_add (G : SimpleGraph V) {p q : FreeAlgebra (ZMod 2) V}
    (hp : p ∈ witnessSet G) (hq : q ∈ witnessSet G) : p + q ∈ witnessSet G := by
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hne hnadj
    rw [coeff_add, hp1 u v hne hnadj, hq1 u v hne hnadj, add_zero]
  · intro u v hadj
    rw [coeff_add, coeff_add, hp2 u v hadj, hq2 u v hadj]
  · rw [phi0_add, hp3, hq3, add_zero]
  · intro t
    rw [phi1_add, hp4 t, hq4 t, add_zero]

lemma mem_witness_sq_sub_one (G : SimpleGraph V) (v : V) :
    FreeAlgebra.ι (ZMod 2) v ^ 2 - 1 ∈ witnessSet G := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hne _
    rw [coeff_sub, coeff_ι_sq, coeff_one]
    have h1 : [a, b] ≠ [v, v] := by
      intro h; simp at h; exact hne (h.1.trans h.2.symm)
    simp [h1]
  · intro a b hadj
    have hne : a ≠ b := G.ne_of_adj hadj
    rw [coeff_sub, coeff_sub, coeff_ι_sq, coeff_ι_sq, coeff_one, coeff_one]
    have h1 : [a, b] ≠ [v, v] := by intro h; simp at h; exact hne (h.1.trans h.2.symm)
    have h2 : [b, a] ≠ [v, v] := by intro h; simp at h; exact hne (h.2.trans h.1.symm)
    simp [h1, h2]
  · unfold phi0
    simp only [coeff_sub, coeff_ι_sq, coeff_one, List.cons_ne_nil, ite_true, ite_false, sub_zero]
    have h0 : (0 : ZMod 2) - 1 = 1 := by decide
    have hsq : ∑ x : V, (if [x, x] = [v, v] then (1 : ZMod 2) else 0) = 1 := by
      simp
    have hedge : ∑ a : V, ∑ b : V,
        (if G.Adj a b ∧ idx a < idx b then
          if [a, b] = [v, v] then (1 : ZMod 2) else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h : G.Adj a b ∧ idx a < idx b
      · have hne : a ≠ b := G.ne_of_adj h.1
        have h1 : [a, b] ≠ [v, v] := by intro heq; simp at heq; exact hne (heq.1.trans heq.2.symm)
        simp [h, h1]
      · simp [h]
    have hnil : ([] : List V) ≠ [v, v] := by simp
    simp only [hnil, ite_false]
    rw [h0, hsq, hedge, add_zero]
    decide
  · intro t
    unfold phi1
    simp [coeff_sub, coeff_ι_sq, coeff_one]

lemma mem_witness_edge (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) :
    FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v +
      FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) u - 1 ∈ witnessSet G := by
  classical
  have hne : u ≠ v := G.ne_of_adj huv
  have hvu : G.Adj v u := (G.adj_comm u v).mp huv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b _ hnadj
    rw [coeff_sub, coeff_add, coeff_ι_mul_ι, coeff_ι_mul_ι, coeff_one]
    have h1 : [a, b] ≠ [u, v] := by
      intro h; simp at h; rcases h with ⟨rfl, rfl⟩; exact hnadj huv
    have h2 : [a, b] ≠ [v, u] := by
      intro h; simp at h; rcases h with ⟨rfl, rfl⟩; exact hnadj hvu
    simp [h1, h2]
  · intro a b _
    rw [coeff_sub, coeff_sub, coeff_add, coeff_add,
      coeff_ι_mul_ι, coeff_ι_mul_ι, coeff_ι_mul_ι, coeff_ι_mul_ι, coeff_one, coeff_one]
    have h1 : ([a, b] = [u, v]) ↔ ([b, a] = [v, u]) := by simp [and_comm]
    have h2 : ([a, b] = [v, u]) ↔ ([b, a] = [u, v]) := by simp [and_comm]
    simp only [h1, h2, List.cons_ne_nil, ite_false]
    ring
  · unfold phi0
    simp only [coeff_sub, coeff_add, coeff_ι_mul_ι, coeff_one, List.cons_ne_nil, ite_false, ite_true, sub_zero]
    have hnil1 : ([] : List V) ≠ [u, v] := by simp
    have hnil2 : ([] : List V) ≠ [v, u] := by simp
    simp only [hnil1, hnil2, ite_false]
    have h0 : (0 : ZMod 2) + 0 - 1 = 1 := by decide
    have hsq : ∑ x : V, ((if [x, x] = [u, v] then (1 : ZMod 2) else 0) +
        (if [x, x] = [v, u] then (1 : ZMod 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have h1 : [x, x] ≠ [u, v] := by intro h; simp at h; exact hne (h.1.symm.trans h.2)
      have h2 : [x, x] ≠ [v, u] := by intro h; simp at h; exact hne (h.2.symm.trans h.1)
      simp [h1, h2]
    have hidx : idx u ≠ idx v := idx_ne_of_ne hne
    have hedge : ∑ a : V, ∑ b : V,
        (if G.Adj a b ∧ idx a < idx b then
          (if [a, b] = [u, v] then (1 : ZMod 2) else 0) +
          (if [a, b] = [v, u] then (1 : ZMod 2) else 0) else 0) = 1 := by
      rcases lt_or_gt_of_ne hidx with hlt | hgt
      · have hnot : ¬ idx v < idx u := not_lt_of_gt hlt
        calc
          ∑ a : V, ∑ b : V,
              (if G.Adj a b ∧ idx a < idx b then
                (if [a, b] = [u, v] then (1 : ZMod 2) else 0) +
                (if [a, b] = [v, u] then (1 : ZMod 2) else 0) else 0)
            = ∑ a : V, ∑ b : V, (if a = u then if b = v then (1 : ZMod 2) else 0 else 0) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases h1 : a = u ∧ b = v
              · rcases h1 with ⟨rfl, rfl⟩; simp [huv, hlt, hne]
              · by_cases h2 : a = v ∧ b = u
                · rcases h2 with ⟨rfl, rfl⟩; simp [hnot, Ne.symm hne]
                · have hne1 : [a, b] ≠ [u, v] := by intro h; simp at h; exact h1 h
                  have hne2 : [a, b] ≠ [v, u] := by intro h; simp at h; exact h2 h
                  have h1' : ¬ (a = u ∧ b = v) := h1
                  by_cases hau : a = u
                  · have hbv : b ≠ v := fun hb => h1' ⟨hau, hb⟩
                    simp [hne, hau, hbv]
                  · simp [hne1, hne2, hau]
          _ = 1 := by simp
      · have hnot : ¬ idx u < idx v := not_lt_of_gt hgt
        calc
          ∑ a : V, ∑ b : V,
              (if G.Adj a b ∧ idx a < idx b then
                (if [a, b] = [u, v] then (1 : ZMod 2) else 0) +
                (if [a, b] = [v, u] then (1 : ZMod 2) else 0) else 0)
            = ∑ a : V, ∑ b : V, (if a = v then if b = u then (1 : ZMod 2) else 0 else 0) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases h2 : a = v ∧ b = u
              · rcases h2 with ⟨rfl, rfl⟩; simp [hvu, hgt, Ne.symm hne]
              · by_cases h1 : a = u ∧ b = v
                · rcases h1 with ⟨rfl, rfl⟩; simp [hnot, hne]
                · have hne1 : [a, b] ≠ [u, v] := by intro h; simp at h; exact h1 h
                  have hne2 : [a, b] ≠ [v, u] := by intro h; simp at h; exact h2 h
                  by_cases hav : a = v
                  · have hbu : b ≠ u := fun hb => h2 ⟨hav, hb⟩
                    simp [Ne.symm hne, hav, hbu]
                  · simp [hne1, hne2, hav]
          _ = 1 := by simp
    rw [h0, hsq, hedge, add_zero]
    decide
  · intro t
    unfold phi1
    simp [coeff_sub, coeff_add, coeff_ι_mul_ι, coeff_one]

lemma mem_witness_palin (G : SimpleGraph V) (u v w : V) :
    FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) w -
      FreeAlgebra.ι (ZMod 2) w * FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) u ∈ witnessSet G := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b _ _
    simp [coeff_sub, coeff_ι_mul_ι_mul_ι]
  · intro a b _
    simp [coeff_sub, coeff_ι_mul_ι_mul_ι]
  · unfold phi0
    simp [coeff_sub, coeff_ι_mul_ι_mul_ι]
  · intro t
    unfold phi1
    have ht1 : [t] ≠ [u, v, w] := by simp
    have ht2 : [t] ≠ [w, v, u] := by simp
    rw [coeff_sub, coeff_ι_mul_ι_mul_ι, coeff_ι_mul_ι_mul_ι]
    simp only [ht1, ht2, ite_false, sub_self, zero_add]
    have hsum :
        ∑ a : V, ∑ b : V, ∑ c : V,
          coeff (FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) w -
            FreeAlgebra.ι (ZMod 2) w * FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) u) [a, b, c] *
          triVal G t a b c
        = triVal G t u v w - triVal G t w v u := by
      simp only [coeff_sub, coeff_ι_mul_ι_mul_ι, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, List.cons.injEq, and_true]
      have hL : ∑ a : V, ∑ b : V, ∑ c : V,
          (if a = u ∧ b = v ∧ c = w then triVal G t a b c else 0) = triVal G t u v w := by
        simp [ite_and]
      have hR : ∑ a : V, ∑ b : V, ∑ c : V,
          (if a = w ∧ b = v ∧ c = u then triVal G t a b c else 0) = triVal G t w v u := by
        simp [ite_and]
      rw [hL, hR]
    rw [hsum, triVal_symm G t u v w, sub_self]

lemma not_mem_witness_one (G : SimpleGraph V) :
    (1 : FreeAlgebra (ZMod 2) V) ∉ witnessSet G := by
  classical
  intro h
  rcases h with ⟨_, _, hphi0, _⟩
  unfold phi0 at hphi0
  simp [coeff_one] at hphi0

-- Coefficient formulas for a degree-≤-2 polynomial p.
section Deg2

variable (c0 : ZMod 2) (c1 : V → ZMod 2) (c2 : V → V → ZMod 2)

noncomputable def deg2Poly : FreeAlgebra (ZMod 2) V :=
  c0 • 1 + ∑ u : V, c1 u • FreeAlgebra.ι (ZMod 2) u +
    ∑ u : V, ∑ v : V, c2 u v • (FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v)

lemma coeff_deg2_nil : coeff (deg2Poly c0 c1 c2) [] = c0 := by
  unfold deg2Poly
  simp [coeff_add, coeff_smul, coeff_sum, coeff_one, coeff_ι, coeff_ι_mul_ι]

lemma coeff_deg2_one (x : V) : coeff (deg2Poly c0 c1 c2) [x] = c1 x := by
  unfold deg2Poly
  simp [coeff_add, coeff_smul, coeff_sum, coeff_one, coeff_ι, coeff_ι_mul_ι]

lemma coeff_deg2_two (x y : V) : coeff (deg2Poly c0 c1 c2) [x, y] = c2 x y := by
  unfold deg2Poly
  simp [coeff_add, coeff_smul, coeff_sum, coeff_one, coeff_ι, coeff_ι_mul_ι, ite_and]

lemma coeff_deg2_three (x y z : V) : coeff (deg2Poly c0 c1 c2) [x, y, z] = 0 := by
  unfold deg2Poly
  simp [coeff_add, coeff_smul, coeff_sum, coeff_one, coeff_ι, coeff_ι_mul_ι]

omit [DecidableEq V] in
lemma left_mul_deg2 (w : V) :
    FreeAlgebra.ι (ZMod 2) w * deg2Poly c0 c1 c2 =
      c0 • FreeAlgebra.ι (ZMod 2) w +
      ∑ u : V, c1 u • (FreeAlgebra.ι (ZMod 2) w * FreeAlgebra.ι (ZMod 2) u) +
      ∑ u : V, ∑ v : V, c2 u v • (FreeAlgebra.ι (ZMod 2) w * FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v) := by
  unfold deg2Poly
  simp only [mul_add, Finset.mul_sum, Algebra.mul_smul_comm, mul_one, mul_assoc]

omit [DecidableEq V] in
lemma right_mul_deg2 (w : V) :
    deg2Poly c0 c1 c2 * FreeAlgebra.ι (ZMod 2) w =
      c0 • FreeAlgebra.ι (ZMod 2) w +
      ∑ u : V, c1 u • (FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) w) +
      ∑ u : V, ∑ v : V, c2 u v • (FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) w) := by
  unfold deg2Poly
  simp only [add_mul, Finset.sum_mul, Algebra.smul_mul_assoc, one_mul]

lemma mem_witness_mul_deg2 (G : SimpleGraph V)
    (htf : ∀ u v w : V, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u))
    (w : V) (hp : deg2Poly c0 c1 c2 ∈ witnessSet G) :
    FreeAlgebra.ι (ZMod 2) w * deg2Poly c0 c1 c2 ∈ witnessSet G ∧
      deg2Poly c0 c1 c2 * FreeAlgebra.ι (ZMod 2) w ∈ witnessSet G := by
  classical
  rcases hp with ⟨h1, h2, h3, h4⟩
  have hc1 : ∀ x : V, c1 x = 0 := by
    intro x
    have hx := h4 x
    unfold phi1 at hx
    simp only [coeff_deg2_one, coeff_deg2_three, zero_mul, Finset.sum_const_zero, add_zero] at hx
    exact hx
  have hc2_nonadj : ∀ u v : V, u ≠ v → ¬ G.Adj u v → c2 u v = 0 := by
    intro u v hne hnadj
    have := h1 u v hne hnadj
    rwa [coeff_deg2_two] at this
  have hc2_symm : ∀ u v : V, G.Adj u v → c2 u v = c2 v u := by
    intro u v hadj
    have := h2 u v hadj
    rwa [coeff_deg2_two, coeff_deg2_two] at this
  have hc0 : c0 = ∑ v : V, c2 v v +
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then c2 u v else 0 := by
    unfold phi0 at h3
    simp only [coeff_deg2_nil, coeff_deg2_two] at h3
    set R : ZMod 2 := ∑ v : V, c2 v v +
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then c2 u v else 0
    have hsum_eq : c0 + R = 0 := by
      dsimp only [R]; rw [← add_assoc]; exact h3
    have hadd := congrArg (fun z => z + R) hsum_eq
    simp only [zero_add, add_assoc, zmod2_add_self, add_zero] at hadd
    exact hadd
  have hsum_tri : ∀ t : V,
      ∑ u : V, ∑ v : V, c2 u v * triVal G t w u v = c0 * delta w t := by
    intro t
    have hsplit : ∀ u v : V,
        c2 u v * triVal G t w u v =
          (if u = v then c2 u v * triVal G t w u v else 0) +
          (if G.Adj u v ∧ idx u < idx v then c2 u v * triVal G t w u v else 0) +
          (if G.Adj u v ∧ idx v < idx u then c2 u v * triVal G t w u v else 0) := by
      intro u v
      by_cases huv : u = v
      · subst huv
        have hnot : ¬ G.Adj u u := G.loopless.irrefl u
        simp
      · by_cases hadj : G.Adj u v
        · have hidx : idx u ≠ idx v := idx_ne_of_ne huv
          rcases lt_or_gt_of_ne hidx with hlt | hgt
          · have hnot : ¬ idx v < idx u := not_lt_of_gt hlt
            simp [huv, hadj, hlt, hnot]
          · have hnot : ¬ idx u < idx v := not_lt_of_gt hgt
            simp [huv, hadj, hgt, hnot]
        · have hz : c2 u v = 0 := hc2_nonadj u v huv hadj
          simp [huv, hadj, hz]
    calc
      ∑ u : V, ∑ v : V, c2 u v * triVal G t w u v
        = (∑ u : V, ∑ v : V, if u = v then c2 u v * triVal G t w u v else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then c2 u v * triVal G t w u v else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ idx v < idx u then c2 u v * triVal G t w u v else 0) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsplit u v
      _ = (∑ v : V, c2 v v * delta w t) +
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then c2 u v * triVal G t w u v else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then c2 u v * triVal G t w v u else 0) := by
            congr 1
            · congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              simp [triVal_sq]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              by_cases h : G.Adj u v ∧ idx u < idx v
              · have hvu : G.Adj v u := (G.adj_comm u v).mp h.1
                simp [h, hvu, hc2_symm u v h.1]
              · have h' : ¬ (G.Adj v u ∧ idx u < idx v) := fun hvu => h ⟨(G.adj_comm v u).mp hvu.1, hvu.2⟩
                simp [h, h']
      _ = (∑ v : V, c2 v v * delta w t) +
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ idx u < idx v then c2 u v * delta w t else 0) := by
            rw [add_assoc]
            congr 1
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            split_ifs with h
            · rw [← mul_add, triVal_edge G htf t w u v h.1]
            · simp
      _ = c0 * delta w t := by
            rw [hc0, add_mul, Finset.sum_mul]
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> simp
  have hleft_even : ∀ l : List V, l.length = 0 ∨ l.length = 2 →
      coeff (FreeAlgebra.ι (ZMod 2) w * deg2Poly c0 c1 c2) l = 0 := by
    intro l hl
    rw [left_mul_deg2]
    simp only [coeff_add, coeff_smul, coeff_sum, coeff_ι, coeff_ι_mul_ι, coeff_ι_mul_ι_mul_ι, hc1,
      zero_mul, Finset.sum_const_zero, add_zero]
    rcases hl with h0 | h2
    · have hl1 : l ≠ [w] := by intro h; rw [h] at h0; simp at h0
      have hl3 : ∀ u v : V, l ≠ [w, u, v] := by intro u v h; rw [h] at h0; simp at h0
      simp [hl1, hl3]
    · have hl1 : l ≠ [w] := by intro h; rw [h] at h2; simp at h2
      have hl3 : ∀ u v : V, l ≠ [w, u, v] := by intro u v h; rw [h] at h2; simp at h2
      simp [hl1, hl3]
  have hright_even : ∀ l : List V, l.length = 0 ∨ l.length = 2 →
      coeff (deg2Poly c0 c1 c2 * FreeAlgebra.ι (ZMod 2) w) l = 0 := by
    intro l hl
    rw [right_mul_deg2]
    simp only [coeff_add, coeff_smul, coeff_sum, coeff_ι, coeff_ι_mul_ι, coeff_ι_mul_ι_mul_ι, hc1,
      zero_mul, Finset.sum_const_zero, add_zero]
    rcases hl with h0 | h2
    · have hl1 : l ≠ [w] := by intro h; rw [h] at h0; simp at h0
      have hl3 : ∀ u v : V, l ≠ [u, v, w] := by intro u v h; rw [h] at h0; simp at h0
      simp [hl1, hl3]
    · have hl1 : l ≠ [w] := by intro h; rw [h] at h2; simp at h2
      have hl3 : ∀ u v : V, l ≠ [u, v, w] := by intro u v h; rw [h] at h2; simp at h2
      simp [hl1, hl3]
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b _ _; exact hleft_even [a, b] (Or.inr rfl)
    · intro a b _; rw [hleft_even [a, b] (Or.inr rfl), hleft_even [b, a] (Or.inr rfl)]
    · unfold phi0
      simp [hleft_even [] (Or.inl rfl), fun a b => hleft_even [a, b] (Or.inr rfl)]
    · intro t
      unfold phi1
      have h1_w : coeff (FreeAlgebra.ι (ZMod 2) w * deg2Poly c0 c1 c2) [t] = c0 * delta w t := by
        rw [left_mul_deg2]
        simp only [coeff_add, coeff_smul, coeff_sum, coeff_ι, coeff_ι_mul_ι, coeff_ι_mul_ι_mul_ι, hc1,
          zero_mul, Finset.sum_const_zero, add_zero, List.cons.injEq, and_true, delta]
        by_cases hwt : w = t <;> simp [hwt, Ne.symm]
      have h3_w : ∀ a b c : V,
          coeff (FreeAlgebra.ι (ZMod 2) w * deg2Poly c0 c1 c2) [a, b, c] =
            if a = w then c2 b c else 0 := by
        intro a b c
        rw [left_mul_deg2]
        simp only [coeff_add, coeff_smul, coeff_sum, coeff_ι, coeff_ι_mul_ι, coeff_ι_mul_ι_mul_ι,
          hc1, Finset.sum_const_zero, add_zero, List.cons.injEq, List.cons_ne_nil,
          and_false, ite_false, mul_zero, zero_add, and_true]
        by_cases haw : a = w
        · subst haw; simp [ite_and]
        · simp [haw]
      rw [h1_w]
      simp only [h3_w, ite_mul, zero_mul]
      have hcollapse :
          ∑ a : V, ∑ b : V, ∑ c : V, (if a = w then c2 b c * triVal G t a b c else 0) =
            ∑ b : V, ∑ c : V, c2 b c * triVal G t w b c := by
        simp
      rw [hcollapse, hsum_tri t, zmod2_add_self]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b _ _; exact hright_even [a, b] (Or.inr rfl)
    · intro a b _; rw [hright_even [a, b] (Or.inr rfl), hright_even [b, a] (Or.inr rfl)]
    · unfold phi0
      simp [hright_even [] (Or.inl rfl), fun a b => hright_even [a, b] (Or.inr rfl)]
    · intro t
      unfold phi1
      have h1_w : coeff (deg2Poly c0 c1 c2 * FreeAlgebra.ι (ZMod 2) w) [t] = c0 * delta w t := by
        rw [right_mul_deg2]
        simp only [coeff_add, coeff_smul, coeff_sum, coeff_ι, coeff_ι_mul_ι, coeff_ι_mul_ι_mul_ι, hc1,
          zero_mul, Finset.sum_const_zero, add_zero, List.cons.injEq, and_true, delta]
        by_cases hwt : w = t <;> simp [hwt, Ne.symm]
      have h3_w : ∀ a b c : V,
          coeff (deg2Poly c0 c1 c2 * FreeAlgebra.ι (ZMod 2) w) [a, b, c] =
            if c = w then c2 a b else 0 := by
        intro a b c
        rw [right_mul_deg2]
        simp only [coeff_add, coeff_smul, coeff_sum, coeff_ι, coeff_ι_mul_ι, coeff_ι_mul_ι_mul_ι,
          hc1, Finset.sum_const_zero, add_zero, List.cons.injEq, List.cons_ne_nil,
          and_false, ite_false, mul_zero, zero_add, and_true]
        by_cases hcw : c = w
        · subst hcw; simp [ite_and]
        · simp [hcw]
      rw [h1_w]
      simp only [h3_w, ite_mul, zero_mul]
      have hcollapse :
          ∑ a : V, ∑ b : V, ∑ c : V, (if c = w then c2 a b * triVal G t a b c else 0) =
            ∑ a : V, ∑ b : V, c2 a b * triVal G t w b a := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp [triVal_symm G t a b w]
      rw [hcollapse]
      have hswap : ∑ a : V, ∑ b : V, c2 a b * triVal G t w b a =
          ∑ u : V, ∑ v : V, c2 u v * triVal G t w u v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u = v
        · subst huv; rfl
        · by_cases hadj : G.Adj u v
          · rw [hc2_symm u v hadj]
          · have h1' : c2 u v = 0 := hc2_nonadj u v huv hadj
            have h2' : c2 v u = 0 := hc2_nonadj v u (Ne.symm huv) (fun h => hadj ((G.adj_comm v u).mp h))
            rw [h1', h2']
      rw [hswap, hsum_tri t, zmod2_add_self]

end Deg2

end Witness

end TriangleFreePCFloor

theorem t_79e329e61e52 :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ u v w : V, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) →
      ∃ S : Set (FreeAlgebra (ZMod 2) V),
        (0 : FreeAlgebra (ZMod 2) V) ∈ S ∧
        (∀ v : V, FreeAlgebra.ι (ZMod 2) v ^ 2 - 1 ∈ S) ∧
        (∀ u v : V, G.Adj u v → FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v + FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) u - 1 ∈ S) ∧
        (∀ u v w : V, FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) w - FreeAlgebra.ι (ZMod 2) w * FreeAlgebra.ι (ZMod 2) v * FreeAlgebra.ι (ZMod 2) u ∈ S) ∧
        (∀ p q, p ∈ S → q ∈ S → p + q ∈ S) ∧
        (∀ (w : V) (c0 : ZMod 2) (c1 : V → ZMod 2) (c2 : V → V → ZMod 2),
          let p : FreeAlgebra (ZMod 2) V :=
            c0 • 1 + ∑ u : V, c1 u • FreeAlgebra.ι (ZMod 2) u + ∑ u : V, ∑ v : V, c2 u v • (FreeAlgebra.ι (ZMod 2) u * FreeAlgebra.ι (ZMod 2) v);
          p ∈ S → FreeAlgebra.ι (ZMod 2) w * p ∈ S ∧ p * FreeAlgebra.ι (ZMod 2) w ∈ S) ∧
        (1 : FreeAlgebra (ZMod 2) V) ∉ S := by
  intro V _ _ G htf
  refine ⟨TriangleFreePCFloor.witnessSet G,
    TriangleFreePCFloor.mem_witness_zero G,
    TriangleFreePCFloor.mem_witness_sq_sub_one G,
    TriangleFreePCFloor.mem_witness_edge G,
    TriangleFreePCFloor.mem_witness_palin G,
    fun p q hp hq => TriangleFreePCFloor.mem_witness_add G hp hq,
    fun w c0 c1 c2 hp => TriangleFreePCFloor.mem_witness_mul_deg2 c0 c1 c2 G htf w hp,
    TriangleFreePCFloor.not_mem_witness_one G⟩

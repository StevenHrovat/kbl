/-
HypercubeRoabpZMod.lean — Prime-field ZMod p ROABP-IPS lower bound on Q_d + 2^(d-1) disjoint 2-CNF clauses
Created with AI assistance (pnp/2026-12-19-0651, Celestia).

Proves the master lower bound for all 1 ≤ s (settling both certified-cut pieces
f48a6ed7b591 [s = 1] and 8029c8d80945 [2 ≤ s] of og-94c3e90fffc5 / re-cut 4/4 of og-62418e86501d):
  2 ^ r ≤ W * ∑_{j : Fin s} (r + 1) ^ j.val
where d = t + 2, r = 2 ^ (t + 1) / (2 * d * d + 2 * d) + 1, C = d * 2 ^ (t + 1) + 1 < p (p prime).

Architecture:
1. Hypercube isomorphism V t ≃ Q_d (d = t + 2) mapping G-edges to single-bit flips and M0-pairs to 2-bit flips.
2. Canonical-paths bisection lower bound |E_cross| ≥ 2 ^ (t + 1) for every balanced partition of Q_d.
3. Greedy induced matching of size r with pairwise non-conflicting G ∪ M0 neighborhoods (using odd factor ≥ 3 of 2d(d+1)).
4. Restriction z(A, B) annihilating the M-sum and evaluating Q(z(A, B)) = C - |A ∩ B| ∈ (ZMod p)ˣ.
5. Matrix rank subadditivity/submultiplicativity yielding rank(Q⁻¹) ≤ W * ∑_{j < s} (r + 1) ^ j.
6. Zeta/Möbius factorization (C - |A ∩ B|)⁻¹ = ∑_{S ⊆ A ∩ B} mobiusCoeff p C |S| proving full rank 2 ^ r.
-/
import Mathlib

/-!
# Prime-field ZMod p ROABP-IPS lower bound on the Q_d hypercube + 2-CNF hybrid
(pnp rows f48a6ed7b591 [s = 1] and 8029c8d80945 [2 <= s])

DMP / PDL IM frame:
- COUNT: |V| = 2^(t+2) = 2^d, balanced cut |L| = |R| = 2^(t+1); canonical paths on Q_d
  yield |E_cross| >= 2^(t+1); each crossing edge conflicts with at most (2d+2)*d = 2d^2 + 2d
  crossing edges under G union M_0; greedy selection yields r = 2^(t+1)/(2d^2+2d) + 1 pairwise
  non-conflicting crossing edges (since 2d(d+1) has an odd factor >= 3 and cannot divide 2^(t+1)).
- WHY-LINKS: Restricting to the 2^r x 2^r submatrix supported on the r induced crossing edges
  kills every 2-CNF multiplier term (no M_0-pair appears) and simplifies Q(z(A,B)) = C - |A cap B|
  with C = d * 2^(t+1) + 1 < p. Dividing by Q gives sum_{j<s} P_j * Q^j = Q^(-1).
  Rank subadditivity and Hadamard submultiplicativity bound the LHS rank by W * sum_{j<s} (r+1)^j.
  Zeta/Mobius factorization (C - m)^(-1) = sum_{k=0}^m C(m,k) c(C,k) with c(C,k) = k!/prod_{i=0}^k (C-i) != 0
  in ZMod p proves the 2^r x 2^r matrix Q^(-1) has full rank 2^r, yielding 2^r <= W * sum (r+1)^j.
- TICKS: pure Finset counting, induction, and Module.finrank over ZMod p (no sorry, no native_decide,
  standard axioms only).
- BREAK: requires r < C < p and p prime so k! and C - i are nonzero in ZMod p; fails if p <= C
  (where Q(z) can vanish) or if M_0 edges overlapped G edges (prevented because cross edges flip coord 0).

Created with AI assistance.
-/

namespace HypercubeRoabpZMod

open scoped BigOperators

section Hypercube

variable {t : ℕ}

abbrev V (t : ℕ) := Bool × (Fin (t + 1) → Bool)
abbrev Q (t : ℕ) := Fin (t + 2) → Bool

def flip0 (w : Fin (t + 1) → Bool) : Fin (t + 1) → Bool :=
  fun i => if i = ⟨0, Nat.succ_pos t⟩ then !(w i) else w i

lemma flip0_flip0 (w : Fin (t + 1) → Bool) : flip0 (flip0 w) = w := by
  funext i
  simp only [flip0]
  split_ifs <;> simp

def toCube (v : V t) : Q t :=
  Fin.cons v.1 (if v.1 then flip0 v.2 else v.2)

def fromCube (q : Q t) : V t :=
  (q 0, if q 0 then flip0 (Fin.tail q) else Fin.tail q)

lemma fromCube_toCube (v : V t) : fromCube (toCube v) = v := by
  rcases v with ⟨c, w⟩
  cases c <;> simp [toCube, fromCube, flip0_flip0]

lemma toCube_fromCube (q : Q t) : toCube (fromCube q) = q := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [toCube, fromCube]
  · intro j
    simp only [toCube, fromCube, Fin.cons_succ]
    by_cases hq : q 0 = true <;> simp [hq, Fin.tail, flip0_flip0]

def cubeEquiv (t : ℕ) : V t ≃ Q t where
  toFun := toCube
  invFun := fromCube
  left_inv := fromCube_toCube
  right_inv := toCube_fromCube

def flipBit (q : Q t) (k : Fin (t + 2)) : Q t :=
  Function.update q k !(q k)

lemma flipBit_flipBit (q : Q t) (k : Fin (t + 2)) : flipBit (flipBit q k) k = q := by
  funext i
  simp only [flipBit, Function.update]
  split_ifs with h
  · subst h; simp
  · rfl

lemma flipBit_ne (q : Q t) (k : Fin (t + 2)) : flipBit q k ≠ q := by
  intro h
  have := congrFun h k
  simp [flipBit] at this

lemma flipBit_eq_iff (q₁ q₂ : Q t) (k : Fin (t + 2)) :
    q₂ = flipBit q₁ k ↔ (q₂ k = !(q₁ k) ∧ ∀ i, i ≠ k → q₂ i = q₁ i) := by
  constructor
  · intro h
    subst h
    exact ⟨by simp [flipBit], fun i hi => by simp [flipBit, hi]⟩
  · rintro ⟨hk, hne⟩
    funext i
    by_cases hi : i = k
    · subst hi; simp [flipBit, hk]
    · simp [flipBit, hi, hne i hi]

lemma flipBit_coord_unique {q₁ q₂ : Q t} {k₁ k₂ : Fin (t + 2)}
    (h1 : q₂ = flipBit q₁ k₁) (h2 : q₂ = flipBit q₁ k₂) : k₁ = k₂ := by
  by_contra hne
  have := congrFun (h1.symm.trans h2) k₁
  simp [flipBit, hne] at this

def GAdj (u v : V t) : Prop :=
  ∃ k : Fin (t + 2), toCube v = flipBit (toCube u) k

instance : DecidableRel (@GAdj t) := fun _u _v =>
  Fintype.decidableExistsFintype

lemma GAdj_symm {u v : V t} (h : GAdj u v) : GAdj v u := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, by rw [hk, flipBit_flipBit]⟩

lemma GAdj_irrefl (u : V t) : ¬ GAdj u u := by
  rintro ⟨k, hk⟩
  exact flipBit_ne (toCube u) k hk.symm

def M0 (v : V t) : V t := (!v.1, v.2)

lemma M0_M0 (v : V t) : M0 (M0 v) = v := by
  rcases v with ⟨c, w⟩
  simp [M0]

lemma not_GAdj_M0 (v : V t) : ¬ GAdj v (M0 v) := by
  rintro ⟨k, hk⟩
  have h0 : toCube (M0 v) 0 ≠ toCube v 0 := by
    rcases v with ⟨c, w⟩
    cases c <;> simp [M0, toCube]
  have h1 : toCube (M0 v) ⟨1, by omega⟩ ≠ toCube v ⟨1, by omega⟩ := by
    rcases v with ⟨c, w⟩
    have hsucc : (⟨1, by omega⟩ : Fin (t + 2)) = Fin.succ ⟨0, Nat.succ_pos t⟩ := rfl
    rw [hsucc]
    cases c <;> simp [M0, toCube, flip0]
  have hk0 : k = 0 := by
    by_contra hne
    have := (flipBit_eq_iff (toCube v) (toCube (M0 v)) k).mp hk |>.2 0 (Ne.symm hne)
    exact h0 this
  have hk1 : k = ⟨1, by omega⟩ := by
    by_contra hne
    have := (flipBit_eq_iff (toCube v) (toCube (M0 v)) k).mp hk |>.2 ⟨1, by omega⟩ (Ne.symm hne)
    exact h1 this
  have : (0 : Fin (t + 2)) = ⟨1, by omega⟩ := hk0.symm.trans hk1
  exact absurd (congrArg Fin.val this) (by simp)

/-- Canonical paths lower bound: any balanced bisection of Q_d has at least 2^(t+1) crossing edges. -/
lemma cross_edges_card_ge
    (fwd : V t → Fin (2 ^ (t + 1)) ⊕ Fin (2 ^ (t + 1)))
    (bwd : Fin (2 ^ (t + 1)) ⊕ Fin (2 ^ (t + 1)) → V t)
    (hbf : ∀ v, bwd (fwd v) = v)
    (hfb : ∀ y, fwd (bwd y) = y) :
    2 ^ (t + 1) ≤ (Finset.univ.filter (fun e : V t × V t =>
      (fwd e.1).isLeft ∧ (fwd e.2).isRight ∧ GAdj e.1 e.2)).card := by
  let L : Finset (V t) := Finset.univ.filter (fun v => (fwd v).isLeft)
  let R : Finset (V t) := Finset.univ.filter (fun v => (fwd v).isRight)
  let E : Finset (V t × V t) := Finset.univ.filter (fun e : V t × V t =>
    (fwd e.1).isLeft ∧ (fwd e.2).isRight ∧ GAdj e.1 e.2)
  have hL_card : L.card = 2 ^ (t + 1) := by
    have hbij : L.card = (Finset.univ : Finset (Fin (2 ^ (t + 1)))).card := by
      refine Finset.card_bij (fun v _ => match fwd v with | Sum.inl a => a | Sum.inr _ => ⟨0, by positivity⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        cases hf1 : fwd v₁ with
        | inr _ => simp [hf1] at hv₁
        | inl a₁ =>
          cases hf2 : fwd v₂ with
          | inr _ => simp [hf2] at hv₂
          | inl a₂ =>
            simp only [hf1, hf2] at heq
            have : fwd v₁ = fwd v₂ := by rw [hf1, hf2, heq]
            simpa [hbf] using congrArg bwd this
      · intro a _
        refine ⟨bwd (Sum.inl a), ?_, ?_⟩
        · simp [L, hfb]
        · simp [hfb]
    simpa using hbij
  have hR_card : R.card = 2 ^ (t + 1) := by
    have hbij : R.card = (Finset.univ : Finset (Fin (2 ^ (t + 1)))).card := by
      refine Finset.card_bij (fun v _ => match fwd v with | Sum.inr a => a | Sum.inl _ => ⟨0, by positivity⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        cases hf1 : fwd v₁ with
        | inl _ => simp [hf1] at hv₁
        | inr a₁ =>
          cases hf2 : fwd v₂ with
          | inl _ => simp [hf2] at hv₂
          | inr a₂ =>
            simp only [hf1, hf2] at heq
            have : fwd v₁ = fwd v₂ := by rw [hf1, hf2, heq]
            simpa [hbf] using congrArg bwd this
      · intro a _
        refine ⟨bwd (Sum.inr a), ?_, ?_⟩
        · simp [R, hfb]
        · simp [hfb]
    simpa using hbij
  let hybrid (qx qy : Q t) (m : ℕ) : Q t := fun i => if i.val < m then qy i else qx i
  have hex_step : ∀ x ∈ L, ∀ y ∈ R, ∃ k : Fin (t + 2),
      let u := fromCube (hybrid (toCube x) (toCube y) k.val)
      let v := fromCube (hybrid (toCube x) (toCube y) (k.val + 1))
      (u, v) ∈ E ∧ toCube v = flipBit (toCube u) k := by
    intro x hx y hy
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h0 : (fwd (fromCube (hybrid (toCube x) (toCube y) 0))).isLeft = true := by
      have : hybrid (toCube x) (toCube y) 0 = toCube x := by funext i; simp [hybrid]
      rw [this, fromCube_toCube]; exact hx
    have hd : (fwd (fromCube (hybrid (toCube x) (toCube y) (t + 2)))).isLeft = false := by
      have : hybrid (toCube x) (toCube y) (t + 2) = toCube y := by
        funext i; simp [hybrid, i.isLt]
      rw [this, fromCube_toCube]
      cases hfy : fwd y <;> simp [hfy] at hy ⊢
    have hne : ∃ m, m ≤ t + 2 ∧ (fwd (fromCube (hybrid (toCube x) (toCube y) m))).isLeft = false :=
      ⟨t + 2, le_rfl, hd⟩
    let m0 := Nat.find hne
    have hm0_spec : m0 ≤ t + 2 ∧ (fwd (fromCube (hybrid (toCube x) (toCube y) m0))).isLeft = false :=
      Nat.find_spec hne
    have hm0_pos : 0 < m0 := by
      by_contra h
      have hzero : m0 = 0 := by omega
      rw [hzero] at hm0_spec
      rw [h0] at hm0_spec
      exact Bool.noConfusion hm0_spec.2
    let k : Fin (t + 2) := ⟨m0 - 1, by omega⟩
    have hk_succ : k.val + 1 = m0 := by dsimp [k]; omega
    have huL : (fwd (fromCube (hybrid (toCube x) (toCube y) k.val))).isLeft = true := by
      have hlt : k.val < m0 := by omega
      have hmin := Nat.find_min hne hlt
      push Not at hmin
      have hle : k.val ≤ t + 2 := by omega
      cases h : (fwd (fromCube (hybrid (toCube x) (toCube y) k.val))).isLeft
      · exact absurd h (hmin hle)
      · rfl
    have hvR : (fwd (fromCube (hybrid (toCube x) (toCube y) (k.val + 1)))).isRight = true := by
      rw [hk_succ]
      cases hfv : fwd (fromCube (hybrid (toCube x) (toCube y) m0)) <;> simp [hfv] at hm0_spec ⊢
    have hne_uv : hybrid (toCube x) (toCube y) k.val ≠ hybrid (toCube x) (toCube y) (k.val + 1) := by
      intro heq
      rw [heq] at huL
      cases hfv : fwd (fromCube (hybrid (toCube x) (toCube y) (k.val + 1))) <;> simp [hfv] at huL hvR
    have hflip : hybrid (toCube x) (toCube y) (k.val + 1) = flipBit (hybrid (toCube x) (toCube y) k.val) k := by
      rw [flipBit_eq_iff]
      refine ⟨?_, ?_⟩
      · have hdiff : (hybrid (toCube x) (toCube y) (k.val + 1)) k ≠ (hybrid (toCube x) (toCube y) k.val) k := by
          intro heq_k
          apply hne_uv
          funext i
          by_cases hi : i = k
          · subst hi; exact heq_k.symm
          · simp only [hybrid]
            have h1 : (i.val < k.val) ↔ (i.val < k.val + 1) := by
              have : i.val ≠ k.val := fun h => hi (Fin.ext h)
              omega
            simp [h1]
        cases ha : hybrid (toCube x) (toCube y) k.val k <;>
        cases hb : hybrid (toCube x) (toCube y) (k.val + 1) k <;> simp_all
      · intro i hi
        simp only [hybrid]
        have h1 : (i.val < k.val) ↔ (i.val < k.val + 1) := by
          have : i.val ≠ k.val := fun h => hi (Fin.ext h)
          omega
        simp [h1]
    refine ⟨k, ?_, ?_⟩
    · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huL, hvR, ⟨k, by rw [toCube_fromCube, toCube_fromCube, hflip]⟩⟩
    · rw [toCube_fromCube, toCube_fromCube, hflip]
  let f : V t × V t → V t × V t := fun p =>
    if h : p.1 ∈ L ∧ p.2 ∈ R then
      let k := Classical.choose (hex_step p.1 h.1 p.2 h.2)
      (fromCube (hybrid (toCube p.1) (toCube p.2) k.val),
       fromCube (hybrid (toCube p.1) (toCube p.2) (k.val + 1)))
    else p
  have hf_mem : ∀ p ∈ L ×ˢ R, f p ∈ E := by
    intro p hp
    rw [Finset.mem_product] at hp
    simp only [f, hp]
    exact (Classical.choose_spec (hex_step p.1 hp.1 p.2 hp.2)).1
  have hfiber : ∀ e ∈ E, ((L ×ˢ R).filter (fun p => f p = e)).card ≤ 2 ^ (t + 1) := by
    intro e he
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he.2.2 with ⟨k, hk⟩
    let enc : V t × V t → (Fin (t + 1) → Bool) := fun p j =>
      if j.val < k.val then toCube p.1 (Fin.castSucc j) else toCube p.2 j.succ
    have henc_inj : Set.InjOn enc ((L ×ˢ R).filter (fun p => f p = e)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hspec₁ := Classical.choose_spec (hex_step p₁.1 hp₁.1.1 p₁.2 hp₁.1.2)
      have hspec₂ := Classical.choose_spec (hex_step p₂.1 hp₂.1.1 p₂.2 hp₂.1.2)
      have hf1 : f p₁ = e := hp₁.2
      have hf2 : f p₂ = e := hp₂.2
      dsimp only [f] at hf1 hf2
      simp only [hp₁.1] at hf1
      simp only [hp₂.1] at hf2
      let k₁ := Classical.choose (hex_step p₁.1 hp₁.1.1 p₁.2 hp₁.1.2)
      let k₂ := Classical.choose (hex_step p₂.1 hp₂.1.1 p₂.2 hp₂.1.2)
      have hk1_eq : k₁ = k := by
        have h1 : toCube e.2 = flipBit (toCube e.1) k₁ := by
          have := hspec₁.2
          have he1 : fromCube (hybrid (toCube p₁.1) (toCube p₁.2) k₁.val) = e.1 := congrArg Prod.fst hf1
          have he2 : fromCube (hybrid (toCube p₁.1) (toCube p₁.2) (k₁.val + 1)) = e.2 := congrArg Prod.snd hf1
          rw [← he1, ← he2]; exact this
        exact flipBit_coord_unique h1 hk
      have hk2_eq : k₂ = k := by
        have h2 : toCube e.2 = flipBit (toCube e.1) k₂ := by
          have := hspec₂.2
          have he1 : fromCube (hybrid (toCube p₂.1) (toCube p₂.2) k₂.val) = e.1 := congrArg Prod.fst hf2
          have he2 : fromCube (hybrid (toCube p₂.1) (toCube p₂.2) (k₂.val + 1)) = e.2 := congrArg Prod.snd hf2
          rw [← he1, ← he2]; exact this
        exact flipBit_coord_unique h2 hk
      have hx1_ge : ∀ i : Fin (t + 2), ¬ (i.val < k.val) → toCube p₁.1 i = toCube e.1 i := by
        intro i hi
        have he1 : hybrid (toCube p₁.1) (toCube p₁.2) k₁.val = toCube e.1 := by
          simpa [k₁, toCube_fromCube] using congrArg (fun v => toCube v.1) hf1
        have := congrFun he1 i
        simp only [hybrid, hk1_eq, ite_eq_right hi] at this
        exact this
      have hx2_ge : ∀ i : Fin (t + 2), ¬ (i.val < k.val) → toCube p₂.1 i = toCube e.1 i := by
        intro i hi
        have he1 : hybrid (toCube p₂.1) (toCube p₂.2) k₂.val = toCube e.1 := by
          simpa [k₂, toCube_fromCube] using congrArg (fun v => toCube v.1) hf2
        have := congrFun he1 i
        simp only [hybrid, hk2_eq, ite_eq_right hi] at this
        exact this
      have hy1_le : ∀ i : Fin (t + 2), i.val < k.val + 1 → toCube p₁.2 i = toCube e.2 i := by
        intro i hi
        have he2 : hybrid (toCube p₁.1) (toCube p₁.2) (k₁.val + 1) = toCube e.2 := by
          simpa [k₁, toCube_fromCube] using congrArg (fun v => toCube v.2) hf1
        have := congrFun he2 i
        simp only [hybrid, hk1_eq, ite_eq_left hi] at this
        exact this
      have hy2_le : ∀ i : Fin (t + 2), i.val < k.val + 1 → toCube p₂.2 i = toCube e.2 i := by
        intro i hi
        have he2 : hybrid (toCube p₂.1) (toCube p₂.2) (k₂.val + 1) = toCube e.2 := by
          simpa [k₂, toCube_fromCube] using congrArg (fun v => toCube v.2) hf2
        have := congrFun he2 i
        simp only [hybrid, hk2_eq, ite_eq_left hi] at this
        exact this
      have h1_eq : toCube p₁.1 = toCube p₂.1 := by
        funext i
        by_cases hi : i.val < k.val
        · let j : Fin (t + 1) := ⟨i.val, by omega⟩
          have hj : enc p₁ j = enc p₂ j := congrFun heq j
          simp only [enc, show j.val < k.val from hi, ite_true] at hj
          exact hj
        · rw [hx1_ge i hi, hx2_ge i hi]
      have h2_eq : toCube p₁.2 = toCube p₂.2 := by
        funext i
        by_cases hi : i.val < k.val + 1
        · rw [hy1_le i hi, hy2_le i hi]
        · let j : Fin (t + 1) := ⟨i.val - 1, by omega⟩
          have hjsucc : j.succ = i := Fin.ext (by dsimp [j]; omega)
          have hjlt : ¬ (j.val < k.val) := by dsimp [j]; omega
          have hj : enc p₁ j = enc p₂ j := congrFun heq j
          simp only [enc, hjlt, ite_false, hjsucc] at hj
          exact hj
      exact Prod.ext ((cubeEquiv t).injective h1_eq) ((cubeEquiv t).injective h2_eq)
    calc ((L ×ˢ R).filter (fun p => f p = e)).card
        = (((L ×ˢ R).filter (fun p => f p = e)).image enc).card := (Finset.card_image_of_injOn henc_inj).symm
      _ ≤ (Finset.univ : Finset (Fin (t + 1) → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ (t + 1) := by simp
  have htotal : (L ×ˢ R).card ≤ E.card * 2 ^ (t + 1) := by
    calc (L ×ˢ R).card
        = ∑ e ∈ E, ((L ×ˢ R).filter (fun p => f p = e)).card := by
            rw [Finset.card_eq_sum_card_fiberwise hf_mem]
      _ ≤ ∑ _e ∈ E, 2 ^ (t + 1) := Finset.sum_le_sum hfiber
      _ = E.card * 2 ^ (t + 1) := by simp
  rw [Finset.card_product, hL_card, hR_card] at htotal
  exact Nat.le_of_mul_le_mul_right htotal (by positivity)

def NonConflict (e₁ e₂ : V t × V t) : Prop :=
  e₂.1 ≠ e₁.1 ∧ e₂.1 ≠ e₁.2 ∧ e₂.2 ≠ e₁.1 ∧ e₂.2 ≠ e₁.2 ∧
  ¬ GAdj e₁.1 e₂.1 ∧ ¬ GAdj e₁.1 e₂.2 ∧ ¬ GAdj e₁.2 e₂.1 ∧ ¬ GAdj e₁.2 e₂.2 ∧
  e₂.1 ≠ M0 e₁.1 ∧ e₂.1 ≠ M0 e₁.2 ∧ e₂.2 ≠ M0 e₁.1 ∧ e₂.2 ≠ M0 e₁.2

instance : DecidableRel (@NonConflict t) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

lemma NonConflict_symm {e₁ e₂ : V t × V t} (h : NonConflict e₁ e₂) : NonConflict e₂ e₁ := by
  rcases h with ⟨h1, h2, h3, h4, g1, g2, g3, g4, m1, m2, m3, m4⟩
  refine ⟨h1.symm, h3.symm, h2.symm, h4.symm,
    fun h => g1 (GAdj_symm h), fun h => g3 (GAdj_symm h),
    fun h => g2 (GAdj_symm h), fun h => g4 (GAdj_symm h),
    ?_, ?_, ?_, ?_⟩
  · intro h; exact m1 (by rw [h, M0_M0])
  · intro h; exact m3 (by rw [h, M0_M0])
  · intro h; exact m2 (by rw [h, M0_M0])
  · intro h; exact m4 (by rw [h, M0_M0])

lemma conflict_card_le
    (fwd : V t → Fin (2 ^ (t + 1)) ⊕ Fin (2 ^ (t + 1)))
    (e : V t × V t)
    (he : (fwd e.1).isLeft ∧ (fwd e.2).isRight ∧ GAdj e.1 e.2) :
    let E := Finset.univ.filter (fun e' : V t × V t =>
      (fwd e'.1).isLeft ∧ (fwd e'.2).isRight ∧ GAdj e'.1 e'.2)
    (E.filter (fun e' => ¬ NonConflict e e')).card ≤ (2 * (t + 2) + 2) * (t + 2) := by
  intro E
  let N (u : V t) : Finset (V t) := Finset.univ.image (fun k : Fin (t + 2) => fromCube (flipBit (toCube u) k))
  have hN_card : ∀ u, (N u).card ≤ t + 2 := fun u =>
    (Finset.card_image_le).trans (by simp)
  have hN_mem : ∀ {u v}, GAdj u v → v ∈ N u := by
    rintro u v ⟨k, hk⟩
    simp only [N, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨k, by rw [← hk, fromCube_toCube]⟩
  let F : Finset (V t) := N e.1 ∪ N e.2 ∪ {M0 e.1, M0 e.2}
  have hF_card : F.card ≤ 2 * (t + 2) + 2 := by
    calc F.card
        ≤ (N e.1 ∪ N e.2).card + ({M0 e.1, M0 e.2} : Finset (V t)).card := Finset.card_union_le _ _
      _ ≤ (N e.1).card + (N e.2).card + 2 := by
            gcongr
            · exact Finset.card_union_le _ _
            · exact Finset.card_le_two
      _ ≤ (t + 2) + (t + 2) + 2 := by
            have := hN_card e.1; have := hN_card e.2; omega
      _ = 2 * (t + 2) + 2 := by ring
  have hsub : E.filter (fun e' => ¬ NonConflict e e') ⊆
      F.biUnion (fun x => E.filter (fun e' => e'.1 = x ∨ e'.2 = x)) := by
    intro e' he'
    simp only [Finset.mem_filter] at he'
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    have he1_in : e.1 ∈ F := by
      simp only [F, Finset.mem_union]
      exact Or.inl (Or.inr (hN_mem (GAdj_symm he.2.2)))
    have he2_in : e.2 ∈ F := by
      simp only [F, Finset.mem_union]
      exact Or.inl (Or.inl (hN_mem he.2.2))
    by_cases h1 : e'.1 ∈ F
    · exact ⟨e'.1, h1, he'.1, Or.inl rfl⟩
    · by_cases h2 : e'.2 ∈ F
      · exact ⟨e'.2, h2, he'.1, Or.inr rfl⟩
      · exfalso
        apply he'.2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact h1 (h ▸ he1_in)
        · intro h; exact h1 (h ▸ he2_in)
        · intro h; exact h2 (h ▸ he1_in)
        · intro h; exact h2 (h ▸ he2_in)
        · intro h; exact h1 (by simp only [F, Finset.mem_union]; exact Or.inl (Or.inl (hN_mem h)))
        · intro h; exact h2 (by simp only [F, Finset.mem_union]; exact Or.inl (Or.inl (hN_mem h)))
        · intro h; exact h1 (by simp only [F, Finset.mem_union]; exact Or.inl (Or.inr (hN_mem h)))
        · intro h; exact h2 (by simp only [F, Finset.mem_union]; exact Or.inl (Or.inr (hN_mem h)))
        · intro h; exact h1 (by simp [F, h])
        · intro h; exact h1 (by simp [F, h])
        · intro h; exact h2 (by simp [F, h])
        · intro h; exact h2 (by simp [F, h])
  have hdeg : ∀ x : V t, (E.filter (fun e' => e'.1 = x ∨ e'.2 = x)).card ≤ t + 2 := by
    intro x
    cases hfx : fwd x with
    | inl _ =>
      have hsubL : E.filter (fun e' => e'.1 = x ∨ e'.2 = x) ⊆ (N x).image (fun y => (x, y)) := by
        intro e' he'
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        rcases he'.2 with rfl | rfl
        · exact Finset.mem_image.mpr ⟨e'.2, hN_mem he'.1.2.2, rfl⟩
        · simp [hfx] at he'
      exact (Finset.card_le_card hsubL).trans ((Finset.card_image_le).trans (hN_card x))
    | inr _ =>
      have hsubR : E.filter (fun e' => e'.1 = x ∨ e'.2 = x) ⊆ (N x).image (fun y => (y, x)) := by
        intro e' he'
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        rcases he'.2 with rfl | rfl
        · simp [hfx] at he'
        · exact Finset.mem_image.mpr ⟨e'.1, hN_mem (GAdj_symm he'.1.2.2), rfl⟩
      exact (Finset.card_le_card hsubR).trans ((Finset.card_image_le).trans (hN_card x))
  calc (E.filter (fun e' => ¬ NonConflict e e')).card
      ≤ (F.biUnion (fun x => E.filter (fun e' => e'.1 = x ∨ e'.2 = x))).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ F, (E.filter (fun e' => e'.1 = x ∨ e'.2 = x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ F, (t + 2) := Finset.sum_le_sum (fun x _ => hdeg x)
    _ = F.card * (t + 2) := by simp
    _ ≤ (2 * (t + 2) + 2) * (t + 2) := Nat.mul_le_mul_right _ hF_card

lemma odd_factor_not_dvd_pow_two (d m : ℕ) (hd : 2 ≤ d) :
    ¬ (2 * d * d + 2 * d ∣ 2 ^ m) := by
  intro hdvd
  have hfac : 2 * d * d + 2 * d = 2 * (d * (d + 1)) := by ring
  rw [hfac] at hdvd
  have hodd : ∃ q, Odd q ∧ 3 ≤ q ∧ q ∣ d * (d + 1) := by
    by_cases h : Odd d
    · rcases h with ⟨k, rfl⟩
      exact ⟨2 * k + 1, ⟨k, rfl⟩, by omega, dvd_mul_right (2 * k + 1) (2 * k + 1 + 1)⟩
    · rw [Nat.not_odd_iff_even] at h
      exact ⟨d + 1, h.add_one, by omega, dvd_mul_left (d + 1) d⟩
  rcases hodd with ⟨q, hq_odd, hq3, hq_dvd⟩
  have hq_dvd_pow : q ∣ 2 ^ m := dvd_trans (dvd_mul_of_dvd_right hq_dvd 2) hdvd
  have hcop : Nat.Coprime q (2 ^ m) := (Nat.coprime_two_right.mpr hq_odd).pow_right m
  have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hq_dvd_pow)
  omega

lemma exists_induced_matching
    (fwd : V t → Fin (2 ^ (t + 1)) ⊕ Fin (2 ^ (t + 1)))
    (bwd : Fin (2 ^ (t + 1)) ⊕ Fin (2 ^ (t + 1)) → V t)
    (hbf : ∀ v, bwd (fwd v) = v)
    (hfb : ∀ y, fwd (bwd y) = y) :
    let d := t + 2
    let r := 2 ^ (t + 1) / (2 * d * d + 2 * d) + 1
    ∃ edges : Fin r → V t × V t,
      (∀ i, (fwd (edges i).1).isLeft ∧ (fwd (edges i).2).isRight ∧ GAdj (edges i).1 (edges i).2) ∧
      (∀ i j, i ≠ j → NonConflict (edges i) (edges j)) := by
  intro d r
  let E : Finset (V t × V t) := Finset.univ.filter (fun e : V t × V t =>
    (fwd e.1).isLeft ∧ (fwd e.2).isRight ∧ GAdj e.1 e.2)
  have hE : 2 ^ (t + 1) ≤ E.card := cross_edges_card_ge fwd bwd hbf hfb
  let K := 2 * d * d + 2 * d
  have hK_eq : K = (2 * (t + 2) + 2) * (t + 2) := by dsimp [K, d]; ring
  suffices hgen : ∀ k : ℕ, (k = 0 ∨ (k - 1) * K < E.card) →
      ∃ edges : Fin k → V t × V t,
        (∀ i, edges i ∈ E) ∧ (∀ i j, i ≠ j → NonConflict (edges i) (edges j)) by
    have hlt : (r - 1) * K < E.card := by
      have hle : (r - 1) * K ≤ 2 ^ (t + 1) := by
        have hr1 : r - 1 = 2 ^ (t + 1) / K := Nat.add_sub_cancel _ 1
        rw [hr1]
        exact Nat.div_mul_le_self _ _
      have hne : (r - 1) * K ≠ 2 ^ (t + 1) := by
        intro heq
        exact odd_factor_not_dvd_pow_two d (t + 1) (by dsimp [d]; omega) ⟨r - 1, by rw [← heq, mul_comm]⟩
      omega
    rcases hgen r (Or.inr hlt) with ⟨edges, hmem, hnc⟩
    refine ⟨edges, fun i => ?_, hnc⟩
    have hi := hmem i
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    have hprev : k = 0 ∨ (k - 1) * K < E.card := by
      rcases k with _ | k'
      · exact Or.inl rfl
      · right
        rcases hk with h0 | hlt
        · exact absurd h0 (Nat.succ_ne_zero _)
        · have hKpos : 0 < K := by dsimp [K, d]; positivity
          have : k' * K < (k' + 1) * K := by nlinarith
          simp only [Nat.add_sub_cancel] at hlt ⊢
          omega
    rcases ih hprev with ⟨edges, hmem, hnc⟩
    let bad : Finset (V t × V t) :=
      (Finset.univ : Finset (Fin k)).biUnion (fun i => E.filter (fun e' => ¬ NonConflict (edges i) e'))
    have hbad : bad.card ≤ k * K := by
      calc bad.card
          ≤ ∑ i : Fin k, (E.filter (fun e' => ¬ NonConflict (edges i) e')).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, K := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hi := hmem i
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rw [hK_eq]
              exact conflict_card_le fwd (edges i) hi
        _ = k * K := by simp
    have hlt_E : k * K < E.card := by
      rcases hk with h0 | hlt
      · exact absurd h0 (Nat.succ_ne_zero _)
      · simpa using hlt
    have hnonempty : (E \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : E ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    rcases hnonempty with ⟨e_new, he_new⟩
    rw [Finset.mem_sdiff] at he_new
    refine ⟨Fin.snoc edges e_new, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using he_new.1
      · intro j; simpa using hmem j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · intro hij; exact absurd rfl hij
        · intro j' _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hnotbad : e_new ∉ E.filter (fun e' => ¬ NonConflict (edges j') e') := by
            intro hm
            exact he_new.2 (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hm⟩)
          simp only [Finset.mem_filter, he_new.1, true_and, not_not] at hnotbad
          exact NonConflict_symm hnotbad
      · intro i' j
        refine Fin.lastCases ?_ ?_ j
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hnotbad : e_new ∉ E.filter (fun e' => ¬ NonConflict (edges i') e') := by
            intro hm
            exact he_new.2 (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hm⟩)
          simp only [Finset.mem_filter, he_new.1, true_and, not_not] at hnotbad
          exact hnotbad
        · intro j' hij
          simp only [Fin.snoc_castSucc]
          exact hnc i' j' (fun h => hij (congrArg Fin.castSucc h))

end Hypercube

section EdgeCounting

variable {t : ℕ}

lemma edge_sum_eq_interCard
    {p r : ℕ}
    (edges : Fin r → V t × V t)
    (hG : ∀ i, GAdj (edges i).1 (edges i).2)
    (hnc : ∀ i j, i ≠ j → NonConflict (edges i) (edges j))
    (A B : Fin r → Bool) :
    let z : V t → Bool := fun v =>
      decide (∃ i : Fin r, (A i = true ∧ v = (edges i).1) ∨ (B i = true ∧ v = (edges i).2))
    (Finset.sum (Finset.univ : Finset Bool) (fun c =>
      Finset.sum (Finset.univ : Finset (Fin (t + 1))) (fun b =>
        Finset.sum (Finset.filter (fun w : Fin (t + 1) → Bool => w b = false) (Finset.univ : Finset (Fin (t + 1) → Bool))) (fun w =>
          (if z (c, w) then (1 : ZMod p) else 0) *
          (if z (c, fun i => if i = b then true else w i) then (1 : ZMod p) else 0)))))
    + (Finset.sum (Finset.univ : Finset (Fin (t + 1) → Bool)) (fun w =>
        (if z (false, w) then (1 : ZMod p) else 0) *
        (if z (true, fun i => if i = ⟨0, Nat.succ_pos t⟩ then !(w i) else w i) then (1 : ZMod p) else 0)))
    = (((Finset.univ.filter (fun i : Fin r => A i = true ∧ B i = true)).card : ℕ) : ZMod p) := by
  intro z
  have hpair : ∀ u v : V t, GAdj u v → z u = true → z v = true →
      ∃ i : Fin r, A i = true ∧ B i = true ∧ ((u = (edges i).1 ∧ v = (edges i).2) ∨ (u = (edges i).2 ∧ v = (edges i).1)) := by
    intro u v huv hzu hzv
    have hu : ∃ i, (A i = true ∧ u = (edges i).1) ∨ (B i = true ∧ u = (edges i).2) := by
      simpa [z] using hzu
    have hv : ∃ j, (A j = true ∧ v = (edges j).1) ∨ (B j = true ∧ v = (edges j).2) := by
      simpa [z] using hzv
    rcases hu with ⟨i, ⟨hAi, rfl⟩ | ⟨hBi, rfl⟩⟩ <;> rcases hv with ⟨j, ⟨hAj, rfl⟩ | ⟨hBj, rfl⟩⟩
    · by_cases hij : i = j
      · subst hij; exact absurd huv (GAdj_irrefl _)
      · exact absurd huv (hnc i j hij).2.2.2.2.1
    · by_cases hij : i = j
      · subst hij; exact ⟨i, hAi, hBj, Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd huv (hnc i j hij).2.2.2.2.2.1
    · by_cases hij : i = j
      · subst hij; exact ⟨i, hAj, hBi, Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd huv (hnc i j hij).2.2.2.2.2.2.1
    · by_cases hij : i = j
      · subst hij; exact absurd huv (GAdj_irrefl _)
      · exact absurd huv (hnc i j hij).2.2.2.2.2.2.2.1
  let I_act := Finset.univ.filter (fun i : Fin r => A i = true ∧ B i = true)
  let I_cross := I_act.filter (fun i => (edges i).1.1 ≠ (edges i).2.1)
  let I_intra := I_act.filter (fun i => (edges i).1.1 = (edges i).2.1)
  have hI_split : I_act.card = I_intra.card + I_cross.card := by
    have hdisj_I : Disjoint I_intra I_cross := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [I_intra, I_cross, Finset.mem_filter] at hi1 hi2
      exact hi2.2 hi1.2
    have hunion : I_intra ∪ I_cross = I_act := by
      ext i
      simp only [I_intra, I_cross, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj_I]
  have hcross_eq :
      (Finset.sum (Finset.univ : Finset (Fin (t + 1) → Bool)) (fun w =>
        (if z (false, w) then (1 : ZMod p) else 0) *
        (if z (true, fun i => if i = ⟨0, Nat.succ_pos t⟩ then !(w i) else w i) then (1 : ZMod p) else 0)))
      = (I_cross.card : ZMod p) := by
    have hterm : ∀ w : Fin (t + 1) → Bool,
        (if z (false, w) then (1 : ZMod p) else 0) *
        (if z (true, flip0 w) then (1 : ZMod p) else 0) =
        if z (false, w) = true ∧ z (true, flip0 w) = true then (1 : ZMod p) else 0 := by
      intro w
      cases z (false, w) <;> cases z (true, flip0 w) <;> simp
    have hfun : (fun w : Fin (t + 1) → Bool =>
        (if z (false, w) then (1 : ZMod p) else 0) *
        (if z (true, fun i => if i = ⟨0, Nat.succ_pos t⟩ then !(w i) else w i) then (1 : ZMod p) else 0)) =
      (fun w => if z (false, w) = true ∧ z (true, flip0 w) = true then (1 : ZMod p) else 0) := by
      funext w; exact hterm w
    rw [hfun, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun w hw => ?_) ?_ ?_ ?_
    · have hw' : z (false, w) = true ∧ z (true, flip0 w) = true := by simpa using hw
      have hadj : GAdj (false, w) (true, flip0 w) :=
        ⟨0, by funext j; refine Fin.cases (by simp [toCube, flipBit]) (fun m => by simp [toCube, flipBit, flip0_flip0]) j⟩
      exact Classical.choose (hpair _ _ hadj hw'.1 hw'.2)
    · intro w hw
      have hw' : z (false, w) = true ∧ z (true, flip0 w) = true := by simpa using hw
      have hadj : GAdj (false, w) (true, flip0 w) :=
        ⟨0, by funext j; refine Fin.cases (by simp [toCube, flipBit]) (fun m => by simp [toCube, flipBit, flip0_flip0]) j⟩
      have hspec := Classical.choose_spec (hpair _ _ hadj hw'.1 hw'.2)
      simp only [I_cross, I_act, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hspec.1, hspec.2.1⟩, ?_⟩
      rcases hspec.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; simp
      · rw [← h1, ← h2]; simp
    · intro w₁ hw₁ w₂ hw₂ heq
      have hw₁' : z (false, w₁) = true ∧ z (true, flip0 w₁) = true := by simpa using hw₁
      have hw₂' : z (false, w₂) = true ∧ z (true, flip0 w₂) = true := by simpa using hw₂
      have hadj₁ : GAdj (false, w₁) (true, flip0 w₁) := ⟨0, by funext j; refine Fin.cases (by simp [toCube, flipBit]) (fun m => by simp [toCube, flipBit, flip0_flip0]) j⟩
      have hadj₂ : GAdj (false, w₂) (true, flip0 w₂) := ⟨0, by funext j; refine Fin.cases (by simp [toCube, flipBit]) (fun m => by simp [toCube, flipBit, flip0_flip0]) j⟩
      have hs₁ := Classical.choose_spec (hpair _ _ hadj₁ hw₁'.1 hw₁'.2)
      have hs₂ := Classical.choose_spec (hpair _ _ hadj₂ hw₂'.1 hw₂'.2)
      rw [heq] at hs₁
      rcases hs₁.2.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hs₂.2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact congrArg Prod.snd (h1a.trans h2a.symm)
      · exact absurd (congrArg Prod.fst (h1a.trans h2b.symm)) (by simp)
      · exact absurd (congrArg Prod.fst (h1b.trans h2a.symm)) (by simp)
      · exact congrArg Prod.snd (h1a.trans h2a.symm)
    · intro i hi
      simp only [I_cross, I_act, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hG i with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have := (flipBit_eq_iff (toCube (edges i).1) (toCube (edges i).2) k).mp hk |>.2 0 (Ne.symm hne)
        simp [toCube] at this
        exact hi.2 this.symm
      subst hk0
      cases hc1 : (edges i).1.1 with
      | false =>
        have hc2 : (edges i).2.1 = true := by cases h : (edges i).2.1 <;> simp_all
        have hw2 : (edges i).2.2 = flip0 (edges i).1.2 := by
          have htail : flip0 (edges i).2.2 = (edges i).1.2 := by
            funext m
            have := congrFun hk m.succ
            simp [toCube, flipBit, hc1, hc2] at this
            exact this
          rw [← htail, flip0_flip0]
        refine ⟨(edges i).1.2, ?_, ?_⟩
        · have hz1 : z (false, (edges i).1.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inl ⟨hi.1.1, by ext <;> simp [hc1]⟩⟩
          have hz2 : z (true, flip0 (edges i).1.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inr ⟨hi.1.2, by ext <;> simp [hc2, hw2]⟩⟩
          simp [hz1, hz2]
        · have hadj : GAdj (false, (edges i).1.2) (true, flip0 (edges i).1.2) :=
            ⟨0, by funext j; refine Fin.cases (by simp [toCube, flipBit]) (fun m => by simp [toCube, flipBit, flip0_flip0]) j⟩
          have hz1 : z (false, (edges i).1.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inl ⟨hi.1.1, by ext <;> simp [hc1]⟩⟩
          have hz2 : z (true, flip0 (edges i).1.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inr ⟨hi.1.2, by ext <;> simp [hc2, hw2]⟩⟩
          have hspec := Classical.choose_spec (hpair _ _ hadj hz1 hz2)
          let j := Classical.choose (hpair _ _ hadj hz1 hz2)
          by_contra hne
          have h1eq : (false, (edges i).1.2) = (edges i).1 := by ext <;> simp [hc1]
          rcases hspec.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hnc i j (Ne.symm hne)).1 (h1.symm.trans h1eq)
          · exact (hnc i j (Ne.symm hne)).2.2.1 (h1.symm.trans h1eq)
      | true =>
        have hc2 : (edges i).2.1 = false := by cases h : (edges i).2.1 <;> simp_all
        have hw1 : (edges i).1.2 = flip0 (edges i).2.2 := by
          have htail : (edges i).2.2 = flip0 (edges i).1.2 := by
            funext m
            have := congrFun hk m.succ
            simp [toCube, flipBit, hc1, hc2] at this
            exact this
          rw [htail, flip0_flip0]
        refine ⟨(edges i).2.2, ?_, ?_⟩
        · have hz1 : z (false, (edges i).2.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inr ⟨hi.1.2, by ext <;> simp [hc2]⟩⟩
          have hz2 : z (true, flip0 (edges i).2.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inl ⟨hi.1.1, by ext <;> simp [hc1, hw1]⟩⟩
          simp [hz1, hz2]
        · have hadj : GAdj (false, (edges i).2.2) (true, flip0 (edges i).2.2) :=
            ⟨0, by funext j; refine Fin.cases (by simp [toCube, flipBit]) (fun m => by simp [toCube, flipBit, flip0_flip0]) j⟩
          have hz1 : z (false, (edges i).2.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inr ⟨hi.1.2, by ext <;> simp [hc2]⟩⟩
          have hz2 : z (true, flip0 (edges i).2.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inl ⟨hi.1.1, by ext <;> simp [hc1, hw1]⟩⟩
          have hspec := Classical.choose_spec (hpair _ _ hadj hz1 hz2)
          let j := Classical.choose (hpair _ _ hadj hz1 hz2)
          by_contra hne
          have h1eq : (false, (edges i).2.2) = (edges i).2 := by ext <;> simp [hc2]
          rcases hspec.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hnc i j (Ne.symm hne)).2.1 (h1.symm.trans h1eq)
          · exact (hnc i j (Ne.symm hne)).2.2.2.1 (h1.symm.trans h1eq)
  have hintra_eq :
      (Finset.sum (Finset.univ : Finset Bool) (fun c =>
        Finset.sum (Finset.univ : Finset (Fin (t + 1))) (fun b =>
          Finset.sum (Finset.filter (fun w : Fin (t + 1) → Bool => w b = false) (Finset.univ : Finset (Fin (t + 1) → Bool))) (fun w =>
            (if z (c, w) then (1 : ZMod p) else 0) *
            (if z (c, fun i => if i = b then true else w i) then (1 : ZMod p) else 0)))))
      = (I_intra.card : ZMod p) := by
    let S_intra : Finset (Bool × Fin (t + 1) × (Fin (t + 1) → Bool)) :=
      Finset.univ.filter (fun x => x.2.2 x.2.1 = false ∧
        z (x.1, x.2.2) = true ∧ z (x.1, fun i => if i = x.2.1 then true else x.2.2 i) = true)
    have hsum_eq :
        (Finset.sum (Finset.univ : Finset Bool) (fun c =>
          Finset.sum (Finset.univ : Finset (Fin (t + 1))) (fun b =>
            Finset.sum (Finset.filter (fun w : Fin (t + 1) → Bool => w b = false) (Finset.univ : Finset (Fin (t + 1) → Bool))) (fun w =>
              (if z (c, w) then (1 : ZMod p) else 0) *
              (if z (c, fun i => if i = b then true else w i) then (1 : ZMod p) else 0)))))
        = (S_intra.card : ZMod p) := by
      have hterm : ∀ (c : Bool) (b : Fin (t + 1)) (w : Fin (t + 1) → Bool),
          (if z (c, w) then (1 : ZMod p) else 0) *
          (if z (c, fun i => if i = b then true else w i) then (1 : ZMod p) else 0) =
          if z (c, w) = true ∧ z (c, fun i => if i = b then true else w i) = true then (1 : ZMod p) else 0 := by
        intro c b w; cases z (c, w) <;> cases z (c, fun i => if i = b then true else w i) <;> simp
      simp_rw [hterm, Finset.sum_boole]
      rw [show S_intra.card = ∑ c : Bool, ∑ b : Fin (t + 1),
          ((Finset.univ.filter (fun w : Fin (t + 1) → Bool => w b = false)).filter
            (fun w => z (c, w) = true ∧ z (c, fun i => if i = b then true else w i) = true)).card by
        simp only [S_intra, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h1 : w b = false <;> simp [h1]]
      push_cast; rfl
    rw [hsum_eq]
    congr 1
    have hadj_intra : ∀ (c : Bool) (b : Fin (t + 1)) (w : Fin (t + 1) → Bool),
        w b = false → GAdj (c, w) (c, fun i => if i = b then true else w i) := by
      intro c b w hwb
      refine ⟨b.succ, ?_⟩
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [toCube, flipBit, Function.update_of_ne (Fin.succ_ne_zero b).symm]
      · intro m
        cases c with
        | false =>
          by_cases hm : m = b
          · subst hm; simp [toCube, flipBit, hwb]
          · simp [toCube, flipBit, hm, Fin.succ_injective _ |>.ne hm]
        | true =>
          by_cases hm : m = b
          · subst hm
            simp only [toCube, flipBit, Fin.cons_succ, ite_true, Function.update_self, flip0]
            split_ifs <;> simp [hwb]
          · simp only [toCube, flipBit, Fin.cons_succ, ite_true,
              Function.update_of_ne (Fin.succ_injective _ |>.ne hm), flip0]
            split_ifs <;> simp
    refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
    · have hx' : x.2.2 x.2.1 = false ∧ z (x.1, x.2.2) = true ∧
          z (x.1, fun i => if i = x.2.1 then true else x.2.2 i) = true := by simpa [S_intra] using hx
      exact Classical.choose (hpair _ _ (hadj_intra x.1 x.2.1 x.2.2 hx'.1) hx'.2.1 hx'.2.2)
    · intro x hx
      have hx' : x.2.2 x.2.1 = false ∧ z (x.1, x.2.2) = true ∧
          z (x.1, fun i => if i = x.2.1 then true else x.2.2 i) = true := by simpa [S_intra] using hx
      have hs := Classical.choose_spec (hpair _ _ (hadj_intra x.1 x.2.1 x.2.2 hx'.1) hx'.2.1 hx'.2.2)
      simp only [I_intra, I_act, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hs.1, hs.2.1⟩, ?_⟩
      rcases hs.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
      · rw [← h1, ← h2]
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁.2.2 x₁.2.1 = false ∧ z (x₁.1, x₁.2.2) = true ∧
          z (x₁.1, fun i => if i = x₁.2.1 then true else x₁.2.2 i) = true := by simpa [S_intra] using hx₁
      have hx₂' : x₂.2.2 x₂.2.1 = false ∧ z (x₂.1, x₂.2.2) = true ∧
          z (x₂.1, fun i => if i = x₂.2.1 then true else x₂.2.2 i) = true := by simpa [S_intra] using hx₂
      have hs₁ := Classical.choose_spec (hpair _ _ (hadj_intra x₁.1 x₁.2.1 x₁.2.2 hx₁'.1) hx₁'.2.1 hx₁'.2.2)
      have hs₂ := Classical.choose_spec (hpair _ _ (hadj_intra x₂.1 x₂.2.1 x₂.2.2 hx₂'.1) hx₂'.2.1 hx₂'.2.2)
      rw [heq] at hs₁
      have hsame : ((x₁.1, x₁.2.2) = (x₂.1, x₂.2.2) ∧
          (x₁.1, fun i => if i = x₁.2.1 then true else x₁.2.2 i) = (x₂.1, fun i => if i = x₂.2.1 then true else x₂.2.2 i)) ∨
          ((x₁.1, x₁.2.2) = (x₂.1, fun i => if i = x₂.2.1 then true else x₂.2.2 i) ∧
          (x₁.1, fun i => if i = x₁.2.1 then true else x₁.2.2 i) = (x₂.1, x₂.2.2)) := by
        rcases hs₁.2.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hs₂.2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Or.inl ⟨h1a.trans h2a.symm, h1b.trans h2b.symm⟩
        · exact Or.inr ⟨h1a.trans h2b.symm, h1b.trans h2a.symm⟩
        · exact Or.inr ⟨h1a.trans h2b.symm, h1b.trans h2a.symm⟩
        · exact Or.inl ⟨h1a.trans h2a.symm, h1b.trans h2b.symm⟩
      rcases hsame with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hc : x₁.1 = x₂.1 := (Prod.mk.inj hA).1
        have hw : x₁.2.2 = x₂.2.2 := (Prod.mk.inj hA).2
        have hb : x₁.2.1 = x₂.2.1 := by
          by_contra hne
          have := congrFun (Prod.mk.inj hB).2 x₁.2.1
          simp only [ite_true, ite_eq_right hne, ← hw, hx₁'.1] at this
          exact Bool.noConfusion this
        rcases x₁ with ⟨c₁, b₁, w₁⟩; rcases x₂ with ⟨c₂, b₂, w₂⟩
        simp_all
      · exfalso
        have hwA := (Prod.mk.inj hA).2
        have hwB := (Prod.mk.inj hB).2
        have h1 := congrFun hwA x₂.2.1
        simp only [ite_true] at h1
        have h2 := congrFun hwB x₂.2.1
        simp only [hx₂'.1] at h2
        by_cases hb : x₂.2.1 = x₁.2.1
        · rw [hb] at h2; simp at h2
        · simp [hb, h1] at h2
    · intro i hi
      simp only [I_intra, I_act, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hG i with ⟨k, hk⟩
      have hk_ne0 : k ≠ 0 := by
        intro h0; subst h0
        have := (flipBit_eq_iff (toCube (edges i).1) (toCube (edges i).2) 0).mp hk |>.1
        simp [toCube, hi.2] at this
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hk_ne0
      let c := (edges i).1.1
      have hc2 : (edges i).2.1 = c := hi.2.symm
      have hdiff_b : (edges i).2.2 b = !((edges i).1.2 b) := by
        have := (flipBit_eq_iff (toCube (edges i).1) (toCube (edges i).2) b.succ).mp hk |>.1
        cases hc : c with
        | false =>
          have h1 : (edges i).1.1 = false := hc
          have h2 : (edges i).2.1 = false := hc2.trans hc
          simpa [toCube, h1, h2] using this
        | true =>
          have h1 : (edges i).1.1 = true := hc
          have h2 : (edges i).2.1 = true := hc2.trans hc
          simp only [toCube, h1, h2, Fin.cons_succ, ite_true, flip0] at this
          split_ifs at this
          · cases h1' : (edges i).1.2 b <;> cases h2' : (edges i).2.2 b <;> simp_all
          · exact this
      have hsame_other : ∀ m, m ≠ b → (edges i).2.2 m = (edges i).1.2 m := by
        intro m hm
        have := (flipBit_eq_iff (toCube (edges i).1) (toCube (edges i).2) b.succ).mp hk |>.2 m.succ (Fin.succ_injective _ |>.ne hm)
        cases hc : c with
        | false =>
          have h1 : (edges i).1.1 = false := hc
          have h2 : (edges i).2.1 = false := hc2.trans hc
          simpa [toCube, h1, h2] using this
        | true =>
          have h1 : (edges i).1.1 = true := hc
          have h2 : (edges i).2.1 = true := hc2.trans hc
          simp only [toCube, h1, h2, Fin.cons_succ, ite_true, flip0] at this
          split_ifs at this
          · cases h1' : (edges i).1.2 m <;> cases h2' : (edges i).2.2 m <;> simp_all
          · exact this
      cases hwb : (edges i).1.2 b with
      | false =>
        have hw2_eq : (fun m => if m = b then true else (edges i).1.2 m) = (edges i).2.2 := by
          funext m
          by_cases hm : m = b
          · subst hm; simp [hdiff_b, hwb]
          · simp [hm, hsame_other m hm]
        refine ⟨(c, b, (edges i).1.2), ?_, ?_⟩
        · have hz1 : z (c, (edges i).1.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inl ⟨hi.1.1, by ext <;> simp [c]⟩⟩
          have hz2 : z (c, fun m => if m = b then true else (edges i).1.2 m) = true := by
            rw [hw2_eq]
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inr ⟨hi.1.2, by ext <;> simp [hc2]⟩⟩
          simp only [S_intra, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hwb, hz1, hz2⟩
        · have hz1 : z (c, (edges i).1.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inl ⟨hi.1.1, by ext <;> simp [c]⟩⟩
          have hz2 : z (c, fun m => if m = b then true else (edges i).1.2 m) = true := by
            rw [hw2_eq]
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inr ⟨hi.1.2, by ext <;> simp [hc2]⟩⟩
          have hspec := Classical.choose_spec (hpair _ _ (hadj_intra c b (edges i).1.2 hwb) hz1 hz2)
          let j := Classical.choose (hpair _ _ (hadj_intra c b (edges i).1.2 hwb) hz1 hz2)
          by_contra hne
          have h1eq : (c, (edges i).1.2) = (edges i).1 := by ext <;> simp [c]
          rcases hspec.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hnc i j (Ne.symm hne)).1 (h1.symm.trans h1eq)
          · exact (hnc i j (Ne.symm hne)).2.2.1 (h1.symm.trans h1eq)
      | true =>
        have hwb2 : (edges i).2.2 b = false := by simp [hdiff_b, hwb]
        have hw1_eq : (fun m => if m = b then true else (edges i).2.2 m) = (edges i).1.2 := by
          funext m
          by_cases hm : m = b
          · subst hm; simp [hwb]
          · simp [hm, (hsame_other m hm).symm]
        refine ⟨(c, b, (edges i).2.2), ?_, ?_⟩
        · have hz1 : z (c, (edges i).2.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inr ⟨hi.1.2, by ext <;> simp [hc2]⟩⟩
          have hz2 : z (c, fun m => if m = b then true else (edges i).2.2 m) = true := by
            rw [hw1_eq]
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inl ⟨hi.1.1, by ext <;> simp [c]⟩⟩
          simp only [S_intra, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hwb2, hz1, hz2⟩
        · have hz1 : z (c, (edges i).2.2) = true := by
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inr ⟨hi.1.2, by ext <;> simp [hc2]⟩⟩
          have hz2 : z (c, fun m => if m = b then true else (edges i).2.2 m) = true := by
            rw [hw1_eq]
            simp only [z, decide_eq_true_eq]
            exact ⟨i, Or.inl ⟨hi.1.1, by ext <;> simp [c]⟩⟩
          have hspec := Classical.choose_spec (hpair _ _ (hadj_intra c b (edges i).2.2 hwb2) hz1 hz2)
          let j := Classical.choose (hpair _ _ (hadj_intra c b (edges i).2.2 hwb2) hz1 hz2)
          by_contra hne
          have h1eq : (c, (edges i).2.2) = (edges i).2 := by ext <;> simp [hc2]
          rcases hspec.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hnc i j (Ne.symm hne)).2.1 (h1.symm.trans h1eq)
          · exact (hnc i j (Ne.symm hne)).2.2.2.1 (h1.symm.trans h1eq)
  rw [hintra_eq, hcross_eq, hI_split]
  push_cast; rfl

end EdgeCounting

section RankAndMobius

def HasRankLE {K : Type*} [CommRing K] {α β : Type*} (M : α → β → K) (W : ℕ) : Prop :=
  ∃ (a : Fin W → α → K) (b : Fin W → β → K), ∀ x y, M x y = ∑ w : Fin W, a w x * b w y

lemma HasRankLE.add {K : Type*} [CommRing K] {α β : Type*}
    {M₁ M₂ : α → β → K} {W₁ W₂ : ℕ}
    (h₁ : HasRankLE M₁ W₁) (h₂ : HasRankLE M₂ W₂) :
    HasRankLE (fun x y => M₁ x y + M₂ x y) (W₁ + W₂) := by
  rcases h₁ with ⟨a₁, b₁, h₁⟩
  rcases h₂ with ⟨a₂, b₂, h₂⟩
  refine ⟨Fin.append a₁ a₂, Fin.append b₁ b₂, fun x y => ?_⟩
  dsimp only
  rw [h₁ x y, h₂ x y, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_right]

lemma HasRankLE.mul {K : Type*} [CommRing K] {α β : Type*}
    {M₁ M₂ : α → β → K} {W₁ W₂ : ℕ}
    (h₁ : HasRankLE M₁ W₁) (h₂ : HasRankLE M₂ W₂) :
    HasRankLE (fun x y => M₁ x y * M₂ x y) (W₁ * W₂) := by
  rcases h₁ with ⟨a₁, b₁, h₁⟩
  rcases h₂ with ⟨a₂, b₂, h₂⟩
  let e := finProdFinEquiv (m := W₁) (n := W₂)
  refine ⟨fun w x => a₁ (e.symm w).1 x * a₂ (e.symm w).2 x,
          fun w y => b₁ (e.symm w).1 y * b₂ (e.symm w).2 y, fun x y => ?_⟩
  dsimp only
  rw [h₁ x y, h₂ x y, Finset.sum_mul_sum]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma HasRankLE.const {K : Type*} [CommRing K] {α β : Type*} (c : K) :
    HasRankLE (fun (_ : α) (_ : β) => c) 1 :=
  ⟨fun _ _ => c, fun _ _ => 1, fun _ _ => by simp⟩

lemma HasRankLE.pow {K : Type*} [CommRing K] {α β : Type*}
    {M : α → β → K} {W : ℕ} (h : HasRankLE M W) :
    ∀ k : ℕ, HasRankLE (fun x y => (M x y) ^ k) (W ^ k)
  | 0 => by simpa using HasRankLE.const (1 : K)
  | k + 1 => by
      have ih := HasRankLE.pow h k
      simpa [pow_succ] using ih.mul h

lemma HasRankLE.sum {K : Type*} [CommRing K] {α β : Type*}
    {n : ℕ} (M : Fin n → α → β → K) (W : Fin n → ℕ)
    (h : ∀ i, HasRankLE (M i) (W i)) :
    HasRankLE (fun x y => ∑ i : Fin n, M i x y) (∑ i : Fin n, W i) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun _ _ => by simp⟩
  | succ n ih =>
    have h1 := ih (fun i => M i.castSucc) (fun i => W i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    have hadd := h1.add h2
    simpa [Fin.sum_univ_castSucc] using hadd

lemma card_le_of_HasRankLE_of_inj {K : Type*} [Field K] {α : Type*} [Fintype α] [DecidableEq α]
    {M : α → α → K} {N : ℕ}
    (hR : HasRankLE M N)
    (hinj : ∀ f : α → K, (∀ x, ∑ y, M x y * f y = 0) → f = 0) :
    Fintype.card α ≤ N := by
  rcases hR with ⟨a, b, hM⟩
  let L : (α → K) →ₗ[K] (Fin N → K) :=
    { toFun := fun f w => ∑ y, b w y * f y
      map_add' := fun f g => by funext w; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by funext w; simp [Finset.mul_sum, mul_left_comm] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply hinj f
    intro x
    calc ∑ y, M x y * f y
        = ∑ y, (∑ w : Fin N, a w x * b w y) * f y := by simp_rw [hM]
      _ = ∑ y, ∑ w : Fin N, a w x * (b w y * f y) := by
            refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w : Fin N, a w x * ∑ y, b w y * f y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
            refine Finset.sum_eq_zero fun w _ => ?_
            have hw : ∑ y, b w y * f y = 0 := congrFun hf w
            rw [hw, mul_zero]
  have hrank := LinearMap.finrank_le_finrank_of_injective hL_inj
  simpa [Module.finrank_pi] using hrank

def mobiusCoeff (p C k : ℕ) : ZMod p :=
  (k.factorial : ZMod p) * (∏ i ∈ Finset.range (k + 1), ((C - i : ℕ) : ZMod p))⁻¹

lemma mobiusCoeff_ne_zero {p : ℕ} [Fact p.Prime] {C k : ℕ} (hkC : k < C) (hCp : C < p) :
    mobiusCoeff p C k ≠ 0 := by
  unfold mobiusCoeff
  apply mul_ne_zero
  · have hndvd : ¬ p ∣ k.factorial := by
      rw [Nat.Prime.dvd_factorial (Fact.out)]
      omega
    exact fun h => hndvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  · apply inv_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    have hpos : 0 < C - i := by omega
    have hlt : C - i < p := by omega
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (C - i) p).mp h0
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

lemma mobiusCoeff_add_succ {p : ℕ} [Fact p.Prime] {C k : ℕ} (hkC : k + 1 < C) (hCp : C < p) :
    mobiusCoeff p C k + mobiusCoeff p C (k + 1) = mobiusCoeff p (C - 1) k := by
  unfold mobiusCoeff
  set P := ∏ i ∈ Finset.range (k + 1), ((C - i : ℕ) : ZMod p)
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (C - i) p).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hCk1_ne : ((C - (k + 1) : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (C - (k + 1)) p).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hP_succ : ∏ i ∈ Finset.range (k + 2), ((C - i : ℕ) : ZMod p) = P * ((C - (k + 1) : ℕ) : ZMod p) := by
    rw [Finset.prod_range_succ]
  have hP_shift : P * ((C - (k + 1) : ℕ) : ZMod p) = (C : ZMod p) * ∏ i ∈ Finset.range (k + 1), (((C - 1) - i : ℕ) : ZMod p) := by
    rw [← hP_succ, Finset.prod_range_succ']
    simp only [Nat.sub_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; omega
  have hP1_ne : (∏ i ∈ Finset.range (k + 1), (((C - 1) - i : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hP_shift
    exact mul_ne_zero hP_ne hCk1_ne hP_shift
  have hC_sub : ((C - (k + 1) : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = (C : ZMod p) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  rw [hP_succ, mul_inv, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hP_ne, hCk1_ne, hP1_ne]
  have h1 : (C : ZMod p) * ∏ i ∈ Finset.range (k + 1), (((C - 1) - i : ℕ) : ZMod p) =
      P * ((C - (k + 1) : ℕ) : ZMod p) := hP_shift.symm
  rw [hC_sub, mul_assoc, h1]; ring

lemma inv_sub_eq_sum_mobius {p : ℕ} [Fact p.Prime] :
    ∀ m C : ℕ, m < C → C < p →
      ((C - m : ℕ) : ZMod p)⁻¹ = ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * mobiusCoeff p C k
  | 0, C, _h0C, _ => by
      simp [mobiusCoeff]
  | m + 1, C, hmC, hCp => by
      have ih := inv_sub_eq_sum_mobius m (C - 1) (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le C 1) hCp)
      have hsub : C - (m + 1) = (C - 1) - m := by omega
      rw [hsub, ih]
      have hsplit : ∑ k ∈ Finset.range (m + 2), (Nat.choose (m + 1) k : ZMod p) * mobiusCoeff p C k =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * (mobiusCoeff p C k + mobiusCoeff p C (k + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
        have hpascal : ∑ k ∈ Finset.range (m + 1), (Nat.choose (m + 1) (k + 1) : ZMod p) * mobiusCoeff p C (k + 1) =
            ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * mobiusCoeff p C (k + 1) +
            ∑ k ∈ Finset.range (m + 1), (Nat.choose m (k + 1) : ZMod p) * mobiusCoeff p C (k + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
        rw [hpascal]
        have hshift : mobiusCoeff p C 0 + ∑ k ∈ Finset.range (m + 1), (Nat.choose m (k + 1) : ZMod p) * mobiusCoeff p C (k + 1) =
            ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * mobiusCoeff p C k := by
          rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
          rw [Finset.sum_range_succ']
          simp [add_comm]
        calc ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * mobiusCoeff p C (k + 1) +
             ∑ k ∈ Finset.range (m + 1), (Nat.choose m (k + 1) : ZMod p) * mobiusCoeff p C (k + 1) +
             mobiusCoeff p C 0
            = ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * mobiusCoeff p C (k + 1) +
              (mobiusCoeff p C 0 + ∑ k ∈ Finset.range (m + 1), (Nat.choose m (k + 1) : ZMod p) * mobiusCoeff p C (k + 1)) := by ring
          _ = ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * mobiusCoeff p C (k + 1) +
              ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * mobiusCoeff p C k := by rw [hshift]
          _ = ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * (mobiusCoeff p C k + mobiusCoeff p C (k + 1)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [mobiusCoeff_add_succ (by omega) hCp]

lemma inv_interCard_inj {p r C : ℕ} [Fact p.Prime] (hrC : r < C) (hCp : C < p) :
    ∀ f : (Fin r → Bool) → ZMod p,
      (∀ A : Fin r → Bool,
        ∑ B : Fin r → Bool,
          ((C - (Finset.univ.filter (fun i : Fin r => A i = true ∧ B i = true)).card : ℕ) : ZMod p)⁻¹ * f B = 0) →
      f = 0 := by
  intro f hzero
  let toSet : (Fin r → Bool) ≃ Finset (Fin r) :=
    { toFun := fun A => Finset.univ.filter (fun i => A i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun A => by funext i; simp
      right_inv := fun S => by ext i; simp }
  let f' : Finset (Fin r) → ZMod p := fun S => f (toSet.symm S)
  have hzero' : ∀ A : Finset (Fin r),
      ∑ B : Finset (Fin r), ((C - (A ∩ B).card : ℕ) : ZMod p)⁻¹ * f' B = 0 := by
    intro A
    have h := hzero (toSet.symm A)
    rw [← toSet.symm.sum_comp] at h
    convert h using 1
    refine Finset.sum_congr rfl fun B _ => ?_
    have hcard : (Finset.univ.filter (fun i : Fin r => toSet.symm A i = true ∧ toSet.symm B i = true)).card = (A ∩ B).card := by
      congr 1; ext i; simp [toSet]
    rw [hcard]
  have hexpand : ∀ A B : Finset (Fin r),
      ((C - (A ∩ B).card : ℕ) : ZMod p)⁻¹ = ∑ S ∈ (A ∩ B).powerset, mobiusCoeff p C S.card := by
    intro A B
    have hle : (A ∩ B).card ≤ r := (Finset.card_le_univ _).trans (by simp)
    rw [inv_sub_eq_sum_mobius (A ∩ B).card C (by omega) hCp]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range ((A ∩ B).card + 1))
      (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [show ((A ∩ B).powerset.filter (fun S => S.card = k)) = (A ∩ B).powersetCard k by
      ext S; simp [Finset.mem_powersetCard]]
    rw [Finset.card_powersetCard]
  let g : Finset (Fin r) → ZMod p := fun S =>
    mobiusCoeff p C S.card * ∑ B ∈ Finset.univ.filter (fun B => S ⊆ B), f' B
  have hsum_g : ∀ A : Finset (Fin r), ∑ S ∈ A.powerset, g S = 0 := by
    intro A
    have hA := hzero' A
    simp_rw [hexpand] at hA
    calc ∑ S ∈ A.powerset, g S
        = ∑ S ∈ A.powerset, ∑ B ∈ Finset.univ.filter (fun B => S ⊆ B), mobiusCoeff p C S.card * f' B := by
            refine Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
      _ = ∑ S ∈ A.powerset, ∑ B : Finset (Fin r), if S ⊆ B then mobiusCoeff p C S.card * f' B else 0 := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_filter _ _
      _ = ∑ B : Finset (Fin r), ∑ S ∈ A.powerset, if S ⊆ B then mobiusCoeff p C S.card * f' B else 0 :=
            Finset.sum_comm
      _ = ∑ B : Finset (Fin r), (∑ S ∈ (A ∩ B).powerset, mobiusCoeff p C S.card) * f' B := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext S; simp
      _ = 0 := hA
  have hg_zero : ∀ A : Finset (Fin r), g A = 0 := by
    intro A
    induction hcard : A.card using Nat.strong_induction_on generalizing A with
    | ind n ih =>
      have hA := hsum_g A
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self A)] at hA
      have hrest : ∑ S ∈ A.powerset.erase A, g S = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        rw [Finset.mem_erase, Finset.mem_powerset] at hS
        have hlt : S.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS.2, hS.1⟩)
        exact ih S.card hlt S rfl
      rw [hrest, add_zero] at hA
      exact hA
  have hsum_f' : ∀ S : Finset (Fin r), ∑ B ∈ Finset.univ.filter (fun B => S ⊆ B), f' B = 0 := by
    intro S
    have hS := hg_zero S
    have hne : mobiusCoeff p C S.card ≠ 0 :=
      mobiusCoeff_ne_zero (by have := Finset.card_le_univ S; simp at this; omega) hCp
    exact (mul_eq_zero.mp hS).resolve_left hne
  have hf'_zero : ∀ S : Finset (Fin r), f' S = 0 := by
    intro S
    induction hrem : r - S.card using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      have hS := hsum_f' S
      have hmemS : S ∈ Finset.univ.filter (fun B => S ⊆ B) := by simp
      rw [← Finset.add_sum_erase _ _ hmemS] at hS
      have hrest : ∑ B ∈ (Finset.univ.filter (fun B => S ⊆ B)).erase S, f' B = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        rw [Finset.mem_erase, Finset.mem_filter] at hB
        have hlt : S.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB.2.2, hB.1.symm⟩)
        have hBle : B.card ≤ r := (Finset.card_le_univ B).trans (by simp)
        exact ih (r - B.card) (by omega) B rfl
      rw [hrest, add_zero] at hS
      exact hS
  funext A
  have := hf'_zero (toSet A)
  simpa [f'] using this

end RankAndMobius

theorem main_bound :
    ∀ (p t s W : Nat),
      let d := t + 2
      let r := 2 ^ (t + 1) / (2 * d * d + 2 * d) + 1
      Nat.Prime p →
      Nat.lt (d * 2 ^ (t + 1) + 1) p →
      1 ≤ s →
      ∀ (fwd : (Bool × (Fin (t + 1) → Bool)) → Fin (2 ^ (t + 1)) ⊕ Fin (2 ^ (t + 1)))
        (bwd : Fin (2 ^ (t + 1)) ⊕ Fin (2 ^ (t + 1)) → (Bool × (Fin (t + 1) → Bool))),
        (∀ v, bwd (fwd v) = v) →
        (∀ y, fwd (bwd y) = y) →
        ∀ (P : Fin s → ((Bool × (Fin (t + 1) → Bool)) → Bool) → ZMod p)
          (M : (Fin (t + 1) → Bool) → ((Bool × (Fin (t + 1) → Bool)) → Bool) → ZMod p),
          (∀ j : Fin s, ∃ a b : Fin W → (Fin (2 ^ (t + 1)) → Bool) → ZMod p,
            ∀ xL xR : Fin (2 ^ (t + 1)) → Bool,
              P j (fun v => Sum.elim xL xR (fwd v)) =
                Finset.sum (Finset.univ : Finset (Fin W)) (fun w => a w xL * b w xR)) →
          (∀ z : (Bool × (Fin (t + 1) → Bool)) → Bool,
            let Q : ZMod p :=
              ((d * 2 ^ (t + 1) + 1 : Nat) : ZMod p) -
                (Finset.sum (Finset.univ : Finset Bool) (fun c =>
                  Finset.sum (Finset.univ : Finset (Fin (t + 1))) (fun b =>
                    Finset.sum (Finset.filter (fun w : Fin (t + 1) → Bool => w b = false) (Finset.univ : Finset (Fin (t + 1) → Bool))) (fun w =>
                      (if z (c, w) then (1 : ZMod p) else 0) *
                      (if z (c, fun i => if i = b then true else w i) then (1 : ZMod p) else 0))))) -
                (Finset.sum (Finset.univ : Finset (Fin (t + 1) → Bool)) (fun w =>
                  (if z (false, w) then (1 : ZMod p) else 0) *
                  (if z (true, fun i => if i = ⟨0, Nat.succ_pos t⟩ then Bool.not (w i) else w i) then (1 : ZMod p) else 0)))
            (Finset.sum (Finset.univ : Finset (Fin s)) (fun j => P j z * Q ^ (j.val + 1))) +
              (Finset.sum (Finset.univ : Finset (Fin (t + 1) → Bool)) (fun w =>
                M w z * (if z (false, w) then (1 : ZMod p) else 0) * (if z (true, w) then (1 : ZMod p) else 0))) = 1) →
          2 ^ r ≤ W * Finset.sum (Finset.univ : Finset (Fin s)) (fun j => (r + 1) ^ j.val) := by
  intro p t s W d r hp hCp _hs fwd bwd hbf hfb P M hP hIPS
  have : Fact p.Prime := ⟨hp⟩
  set C : ℕ := d * 2 ^ (t + 1) + 1
  have hrC : r < C := by
    have hK : 2 ≤ 2 * d * d + 2 * d := by dsimp [d]; nlinarith
    have hdiv : 2 ^ (t + 1) / (2 * d * d + 2 * d) ≤ 2 ^ (t + 1) / 2 := Nat.div_le_div_left hK (by norm_num)
    have hpow : 0 < 2 ^ (t + 1) := by positivity
    have hd2 : 2 ≤ d := by dsimp [d]; omega
    have : r ≤ 2 ^ (t + 1) := by dsimp [r]; omega
    have : 2 * 2 ^ (t + 1) ≤ d * 2 ^ (t + 1) := Nat.mul_le_mul_right _ hd2
    dsimp [C]; omega
  obtain ⟨edges, hedges, hnc⟩ := exists_induced_matching fwd bwd hbf hfb
  let xL : (Fin r → Bool) → (Fin (2 ^ (t + 1)) → Bool) := fun A l =>
    decide (∃ i : Fin r, A i = true ∧ fwd (edges i).1 = Sum.inl l)
  let xR : (Fin r → Bool) → (Fin (2 ^ (t + 1)) → Bool) := fun B r_idx =>
    decide (∃ i : Fin r, B i = true ∧ fwd (edges i).2 = Sum.inr r_idx)
  let zAB : (Fin r → Bool) → (Fin r → Bool) → V t → Bool := fun A B v =>
    Sum.elim (xL A) (xR B) (fwd v)
  have hzAB_eq : ∀ A B v, zAB A B v =
      decide (∃ i : Fin r, (A i = true ∧ v = (edges i).1) ∨ (B i = true ∧ v = (edges i).2)) := by
    intro A B v
    simp only [zAB]
    cases hfv : fwd v with
    | inl l =>
      simp only [Sum.elim_inl, xL]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨i, hAi, hfwd⟩
        have hv : v = (edges i).1 := by simpa [hbf] using congrArg bwd (hfv.trans hfwd.symm)
        exact ⟨i, Or.inl ⟨hAi, hv⟩⟩
      · rintro ⟨i, ⟨hAi, rfl⟩ | ⟨_, rfl⟩⟩
        · exact ⟨i, hAi, hfv⟩
        · have hR := (hedges i).2.1
          simp [hfv] at hR
    | inr r_idx =>
      simp only [Sum.elim_inr, xR]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨i, hBi, hfwd⟩
        have hv : v = (edges i).2 := by simpa [hbf] using congrArg bwd (hfv.trans hfwd.symm)
        exact ⟨i, Or.inr ⟨hBi, hv⟩⟩
      · rintro ⟨i, ⟨_, rfl⟩ | ⟨hBi, rfl⟩⟩
        · have hL := (hedges i).1
          simp [hfv] at hL
        · exact ⟨i, hBi, hfv⟩
  have hM_zero : ∀ A B (w : Fin (t + 1) → Bool),
      ¬ (zAB A B (false, w) = true ∧ zAB A B (true, w) = true) := by
    intro A B w ⟨h1, h2⟩
    rw [hzAB_eq, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨i, ⟨_, hi1⟩ | ⟨_, hi2⟩⟩ <;> rcases h2 with ⟨j, ⟨_, hj1⟩ | ⟨_, hj2⟩⟩
    · by_cases hij : i = j
      · subst hij; exact absurd (congrArg Prod.fst (hi1.trans hj1.symm)) (by simp)
      · exact (hnc i j hij).2.2.2.2.2.2.2.2.1 (by rw [← hj1, ← hi1]; rfl)
    · by_cases hij : i = j
      · subst hij
        have hM0 : (edges i).2 = M0 (edges i).1 := by rw [← hj2, ← hi1]; rfl
        exact not_GAdj_M0 (edges i).1 (hM0 ▸ (hedges i).2.2)
      · exact (hnc i j hij).2.2.2.2.2.2.2.2.2.2.1 (by rw [← hj2, ← hi1]; rfl)
    · by_cases hij : i = j
      · subst hij
        have hM0 : (edges i).1 = M0 (edges i).2 := by rw [← hj1, ← hi2]; rfl
        exact not_GAdj_M0 (edges i).2 (hM0 ▸ GAdj_symm (hedges i).2.2)
      · exact (hnc i j hij).2.2.2.2.2.2.2.2.2.1 (by rw [← hj1, ← hi2]; rfl)
    · by_cases hij : i = j
      · subst hij; exact absurd (congrArg Prod.fst (hi2.trans hj2.symm)) (by simp)
      · exact (hnc i j hij).2.2.2.2.2.2.2.2.2.2.2 (by rw [← hj2, ← hi2]; rfl)
  let Qmat : (Fin r → Bool) → (Fin r → Bool) → ZMod p := fun A B =>
    ((C - (Finset.univ.filter (fun i : Fin r => A i = true ∧ B i = true)).card : ℕ) : ZMod p)
  have hIPS_AB : ∀ A B, (∑ j : Fin s, P j (zAB A B) * (Qmat A B) ^ j.val) = (Qmat A B)⁻¹ := by
    intro A B
    have h1 := hIPS (zAB A B)
    have hMsum : Finset.sum (Finset.univ : Finset (Fin (t + 1) → Bool)) (fun w =>
        M w (zAB A B) * (if zAB A B (false, w) then (1 : ZMod p) else 0) *
        (if zAB A B (true, w) then (1 : ZMod p) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases h1' : zAB A B (false, w) = true
      · by_cases h2' : zAB A B (true, w) = true
        · exact absurd ⟨h1', h2'⟩ (hM_zero A B w)
        · simp [h2']
      · simp [h1']
    have hQval :
        ((C : ZMod p) -
          (Finset.sum (Finset.univ : Finset Bool) (fun c =>
            Finset.sum (Finset.univ : Finset (Fin (t + 1))) (fun b =>
              Finset.sum (Finset.filter (fun w : Fin (t + 1) → Bool => w b = false) (Finset.univ : Finset (Fin (t + 1) → Bool))) (fun w =>
                (if zAB A B (c, w) then (1 : ZMod p) else 0) *
                (if zAB A B (c, fun i => if i = b then true else w i) then (1 : ZMod p) else 0))))) -
          (Finset.sum (Finset.univ : Finset (Fin (t + 1) → Bool)) (fun w =>
            (if zAB A B (false, w) then (1 : ZMod p) else 0) *
            (if zAB A B (true, fun i => if i = ⟨0, Nat.succ_pos t⟩ then Bool.not (w i) else w i) then (1 : ZMod p) else 0))))
        = Qmat A B := by
      have hedge := edge_sum_eq_interCard (p := p) edges (fun i => (hedges i).2.2) hnc A B
      have hzeq : zAB A B = fun v => decide (∃ i : Fin r, (A i = true ∧ v = (edges i).1) ∨ (B i = true ∧ v = (edges i).2)) := by
        funext v; exact hzAB_eq A B v
      rw [sub_sub]
      have hsum_eq : (Finset.sum (Finset.univ : Finset Bool) (fun c =>
            Finset.sum (Finset.univ : Finset (Fin (t + 1))) (fun b =>
              Finset.sum (Finset.filter (fun w : Fin (t + 1) → Bool => w b = false) (Finset.univ : Finset (Fin (t + 1) → Bool))) (fun w =>
                (if zAB A B (c, w) then (1 : ZMod p) else 0) *
                (if zAB A B (c, fun i => if i = b then true else w i) then (1 : ZMod p) else 0))))) +
          (Finset.sum (Finset.univ : Finset (Fin (t + 1) → Bool)) (fun w =>
            (if zAB A B (false, w) then (1 : ZMod p) else 0) *
            (if zAB A B (true, fun i => if i = ⟨0, Nat.succ_pos t⟩ then Bool.not (w i) else w i) then (1 : ZMod p) else 0))) =
          (((Finset.univ.filter (fun i : Fin r => A i = true ∧ B i = true)).card : ℕ) : ZMod p) := by
        rw [hzeq]; exact hedge
      rw [hsum_eq]
      have hle : (Finset.univ.filter (fun i : Fin r => A i = true ∧ B i = true)).card ≤ C := by
        have := (Finset.card_le_univ (Finset.univ.filter (fun i : Fin r => A i = true ∧ B i = true)))
        simp at this; omega
      dsimp only [Qmat]
      rw [Nat.cast_sub hle]
    dsimp only at h1
    rw [hMsum, add_zero, hQval] at h1
    have hmul : (∑ j : Fin s, P j (zAB A B) * (Qmat A B) ^ j.val) * Qmat A B = 1 := by
      rw [Finset.sum_mul]
      simpa [pow_succ, mul_assoc] using h1
    exact eq_inv_of_mul_eq_one_left hmul
  have hQ_rank : HasRankLE Qmat (r + 1) := by
    have hQ_eq : ∀ A B, Qmat A B = (C : ZMod p) + ∑ i : Fin r, (if A i then (-1 : ZMod p) else 0) * (if B i then 1 else 0) := by
      intro A B
      have hle : (Finset.univ.filter (fun i : Fin r => A i = true ∧ B i = true)).card ≤ C := by
        have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin r => A i = true ∧ B i = true))
        simp at this; omega
      simp only [Qmat, Nat.cast_sub hle, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_boole, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases A i <;> cases B i <;> simp
    have h1 : HasRankLE (fun (_ : Fin r → Bool) (_ : Fin r → Bool) => (C : ZMod p)) 1 := HasRankLE.const _
    have h2 : HasRankLE (fun (A B : Fin r → Bool) => ∑ i : Fin r, (if A i then (-1 : ZMod p) else 0) * (if B i then (1 : ZMod p) else 0)) r := by
      have := HasRankLE.sum (n := r)
        (fun i (A B : Fin r → Bool) => (if A i then (-1 : ZMod p) else 0) * (if B i then (1 : ZMod p) else 0))
        (fun _ => 1)
        (fun i => ⟨fun _ A => if A i then (-1 : ZMod p) else 0, fun _ B => if B i then 1 else 0, fun _ _ => by simp⟩)
      simpa using this
    have hadd := h2.add h1
    rcases hadd with ⟨a, b, hab⟩
    refine ⟨a, b, fun A B => ?_⟩
    rw [hQ_eq, add_comm]; exact hab A B
  have hterm_rank : ∀ j : Fin s, HasRankLE (fun A B => P j (zAB A B) * (Qmat A B) ^ j.val) (W * (r + 1) ^ j.val) := by
    intro j
    rcases hP j with ⟨a, b, hab⟩
    have hPj : HasRankLE (fun A B => P j (zAB A B)) W :=
      ⟨fun w A => a w (xL A), fun w B => b w (xR B), fun A B => hab (xL A) (xR B)⟩
    exact hPj.mul (hQ_rank.pow j.val)
  have hsum_rank : HasRankLE (fun A B => (Qmat A B)⁻¹) (W * ∑ j : Fin s, (r + 1) ^ j.val) := by
    have hs := HasRankLE.sum (fun j A B => P j (zAB A B) * (Qmat A B) ^ j.val)
      (fun j => W * (r + 1) ^ j.val) hterm_rank
    rw [← Finset.mul_sum] at hs
    rcases hs with ⟨a, b, hab⟩
    exact ⟨a, b, fun A B => by dsimp only; rw [← hIPS_AB A B]; exact hab A B⟩
  have hcard := card_le_of_HasRankLE_of_inj hsum_rank (inv_interCard_inj hrC hCp)
  simpa using hcard

end HypercubeRoabpZMod

#print axioms HypercubeRoabpZMod.main_bound

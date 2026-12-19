import Mathlib
/-!
# (P_8, C_5)-Free Graph with Induced C_7: Zero Diff-Color E-Overlap & Bridging E-Edge Laws

Proves the exact statement of OpenGoat pnp row f26c1debefcd (Wave 92, 60p):
in any (P_8, C_5)-free graph with induced C_7 and non-adjacent non-universal C_7-neighbors
x1, x2 with private W-neighbors w1, w2:
(A) if a C_7 3-coloring forces distinct colors on x1, x2 then no common E-vertex or
    bridging E-edge hits w1, w2;
(B) any bridging E-edge forces w1 !~ w2, nested C_7-masks, and no 3-consecutive-missing on C_7.

## DMP / PDL IM frame
- COUNT: induced C_7 (7 vertices c 0..c 6), two non-adjacent non-universal C_7-neighbors x1, x2,
  private W-neighbors w1, w2, and either one E-vertex e (12 vertices) or a bridging E-edge e1 ~ e2
  (13 vertices). Boolean C_7-neighborhood masks m1, m2 : Fin 7 -> Bool (2^7 = 128 states).
- WHY-LINKS:
  1. C_5-freeness forbids any gap-2 chord on C_7: x ~ c(a), x ~ c(a+3), x !~ c(a+1), c(a+2).
  2. Any 3-step E-tail (x, w, u, v) with w !~ v forbids 3-consecutive-missing on C_7 via the
     induced P_8 [c(i+3), c(i+2), c(i+1), c(i), x, w, u, v]. This applies to (x1,w1,e1,e2),
     (x2,w2,e2,e1), and (when w1 !~ w2) to (x1,w1,e,w2) and (x2,w2,e,w1).
  3. No gap-2 and no 3-consecutive-missing on C_7 implies no 2-consecutive-missing (|M| >= 4),
     so M1 cap M2 != empty and neither M1 nor M2 is an independent set on C_7.
  4. Common neighbor c(k) in M1 cap M2 forces w1 !~ w2 via induced C_5 [x1, c(k), x2, w2, w1].
  5. Under a bridging E-edge e1 ~ e2, non-nested masks give either non-adjacent private neighbors
     i in M1\M2, j in M2\M1 (induced P_8 [c(i), x1, w1, e1, e2, w2, x2, c(j)]) or adjacent
     private neighbors i, i+-1 with a common neighbor k in {i+3, i+4} (induced C_5
     [c(i), c(j), x2, c(k), x1]). Thus M1, M2 are nested (Part B), which forces M1 cap M2 =
     min(M1, M2) to be non-independent, contradicting any 3-coloring with c1 != c2 (Part A2).
  6. For a common E-vertex e (Part A1): if w1 !~ w2, both masks have no 2-consecutive-missing
     while M1 cap M2 is independent (forced by c1 != c2), which combinatorially forces an
     adjacent private-neighbor C_5 [c(i), c(j), x2, c(k), x1]; if w1 ~ w2, M1 cap M2 = empty
     and the 2-step tail (x, w, e) forbids 4-consecutive-missing via P_8, leaving only the
     14 dihedral copies of ({0,1,3}, {2,4,5}), killed by induced P_8
     [c(a+2d), x2, c(a+5d), c(a+6d), c(a), x1, w1, e].
- TICKS: pure structural C_5 / P_8 witnesses plus finite filtered bitmask lemmas (28 and 49 masks).
- BREAK: all 12/13 vertices are proved pairwise distinct from the adjacency/non-adjacency axioms
  alone (no extra distinctness hypotheses assumed).

Created with AI assistance.
-/

namespace P8C5FreeC7

abbrev AdjCycle (n : Nat) (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)

abbrev shift7 (i : Fin 7) (k : Nat) : Fin 7 :=
  ⟨(i.val + k) % 7, Nat.mod_lt _ (Nat.zero_lt_succ 6)⟩

def isAdj7 (i j : Fin 7) : Bool :=
  (i.val + 1) % 7 == j.val || (j.val + 1) % 7 == i.val

lemma adjCycle7_iff_bool (i j : Fin 7) :
    AdjCycle 7 i j ↔ isAdj7 i j = true := by
  fin_cases i <;> fin_cases j <;> decide

def p8fn {V : Type} (v0 v1 v2 v3 v4 v5 v6 v7 : V) : Fin 8 → V
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6
  | ⟨7, _⟩ => v7

lemma mkC5 {V : Type} (G : SimpleGraph V) (v0 v1 v2 v3 v4 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4) (n24 : ¬ G.Adj v2 v4)
    (d02 : v0 ≠ v2) (d03 : v0 ≠ v3) (d13 : v1 ≠ v3) (d14 : v1 ≠ v4) (d24 : v2 ≠ v4) :
    ∃ q : Fin 5 → V, Function.Injective q ∧ ∀ i j : Fin 5, (G.Adj (q i) (q j) ↔ AdjCycle 5 i j) := by
  refine ⟨![v0, v1, v2, v3, v4], ?_, ?_⟩
  · intro i j hij
    have d01 : v0 ≠ v1 := G.ne_of_adj e01
    have d12 : v1 ≠ v2 := G.ne_of_adj e12
    have d23 : v2 ≠ v3 := G.ne_of_adj e23
    have d34 : v3 ≠ v4 := G.ne_of_adj e34
    have d40 : v4 ≠ v0 := G.ne_of_adj e40
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    have n20 : ¬ G.Adj v2 v0 := fun h => n02 h.symm
    have n30 : ¬ G.Adj v3 v0 := fun h => n03 h.symm
    have n31 : ¬ G.Adj v3 v1 := fun h => n13 h.symm
    have n41 : ¬ G.Adj v4 v1 := fun h => n14 h.symm
    have n42 : ¬ G.Adj v4 v2 := fun h => n24 h.symm
    fin_cases i <;> fin_cases j <;>
      simp [AdjCycle, e01, e01.symm, e12, e12.symm, e23, e23.symm,
        e34, e34.symm, e40, e40.symm, n02, n20, n03, n30, n13, n31, n14, n41, n24, n42]

lemma mkP8 {V : Type} (G : SimpleGraph V) (p : Fin 8 → V)
    (hne : ∀ i j : Fin 8, i.val < j.val → p i ≠ p j)
    (hadj : ∀ i j : Fin 8, i.val < j.val → (G.Adj (p i) (p j) ↔ i.val + 1 = j.val)) :
    ∃ q : Fin 8 → V, Function.Injective q ∧
      ∀ i j : Fin 8, (G.Adj (q i) (q j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
  refine ⟨p, ?_, ?_⟩
  · intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim (hne i j h hij)
    · exact Fin.ext h
    · exact False.elim (hne j i h hij.symm)
  · intro i j
    rcases lt_trichotomy i.val j.val with h | h | h
    · rw [hadj i j h]
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | h1); exact h1; omega
    · have hij : i = j := Fin.ext h
      subst hij
      simp
    · rw [G.adj_comm, hadj j i h]
      constructor
      · intro h1; exact Or.inr h1
      · rintro (h1 | h1); omega; exact h1

lemma no_c5_gap2 {V : Type} (G : SimpleGraph V)
    (hC5 : ¬ ∃ q : Fin 5 → V, Function.Injective q ∧ ∀ i j : Fin 5, (G.Adj (q i) (q j) ↔ AdjCycle 5 i j))
    (c : Fin 7 → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 7, G.Adj (c i) (c j) ↔ AdjCycle 7 i j)
    (x : V) (hx_c : ∀ k : Fin 7, x ≠ c k) (a : Fin 7)
    (h0 : G.Adj x (c a)) (h1 : ¬ G.Adj x (c (shift7 a 1)))
    (h2 : ¬ G.Adj x (c (shift7 a 2))) (h3 : G.Adj x (c (shift7 a 3))) : False := by
  apply hC5
  refine mkC5 G x (c a) (c (shift7 a 1)) (c (shift7 a 2)) (c (shift7 a 3))
    h0 ?_ ?_ ?_ h3.symm h1 h2 ?_ ?_ ?_
    (hx_c _) (hx_c _) ?_ ?_ ?_
  · rw [hc_adj]; fin_cases a <;> decide
  · rw [hc_adj]; fin_cases a <;> decide
  · rw [hc_adj]; fin_cases a <;> decide
  · rw [hc_adj]; fin_cases a <;> decide
  · rw [hc_adj]; fin_cases a <;> decide
  · rw [hc_adj]; fin_cases a <;> decide
  · intro h; have := hc_inj h; fin_cases a <;> contradiction
  · intro h; have := hc_inj h; fin_cases a <;> contradiction
  · intro h; have := hc_inj h; fin_cases a <;> contradiction

lemma no_c5_w1w2_common {V : Type} (G : SimpleGraph V)
    (hC5 : ¬ ∃ q : Fin 5 → V, Function.Injective q ∧ ∀ i j : Fin 5, (G.Adj (q i) (q j) ↔ AdjCycle 5 i j))
    (c : Fin 7 → V) (x1 x2 w1 w2 : V)
    (hx1x2_ne : x1 ≠ x2) (hx1x2 : ¬ G.Adj x1 x2)
    (hx1w1 : G.Adj x1 w1) (hx2w1 : ¬ G.Adj x2 w1) (hx2w2 : G.Adj x2 w2) (hx1w2 : ¬ G.Adj x1 w2)
    (hw1_c : ∀ k : Fin 7, w1 ≠ c k ∧ ¬ G.Adj w1 (c k))
    (hw2_c : ∀ k : Fin 7, w2 ≠ c k ∧ ¬ G.Adj w2 (c k))
    (hw1w2 : G.Adj w1 w2) (k : Fin 7) (hk1 : G.Adj x1 (c k)) (hk2 : G.Adj x2 (c k)) : False := by
  apply hC5
  refine mkC5 G x1 (c k) x2 w2 w1
    hk1 hk2.symm hx2w2 hw1w2.symm hx1w1.symm
    hx1x2 hx1w2 (fun h => (hw2_c k).2 h.symm) (fun h => (hw1_c k).2 h.symm) hx2w1
    hx1x2_ne (fun h => hx1x2 (h ▸ hx2w2.symm)) (hw2_c k).1.symm (hw1_c k).1.symm
    (fun h => hx1x2 (h ▸ hx1w1))

lemma no_c5_bridge {V : Type} (G : SimpleGraph V)
    (hC5 : ¬ ∃ q : Fin 5 → V, Function.Injective q ∧ ∀ i j : Fin 5, (G.Adj (q i) (q j) ↔ AdjCycle 5 i j))
    (c : Fin 7 → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 7, G.Adj (c i) (c j) ↔ AdjCycle 7 i j)
    (x1 x2 : V) (hx1_c : ∀ k : Fin 7, x1 ≠ c k) (hx2_c : ∀ k : Fin 7, x2 ≠ c k)
    (hx1x2_ne : x1 ≠ x2) (hx1x2 : ¬ G.Adj x1 x2)
    (i j k : Fin 7) (hij : isAdj7 i j = true)
    (hi1 : G.Adj x1 (c i)) (hi2 : ¬ G.Adj x2 (c i))
    (hj2 : G.Adj x2 (c j)) (hj1 : ¬ G.Adj x1 (c j))
    (hk1 : G.Adj x1 (c k)) (hk2 : G.Adj x2 (c k))
    (hki_ne : k ≠ i) (hkj_ne : k ≠ j) (hki : isAdj7 k i = false) (hkj : isAdj7 k j = false) : False := by
  apply hC5
  refine mkC5 G (c i) (c j) x2 (c k) x1
    ((hc_adj i j).mpr ((adjCycle7_iff_bool i j).mpr hij))
    hj2.symm hk2 hk1.symm hi1
    (fun h => hi2 h.symm)
    (fun h => by have := (adjCycle7_iff_bool k i).mp ((hc_adj k i).mp h.symm); rw [hki] at this; exact Bool.false_ne_true this)
    (fun h => by have := (adjCycle7_iff_bool k j).mp ((hc_adj k j).mp h.symm); rw [hkj] at this; exact Bool.false_ne_true this)
    (fun h => hj1 h.symm)
    (fun h => hx1x2 h.symm)
    (hx2_c i).symm (fun h => hki_ne (hc_inj h.symm)) (fun h => hkj_ne (hc_inj h.symm))
    (hx1_c j).symm hx1x2_ne.symm

lemma no_p8_3miss {V : Type} (G : SimpleGraph V)
    (hP8 : ¬ ∃ p : Fin 8 → V, Function.Injective p ∧
      ∀ i j : Fin 8, (G.Adj (p i) (p j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))
    (c : Fin 7 → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 7, G.Adj (c i) (c j) ↔ AdjCycle 7 i j)
    (x w u v : V)
    (hx_c : ∀ k : Fin 7, x ≠ c k)
    (hw_c : ∀ k : Fin 7, w ≠ c k ∧ ¬ G.Adj w (c k))
    (hu_c : ∀ k : Fin 7, u ≠ c k ∧ ¬ G.Adj u (c k))
    (hv_c : ∀ k : Fin 7, v ≠ c k ∧ ¬ G.Adj v (c k))
    (hxw : G.Adj x w) (hwu : G.Adj w u) (huv : G.Adj u v)
    (hxu : ¬ G.Adj x u) (hxv : ¬ G.Adj x v) (hwv : ¬ G.Adj w v)
    (hxu_ne : x ≠ u) (hxv_ne : x ≠ v) (hwv_ne : w ≠ v)
    (a : Fin 7)
    (h0 : G.Adj x (c a)) (h1 : ¬ G.Adj x (c (shift7 a 1)))
    (h2 : ¬ G.Adj x (c (shift7 a 2))) (h3 : ¬ G.Adj x (c (shift7 a 3))) : False := by
  apply hP8
  refine mkP8 G (p8fn (c (shift7 a 3)) (c (shift7 a 2)) (c (shift7 a 1)) (c a) x w u v) ?_ ?_
  · intro i j hij
    have hxw_ne : x ≠ w := G.ne_of_adj hxw
    have hwu_ne : w ≠ u := G.ne_of_adj hwu
    have huv_ne : u ≠ v := G.ne_of_adj huv
    fin_cases i <;> fin_cases j <;> dsimp [p8fn] at hij ⊢
    all_goals try omega
    all_goals try exact Ne.symm (hx_c _)
    all_goals try exact Ne.symm (hw_c _).1
    all_goals try exact Ne.symm (hu_c _).1
    all_goals first
      | exact Ne.symm (hv_c _).1
      | (intro h; have := hc_inj h; fin_cases a <;> contradiction)
  · intro i j hij
    have h0' : G.Adj (c a) x := h0.symm
    have h1' : ¬ G.Adj (c (shift7 a 1)) x := fun h => h1 h.symm
    have h2' : ¬ G.Adj (c (shift7 a 2)) x := fun h => h2 h.symm
    have h3' : ¬ G.Adj (c (shift7 a 3)) x := fun h => h3 h.symm
    have hw' : ∀ k, ¬ G.Adj (c k) w := fun k h => (hw_c k).2 h.symm
    have hu' : ∀ k, ¬ G.Adj (c k) u := fun k h => (hu_c k).2 h.symm
    have hv' : ∀ k, ¬ G.Adj (c k) v := fun k h => (hv_c k).2 h.symm
    fin_cases i <;> fin_cases j <;> dsimp [p8fn] at hij ⊢
    all_goals try omega
    all_goals try (rw [hc_adj]; fin_cases a <;> decide)
    all_goals simp [h0', h1', h2', h3', hw', hu', hv', hxw, hwu, huv, hxu, hxv, hwv]

lemma no_p8_4miss {V : Type} (G : SimpleGraph V)
    (hP8 : ¬ ∃ p : Fin 8 → V, Function.Injective p ∧
      ∀ i j : Fin 8, (G.Adj (p i) (p j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))
    (c : Fin 7 → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 7, G.Adj (c i) (c j) ↔ AdjCycle 7 i j)
    (x w e : V)
    (hx_c : ∀ k : Fin 7, x ≠ c k)
    (hw_c : ∀ k : Fin 7, w ≠ c k ∧ ¬ G.Adj w (c k))
    (he_c : ∀ k : Fin 7, e ≠ c k ∧ ¬ G.Adj e (c k))
    (hxw : G.Adj x w) (hwe : G.Adj w e) (hxe : ¬ G.Adj x e) (hxe_ne : x ≠ e)
    (a : Fin 7)
    (h0 : G.Adj x (c a)) (h1 : ¬ G.Adj x (c (shift7 a 1)))
    (h2 : ¬ G.Adj x (c (shift7 a 2))) (h3 : ¬ G.Adj x (c (shift7 a 3)))
    (h4 : ¬ G.Adj x (c (shift7 a 4))) : False := by
  apply hP8
  refine mkP8 G (p8fn (c (shift7 a 4)) (c (shift7 a 3)) (c (shift7 a 2)) (c (shift7 a 1)) (c a) x w e) ?_ ?_
  · intro i j hij
    have hxw_ne : x ≠ w := G.ne_of_adj hxw
    have hwe_ne : w ≠ e := G.ne_of_adj hwe
    fin_cases i <;> fin_cases j <;> dsimp [p8fn] at hij ⊢
    all_goals try omega
    all_goals try exact Ne.symm (hx_c _)
    all_goals try exact Ne.symm (hw_c _).1
    all_goals first
      | exact Ne.symm (he_c _).1
      | (intro h; have := hc_inj h; fin_cases a <;> contradiction)
  · intro i j hij
    have h0' : G.Adj (c a) x := h0.symm
    have h1' : ¬ G.Adj (c (shift7 a 1)) x := fun h => h1 h.symm
    have h2' : ¬ G.Adj (c (shift7 a 2)) x := fun h => h2 h.symm
    have h3' : ¬ G.Adj (c (shift7 a 3)) x := fun h => h3 h.symm
    have h4' : ¬ G.Adj (c (shift7 a 4)) x := fun h => h4 h.symm
    have hw' : ∀ k, ¬ G.Adj (c k) w := fun k h => (hw_c k).2 h.symm
    have he' : ∀ k, ¬ G.Adj (c k) e := fun k h => (he_c k).2 h.symm
    fin_cases i <;> fin_cases j <;> dsimp [p8fn] at hij ⊢
    all_goals try omega
    all_goals try (rw [hc_adj]; fin_cases a <;> decide)
    all_goals simp [h0', h1', h2', h3', h4', hw', he', hxw, hwe, hxe]

lemma no_p8_unaligned_e1e2 {V : Type} (G : SimpleGraph V)
    (hP8 : ¬ ∃ p : Fin 8 → V, Function.Injective p ∧
      ∀ i j : Fin 8, (G.Adj (p i) (p j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))
    (c : Fin 7 → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 7, G.Adj (c i) (c j) ↔ AdjCycle 7 i j)
    (x1 x2 w1 w2 e1 e2 : V)
    (hx1_c : ∀ k : Fin 7, x1 ≠ c k) (hx2_c : ∀ k : Fin 7, x2 ≠ c k)
    (hw1_c : ∀ k : Fin 7, w1 ≠ c k ∧ ¬ G.Adj w1 (c k))
    (hw2_c : ∀ k : Fin 7, w2 ≠ c k ∧ ¬ G.Adj w2 (c k))
    (he1_c : ∀ k : Fin 7, e1 ≠ c k ∧ ¬ G.Adj e1 (c k))
    (he2_c : ∀ k : Fin 7, e2 ≠ c k ∧ ¬ G.Adj e2 (c k))
    (hx1x2_ne : x1 ≠ x2) (hx1x2 : ¬ G.Adj x1 x2)
    (hx1w1 : G.Adj x1 w1) (hx2w1 : ¬ G.Adj x2 w1) (hx2w2 : G.Adj x2 w2) (hx1w2 : ¬ G.Adj x1 w2)
    (hw1w2 : ¬ G.Adj w1 w2)
    (hx1e1 : ¬ G.Adj x1 e1) (hx1e2 : ¬ G.Adj x1 e2) (hx2e1 : ¬ G.Adj x2 e1) (hx2e2 : ¬ G.Adj x2 e2)
    (he1e2 : G.Adj e1 e2) (hw1e1 : G.Adj w1 e1) (hw2e2 : G.Adj w2 e2)
    (hw1e2 : ¬ G.Adj w1 e2) (hw2e1 : ¬ G.Adj w2 e1)
    (i j : Fin 7) (hij_ne : i ≠ j) (hij : isAdj7 i j = false)
    (hi1 : G.Adj x1 (c i)) (hi2 : ¬ G.Adj x2 (c i))
    (hj2 : G.Adj x2 (c j)) (hj1 : ¬ G.Adj x1 (c j)) : False := by
  apply hP8
  have hx1w1_ne : x1 ≠ w1 := G.ne_of_adj hx1w1
  have hw1e1_ne : w1 ≠ e1 := G.ne_of_adj hw1e1
  have he1e2_ne : e1 ≠ e2 := G.ne_of_adj he1e2
  have he2w2_ne : e2 ≠ w2 := (G.ne_of_adj hw2e2).symm
  have hw2x2_ne : w2 ≠ x2 := (G.ne_of_adj hx2w2).symm
  have hx1e1_ne : x1 ≠ e1 := fun h => hx1e2 (h ▸ he1e2)
  have hx1e2_ne : x1 ≠ e2 := fun h => hx1w2 (h ▸ hw2e2.symm)
  have hx1w2_ne : x1 ≠ w2 := fun h => hx1x2 (h ▸ hx2w2.symm)
  have hw1e2_ne : w1 ≠ e2 := fun h => hx1e2 (h ▸ hx1w1)
  have hw1w2_ne : w1 ≠ w2 := fun h => hx1w2 (h ▸ hx1w1)
  have hw1x2_ne : w1 ≠ x2 := fun h => hx1x2 (h ▸ hx1w1)
  have he1w2_ne : e1 ≠ w2 := fun h => hx2e1 (h ▸ hx2w2)
  have he1x2_ne : e1 ≠ x2 := fun h => hx2w1 (h ▸ hw1e1.symm)
  have he2x2_ne : e2 ≠ x2 := fun h => hx2e1 (h ▸ he1e2.symm)
  have hcicj : ¬ G.Adj (c i) (c j) := fun h => by
    have := (adjCycle7_iff_bool i j).mp ((hc_adj i j).mp h)
    rw [hij] at this; exact Bool.false_ne_true this
  refine mkP8 G (p8fn (c i) x1 w1 e1 e2 w2 x2 (c j)) ?_ ?_
  · intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [p8fn] at hab ⊢
    all_goals try omega
    all_goals try exact Ne.symm (hx1_c _)
    all_goals try exact Ne.symm (hx2_c _)
    all_goals try exact Ne.symm (hw1_c _).1
    all_goals try exact Ne.symm (hw2_c _).1
    all_goals try exact Ne.symm (he1_c _).1
    all_goals try exact Ne.symm (he2_c _).1
    all_goals try exact hx1_c _
    all_goals try exact hx2_c _
    all_goals try exact (hw1_c _).1
    all_goals try exact (hw2_c _).1
    all_goals try exact (he1_c _).1
    all_goals try exact (he2_c _).1
    exact fun h => hij_ne (hc_inj h)
  · intro a b hab
    have h1 : G.Adj (c i) x1 := hi1.symm
    have h2 : ¬ G.Adj (c i) x2 := fun h => hi2 h.symm
    have h3 : ¬ G.Adj (c i) w1 := fun h => (hw1_c i).2 h.symm
    have h4 : ¬ G.Adj (c i) w2 := fun h => (hw2_c i).2 h.symm
    have h5 : ¬ G.Adj (c i) e1 := fun h => (he1_c i).2 h.symm
    have h6 : ¬ G.Adj (c i) e2 := fun h => (he2_c i).2 h.symm
    have h7 : ¬ G.Adj w1 x2 := fun h => hx2w1 h.symm
    have h8 : ¬ G.Adj e1 w2 := fun h => hw2e1 h.symm
    have h9 : ¬ G.Adj e1 x2 := fun h => hx2e1 h.symm
    have h10 : G.Adj e2 w2 := hw2e2.symm
    have h11 : ¬ G.Adj e2 x2 := fun h => hx2e2 h.symm
    have h12 : G.Adj w2 x2 := hx2w2.symm
    fin_cases a <;> fin_cases b <;> dsimp [p8fn] at hab ⊢
    all_goals try omega
    all_goals simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hcicj,
      hx1w1, hx1e1, hx1e2, hx1w2, hx1x2, hj1, hw1e1, hw1e2, hw1w2, (hw1_c j).2,
      he1e2, (he1_c j).2, (he2_c j).2, (hw2_c j).2, hj2]

lemma no_p8_disj_14 {V : Type} (G : SimpleGraph V)
    (hP8 : ¬ ∃ p : Fin 8 → V, Function.Injective p ∧
      ∀ i j : Fin 8, (G.Adj (p i) (p j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))
    (c : Fin 7 → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 7, G.Adj (c i) (c j) ↔ AdjCycle 7 i j)
    (x1 x2 w1 e : V)
    (hx1_c : ∀ k : Fin 7, x1 ≠ c k) (hx2_c : ∀ k : Fin 7, x2 ≠ c k)
    (hw1_c : ∀ k : Fin 7, w1 ≠ c k ∧ ¬ G.Adj w1 (c k))
    (he_c : ∀ k : Fin 7, e ≠ c k ∧ ¬ G.Adj e (c k))
    (hx1x2_ne : x1 ≠ x2) (hx1x2 : ¬ G.Adj x1 x2)
    (hx1w1 : G.Adj x1 w1) (hx2w1 : ¬ G.Adj x2 w1)
    (hx1e : ¬ G.Adj x1 e) (hx2e : ¬ G.Adj x2 e) (hw1e : G.Adj w1 e)
    (hx1e_ne : x1 ≠ e) (hx2e_ne : x2 ≠ e)
    (a d : Fin 7) (hd : d = 1 ∨ d = 6)
    (hm2_2 : G.Adj x2 (c (shift7 a (2 * d.val))))
    (hm2_5 : G.Adj x2 (c (shift7 a (5 * d.val))))
    (hm1_0 : G.Adj x1 (c a))
    (hm2_6 : ¬ G.Adj x2 (c (shift7 a (6 * d.val))))
    (hm2_0 : ¬ G.Adj x2 (c a))
    (hm1_2 : ¬ G.Adj x1 (c (shift7 a (2 * d.val))))
    (hm1_5 : ¬ G.Adj x1 (c (shift7 a (5 * d.val))))
    (hm1_6 : ¬ G.Adj x1 (c (shift7 a (6 * d.val)))) : False := by
  apply hP8
  have hx1w1_ne : x1 ≠ w1 := G.ne_of_adj hx1w1
  have hw1e_ne : w1 ≠ e := G.ne_of_adj hw1e
  have hx2w1_ne : x2 ≠ w1 := fun h => hx1x2 (h ▸ hx1w1)
  refine mkP8 G (p8fn (c (shift7 a (2 * d.val))) x2 (c (shift7 a (5 * d.val))) (c (shift7 a (6 * d.val))) (c a) x1 w1 e) ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [p8fn] at hij ⊢
    all_goals try omega
    all_goals try exact Ne.symm (hx1_c _)
    all_goals try exact Ne.symm (hx2_c _)
    all_goals try exact Ne.symm (hw1_c _).1
    all_goals try exact Ne.symm (he_c _).1
    all_goals first
      | exact hx2_c _ | exact hx1x2_ne.symm
      | (intro h; have := hc_inj h; rcases hd with rfl | rfl <;> fin_cases a <;> contradiction)
  · intro i j hij
    have hx2x1 : ¬ G.Adj x2 x1 := fun h => hx1x2 h.symm
    have hm2_2' : G.Adj (c (shift7 a (2 * d.val))) x2 := hm2_2.symm
    have hm1_0' : G.Adj (c a) x1 := hm1_0.symm
    have hm1_2' : ¬ G.Adj (c (shift7 a (2 * d.val))) x1 := fun h => hm1_2 h.symm
    have hm1_5' : ¬ G.Adj (c (shift7 a (5 * d.val))) x1 := fun h => hm1_5 h.symm
    have hm1_6' : ¬ G.Adj (c (shift7 a (6 * d.val))) x1 := fun h => hm1_6 h.symm
    have hw1' : ∀ k, ¬ G.Adj (c k) w1 := fun k h => (hw1_c k).2 h.symm
    have he' : ∀ k, ¬ G.Adj (c k) e := fun k h => (he_c k).2 h.symm
    fin_cases i <;> fin_cases j <;> dsimp [p8fn] at hij ⊢
    all_goals try omega
    all_goals try (rw [hc_adj]; rcases hd with rfl | rfl <;> fin_cases a <;> decide)
    all_goals simp [hm2_2', hm2_5, hm2_6, hm2_0, hm1_0', hm1_2', hm1_5', hm1_6',
      hw1', he', hx2x1, hx2w1, hx2e, hx1w1, hx1e, hw1e]

-- Bitmask encoding for Fin 7 -> Bool
def toMaskAux (b0 b1 b2 b3 b4 b5 b6 : Bool) : Fin 128 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
   (if b6 then 64 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide⟩

def toMask (m : Fin 7 → Bool) : Fin 128 :=
  toMaskAux (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6)

lemma testBit_toMaskAux (b0 b1 b2 b3 b4 b5 b6 : Bool) (i : Fin 7) :
    (toMaskAux b0 b1 b2 b3 b4 b5 b6).val.testBit i.val =
      match i with
      | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
      | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 := by
  revert b0 b1 b2 b3 b4 b5 b6 i; decide

lemma testBit_toMask (m : Fin 7 → Bool) (i : Fin 7) :
    (toMask m).val.testBit i.val = m i := by
  rw [toMask, testBit_toMaskAux]
  fin_cases i <;> rfl

def bit (m : Fin 128) (i : Fin 7) : Bool := m.val.testBit i.val

def okNoC5 (m : Fin 128) : Bool :=
  (List.finRange 7).all fun a =>
    !(bit m a && bit m (shift7 a 3) && !bit m (shift7 a 1) && !bit m (shift7 a 2))

def okNo3Miss (m : Fin 128) : Bool :=
  (List.finRange 7).all fun a =>
    !(bit m a && !bit m (shift7 a 1) && !bit m (shift7 a 2) && !bit m (shift7 a 3))

def okNo4Miss (m : Fin 128) : Bool :=
  (List.finRange 7).all fun a =>
    !(bit m a && !bit m (shift7 a 1) && !bit m (shift7 a 2) && !bit m (shift7 a 3) && !bit m (shift7 a 4))

def okNo2Miss (m : Fin 128) : Bool :=
  (List.finRange 7).all fun a => bit m a || bit m (shift7 a 1)

lemma mask_no2miss (m : Fin 128) :
    m.val ≠ 0 → okNoC5 m = true → okNo3Miss m = true → okNo2Miss m = true := by
  revert m; decide

lemma mask_not_indep_of_no2miss (m : Fin 128) :
    okNo2Miss m = true → ∃ i : Fin 7, bit m i = true ∧ bit m (shift7 i 1) = true := by
  revert m; decide

def no2Masks : List (Fin 128) := (List.finRange 128).filter okNo2Miss
def no4Masks : List (Fin 128) := (List.finRange 128).filter fun m => decide (m.val ≠ 0) && okNoC5 m && okNo4Miss m

lemma mem_no2Masks {m : Fin 128} (h : okNo2Miss m = true) : m ∈ no2Masks := by
  simp [no2Masks, h]

lemma mem_no4Masks {m : Fin 128} (h0 : m.val ≠ 0) (hc : okNoC5 m = true) (h4 : okNo4Miss m = true) :
    m ∈ no4Masks := by
  rw [no4Masks, List.mem_filter]
  exact ⟨List.mem_finRange m, by simp [h0, hc, h4]⟩

def hasCommon (m1 m2 : Fin 128) : Bool :=
  (List.finRange 7).any fun k => bit m1 k && bit m2 k

lemma all_no2_common : no2Masks.all (fun m1 => no2Masks.all (fun m2 => hasCommon m1 m2)) = true := by
  decide

lemma mask_common_of_no2miss (m1 m2 : Fin 128)
    (h1 : okNo2Miss m1 = true) (h2 : okNo2Miss m2 = true) :
    ∃ k : Fin 7, bit m1 k = true ∧ bit m2 k = true := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp all_no2_common m1 (mem_no2Masks h1)) m2 (mem_no2Masks h2)
  rw [hasCommon, List.any_eq_true] at hc
  rcases hc with ⟨k, _, hk⟩
  simp only [Bool.and_eq_true] at hk
  exact ⟨k, hk⟩

def hasBridge (m1 m2 : Fin 128) : Bool :=
  (List.finRange 7).any fun i =>
    (List.finRange 7).any fun j =>
      isAdj7 i j && bit m1 i && !bit m2 i && bit m2 j && !bit m1 j &&
      (List.finRange 7).any fun k =>
        bit m1 k && bit m2 k && decide (k ≠ i) && decide (k ≠ j) && !isAdj7 k i && !isAdj7 k j

def interIndep (m1 m2 : Fin 128) : Bool :=
  (List.finRange 7).all fun i => !(bit m1 i && bit m2 i && bit m1 (shift7 i 1) && bit m2 (shift7 i 1))

lemma all_no2_bridge :
    no2Masks.all (fun m1 => no2Masks.all (fun m2 => !interIndep m1 m2 || hasBridge m1 m2)) = true := by
  decide

lemma mask_bridge_of_no2miss_indep (m1 m2 : Fin 128)
    (h1 : okNo2Miss m1 = true) (h2 : okNo2Miss m2 = true)
    (hind : ∀ i : Fin 7, ¬ (bit m1 i = true ∧ bit m2 i = true ∧ bit m1 (shift7 i 1) = true ∧ bit m2 (shift7 i 1) = true)) :
    ∃ i j k : Fin 7,
      isAdj7 i j = true ∧
      bit m1 i = true ∧ bit m2 i = false ∧
      bit m2 j = true ∧ bit m1 j = false ∧
      bit m1 k = true ∧ bit m2 k = true ∧
      k ≠ i ∧ k ≠ j ∧ isAdj7 k i = false ∧ isAdj7 k j = false := by
  have hi : interIndep m1 m2 = true := by
    rw [interIndep, List.all_eq_true]
    intro i _
    cases ha : bit m1 i <;> cases hb : bit m2 i <;> cases hc : bit m1 (shift7 i 1) <;> cases hd : bit m2 (shift7 i 1) <;> simp
    exact hind i ⟨ha, hb, hc, hd⟩
  have hb := List.all_eq_true.mp (List.all_eq_true.mp all_no2_bridge m1 (mem_no2Masks h1)) m2 (mem_no2Masks h2)
  rw [hi] at hb
  simp only [Bool.not_true, Bool.false_or, hasBridge, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hb
  rcases hb with ⟨i, _, j, _, ⟨⟨⟨⟨hij, hi1⟩, hi2⟩, hj2⟩, hj1⟩, k, _, ⟨⟨⟨⟨⟨hk1, hk2⟩, hki_ne⟩, hkj_ne⟩, hki⟩, hkj⟩⟩
  exact ⟨i, j, k, hij, hi1, hi2, hj2, hj1, hk1, hk2, hki_ne, hkj_ne, hki, hkj⟩

def isDisj (m1 m2 : Fin 128) : Bool :=
  (List.finRange 7).all fun i => !(bit m1 i && bit m2 i)

def hasDisjPat (m1 m2 : Fin 128) : Bool :=
  (List.finRange 7).any fun a =>
    ([1, 6] : List (Fin 7)).any fun d =>
      bit m2 (shift7 a (2 * d.val)) && bit m2 (shift7 a (5 * d.val)) && bit m1 a &&
      !bit m2 (shift7 a (6 * d.val)) && !bit m2 a &&
      !bit m1 (shift7 a (2 * d.val)) && !bit m1 (shift7 a (5 * d.val)) && !bit m1 (shift7 a (6 * d.val))

lemma all_no4_disj :
    no4Masks.all (fun m1 => no4Masks.all (fun m2 => !isDisj m1 m2 || hasDisjPat m1 m2)) = true := by
  decide

lemma mask_disj_pattern (m1 m2 : Fin 128)
    (h1z : m1.val ≠ 0) (h2z : m2.val ≠ 0)
    (h1c : okNoC5 m1 = true) (h2c : okNoC5 m2 = true)
    (h14 : okNo4Miss m1 = true) (h24 : okNo4Miss m2 = true)
    (hdisj : ∀ i : Fin 7, ¬ (bit m1 i = true ∧ bit m2 i = true)) :
    ∃ a : Fin 7, ∃ d : Fin 7, (d = 1 ∨ d = 6) ∧
      bit m2 (shift7 a (2 * d.val)) = true ∧
      bit m2 (shift7 a (5 * d.val)) = true ∧
      bit m1 a = true ∧
      bit m2 (shift7 a (6 * d.val)) = false ∧
      bit m2 a = false ∧
      bit m1 (shift7 a (2 * d.val)) = false ∧
      bit m1 (shift7 a (5 * d.val)) = false ∧
      bit m1 (shift7 a (6 * d.val)) = false := by
  have hd : isDisj m1 m2 = true := by
    rw [isDisj, List.all_eq_true]
    intro i _
    cases ha : bit m1 i <;> cases hb : bit m2 i <;> simp
    exact hdisj i ⟨ha, hb⟩
  have hp := List.all_eq_true.mp (List.all_eq_true.mp all_no4_disj m1 (mem_no4Masks h1z h1c h14)) m2 (mem_no4Masks h2z h2c h24)
  rw [hd] at hp
  simp only [Bool.not_true, Bool.false_or, hasDisjPat, List.any_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with ⟨a, _, d, hd_mem, ⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩⟩
  exact ⟨a, d, hd_mem, p1, p2, p3, p4, p5, p6, p7, p8⟩

def subMask (m1 m2 : Fin 128) : Bool :=
  (List.finRange 7).all fun i => !bit m1 i || bit m2 i

def hasUnaligned (m1 m2 : Fin 128) : Bool :=
  (List.finRange 7).any fun i =>
    (List.finRange 7).any fun j =>
      bit m1 i && !bit m2 i && bit m2 j && !bit m1 j && decide (i ≠ j) && !isAdj7 i j

lemma all_no2_nested :
    no2Masks.all (fun m1 => no2Masks.all (fun m2 =>
      subMask m1 m2 || subMask m2 m1 || hasUnaligned m1 m2 || hasBridge m1 m2)) = true := by
  decide

lemma mask_nested_or_witness (m1 m2 : Fin 128)
    (h1 : okNo2Miss m1 = true) (h2 : okNo2Miss m2 = true) :
    (∀ i : Fin 7, bit m1 i = true → bit m2 i = true) ∨
    (∀ i : Fin 7, bit m2 i = true → bit m1 i = true) ∨
    (∃ i j : Fin 7, bit m1 i = true ∧ bit m2 i = false ∧ bit m2 j = true ∧ bit m1 j = false ∧
      i ≠ j ∧ isAdj7 i j = false) ∨
    (∃ i j k : Fin 7, isAdj7 i j = true ∧
      bit m1 i = true ∧ bit m2 i = false ∧
      bit m2 j = true ∧ bit m1 j = false ∧
      bit m1 k = true ∧ bit m2 k = true ∧
      k ≠ i ∧ k ≠ j ∧ isAdj7 k i = false ∧ isAdj7 k j = false) := by
  have hn := List.all_eq_true.mp (List.all_eq_true.mp all_no2_nested m1 (mem_no2Masks h1)) m2 (mem_no2Masks h2)
  simp only [Bool.or_eq_true] at hn
  rcases hn with ((h12 | h21) | hun) | hbr
  · left; intro i hi
    have := List.all_eq_true.mp h12 i (List.mem_finRange i)
    simp [hi] at this; exact this
  · right; left; intro i hi
    have := List.all_eq_true.mp h21 i (List.mem_finRange i)
    simp [hi] at this; exact this
  · right; right; left
    simp only [hasUnaligned, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hun
    rcases hun with ⟨i, _, j, _, ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩⟩
    exact ⟨i, j, a, b, c, d, e, f⟩
  · right; right; right
    simp only [hasBridge, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbr
    rcases hbr with ⟨i, _, j, _, ⟨⟨⟨⟨hij, hi1⟩, hi2⟩, hj2⟩, hj1⟩, k, _, ⟨⟨⟨⟨⟨hk1, hk2⟩, hki_ne⟩, hkj_ne⟩, hki⟩, hkj⟩⟩
    exact ⟨i, j, k, hij, hi1, hi2, hj2, hj1, hk1, hk2, hki_ne, hkj_ne, hki, hkj⟩

lemma fin3_eq_of_ne {a b c1 c2 : Fin 3} (hc : c1 ≠ c2)
    (ha1 : a ≠ c1) (ha2 : a ≠ c2) (hb1 : b ≠ c1) (hb2 : b ≠ c2) : a = b := by
  fin_cases c1 <;> fin_cases c2 <;> fin_cases a <;> fin_cases b <;> simp_all

end P8C5FreeC7

theorem t_f26c1debefcd :
  let AdjCycle : (n : Nat) → Fin n → Fin n → Prop := fun n i j =>
    i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n);
  let shift7 : Fin 7 → Nat → Fin 7 := fun i k => ⟨(i.val + k) % 7, Nat.mod_lt _ (Nat.zero_lt_succ 6)⟩;
  ∀ {V : Type} (G : SimpleGraph V),
    (¬ ∃ p : Fin 8 → V, Function.Injective p ∧
      ∀ i j : Fin 8, (G.Adj (p i) (p j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val))) →
    (¬ ∃ q : Fin 5 → V, Function.Injective q ∧ ∀ i j : Fin 5, (G.Adj (q i) (q j) ↔ AdjCycle 5 i j)) →
    ∀ (c : Fin 7 → V), Function.Injective c →
      (∀ i j : Fin 7, G.Adj (c i) (c j) ↔ AdjCycle 7 i j) →
      ∀ x1 x2 w1 w2 : V,
        (∀ k : Fin 7, x1 ≠ c k) → (∀ k : Fin 7, x2 ≠ c k) →
        (∃ k : Fin 7, G.Adj x1 (c k)) → (∃ k : Fin 7, G.Adj x2 (c k)) →
        (∃ k : Fin 7, ¬ G.Adj x1 (c k)) → (∃ k : Fin 7, ¬ G.Adj x2 (c k)) →
        (∀ k : Fin 7, w1 ≠ c k ∧ ¬ G.Adj w1 (c k)) →
        (∀ k : Fin 7, w2 ≠ c k ∧ ¬ G.Adj w2 (c k)) →
        x1 ≠ x2 → ¬ G.Adj x1 x2 →
        G.Adj x1 w1 → ¬ G.Adj x2 w1 → G.Adj x2 w2 → ¬ G.Adj x1 w2 →
        ((∃ (s : Fin 7 → Fin 3) (c1 c2 : Fin 3),
            (∀ i j : Fin 7, AdjCycle 7 i j → s i ≠ s j) ∧ c1 ≠ c2 ∧
            (∀ i : Fin 7, G.Adj x1 (c i) → s i ≠ c1) ∧
            (∀ i : Fin 7, G.Adj x2 (c i) → s i ≠ c2)) →
          (∀ e : V, (∀ k : Fin 7, e ≠ c k ∧ ¬ G.Adj e (c k)) →
            ¬ G.Adj x1 e → ¬ G.Adj x2 e → ¬ (G.Adj w1 e ∧ G.Adj w2 e)) ∧
          (∀ e1 e2 : V, (∀ k : Fin 7, e1 ≠ c k ∧ ¬ G.Adj e1 (c k)) →
            (∀ k : Fin 7, e2 ≠ c k ∧ ¬ G.Adj e2 (c k)) →
            ¬ G.Adj x1 e1 → ¬ G.Adj x1 e2 → ¬ G.Adj x2 e1 → ¬ G.Adj x2 e2 →
            G.Adj e1 e2 → ¬ (G.Adj w1 e1 ∧ G.Adj w2 e2 ∧ ¬ G.Adj w1 e2 ∧ ¬ G.Adj w2 e1))) ∧
        (∀ e1 e2 : V, (∀ k : Fin 7, e1 ≠ c k ∧ ¬ G.Adj e1 (c k)) →
          (∀ k : Fin 7, e2 ≠ c k ∧ ¬ G.Adj e2 (c k)) →
          ¬ G.Adj x1 e1 → ¬ G.Adj x1 e2 → ¬ G.Adj x2 e1 → ¬ G.Adj x2 e2 →
          G.Adj e1 e2 → G.Adj w1 e1 → G.Adj w2 e2 → ¬ G.Adj w1 e2 → ¬ G.Adj w2 e1 →
          ¬ G.Adj w1 w2 ∧
          ((∀ i : Fin 7, G.Adj x1 (c i) → G.Adj x2 (c i)) ∨ (∀ i : Fin 7, G.Adj x2 (c i) → G.Adj x1 (c i))) ∧
          (∀ i : Fin 7, ¬ (G.Adj x1 (c i) ∧ ¬ G.Adj x1 (c (shift7 i 1)) ∧ ¬ G.Adj x1 (c (shift7 i 2)) ∧ ¬ G.Adj x1 (c (shift7 i 3)))) ∧
          (∀ i : Fin 7, ¬ (G.Adj x2 (c i) ∧ ¬ G.Adj x2 (c (shift7 i 1)) ∧ ¬ G.Adj x2 (c (shift7 i 2)) ∧ ¬ G.Adj x2 (c (shift7 i 3))))) := by
  classical
  intro AdjCycle shift7 V G hP8 hC5 c hc_inj hc_adj x1 x2 w1 w2
    hx1_c hx2_c hx1_ex hx2_ex _hx1_nex _hx2_nex hw1_c hw2_c
    hx1x2_ne hx1x2 hx1w1 hx2w1 hx2w2 hx1w2
  let m1 : Fin 128 := P8C5FreeC7.toMask (fun i => decide (G.Adj x1 (c i)))
  let m2 : Fin 128 := P8C5FreeC7.toMask (fun i => decide (G.Adj x2 (c i)))
  have hm1_bit : ∀ i : Fin 7, P8C5FreeC7.bit m1 i = decide (G.Adj x1 (c i)) :=
    fun i => P8C5FreeC7.testBit_toMask _ i
  have hm2_bit : ∀ i : Fin 7, P8C5FreeC7.bit m2 i = decide (G.Adj x2 (c i)) :=
    fun i => P8C5FreeC7.testBit_toMask _ i
  have hm1_nz : m1.val ≠ 0 := by
    rcases hx1_ex with ⟨k, hk⟩
    intro h0
    have hbit := hm1_bit k
    simp [P8C5FreeC7.bit, h0, hk] at hbit
  have hm2_nz : m2.val ≠ 0 := by
    rcases hx2_ex with ⟨k, hk⟩
    intro h0
    have hbit := hm2_bit k
    simp [P8C5FreeC7.bit, h0, hk] at hbit
  have hm1_noC5 : P8C5FreeC7.okNoC5 m1 = true := by
    rw [P8C5FreeC7.okNoC5, List.all_eq_true]
    intro a _
    cases h0 : P8C5FreeC7.bit m1 a <;> cases h3 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 3) <;>
      cases h1 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 1) <;> cases h2 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 2) <;> simp
    rw [hm1_bit] at h0 h1 h2 h3
    exact P8C5FreeC7.no_c5_gap2 G hC5 c hc_inj hc_adj x1 hx1_c a
      (of_decide_eq_true h0) (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_true h3)
  have hm2_noC5 : P8C5FreeC7.okNoC5 m2 = true := by
    rw [P8C5FreeC7.okNoC5, List.all_eq_true]
    intro a _
    cases h0 : P8C5FreeC7.bit m2 a <;> cases h3 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 3) <;>
      cases h1 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 1) <;> cases h2 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 2) <;> simp
    rw [hm2_bit] at h0 h1 h2 h3
    exact P8C5FreeC7.no_c5_gap2 G hC5 c hc_inj hc_adj x2 hx2_c a
      (of_decide_eq_true h0) (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_true h3)
  have hPartB :
    ∀ e1 e2 : V, (∀ k : Fin 7, e1 ≠ c k ∧ ¬ G.Adj e1 (c k)) →
      (∀ k : Fin 7, e2 ≠ c k ∧ ¬ G.Adj e2 (c k)) →
      ¬ G.Adj x1 e1 → ¬ G.Adj x1 e2 → ¬ G.Adj x2 e1 → ¬ G.Adj x2 e2 →
      G.Adj e1 e2 → G.Adj w1 e1 → G.Adj w2 e2 → ¬ G.Adj w1 e2 → ¬ G.Adj w2 e1 →
      ¬ G.Adj w1 w2 ∧
      ((∀ i : Fin 7, G.Adj x1 (c i) → G.Adj x2 (c i)) ∨ (∀ i : Fin 7, G.Adj x2 (c i) → G.Adj x1 (c i))) ∧
      (∀ i : Fin 7, ¬ (G.Adj x1 (c i) ∧ ¬ G.Adj x1 (c (shift7 i 1)) ∧ ¬ G.Adj x1 (c (shift7 i 2)) ∧ ¬ G.Adj x1 (c (shift7 i 3)))) ∧
      (∀ i : Fin 7, ¬ (G.Adj x2 (c i) ∧ ¬ G.Adj x2 (c (shift7 i 1)) ∧ ¬ G.Adj x2 (c (shift7 i 2)) ∧ ¬ G.Adj x2 (c (shift7 i 3)))) := by
    intro e1 e2 he1_c he2_c hx1e1 hx1e2 hx2e1 hx2e2 he1e2 hw1e1 hw2e2 hw1e2 hw2e1
    have hx1e1_ne : x1 ≠ e1 := fun h => hx1e2 (h ▸ he1e2)
    have hx1e2_ne : x1 ≠ e2 := fun h => hx1w2 (h ▸ hw2e2.symm)
    have hw1e2_ne : w1 ≠ e2 := fun h => hx1e2 (h ▸ hx1w1)
    have hx2e2_ne : x2 ≠ e2 := fun h => hx2e1 (h ▸ he1e2.symm)
    have hx2e1_ne : x2 ≠ e1 := fun h => hx2w1 (h ▸ hw1e1.symm)
    have hw2e1_ne : w2 ≠ e1 := fun h => hx2e1 (h ▸ hx2w2)
    have h3m1 : ∀ i : Fin 7, ¬ (G.Adj x1 (c i) ∧ ¬ G.Adj x1 (c (shift7 i 1)) ∧ ¬ G.Adj x1 (c (shift7 i 2)) ∧ ¬ G.Adj x1 (c (shift7 i 3))) := by
      rintro i ⟨h0, h1, h2, h3⟩
      exact P8C5FreeC7.no_p8_3miss G hP8 c hc_inj hc_adj x1 w1 e1 e2
        hx1_c hw1_c he1_c he2_c hx1w1 hw1e1 he1e2 hx1e1 hx1e2 hw1e2 hx1e1_ne hx1e2_ne hw1e2_ne i h0 h1 h2 h3
    have h3m2 : ∀ i : Fin 7, ¬ (G.Adj x2 (c i) ∧ ¬ G.Adj x2 (c (shift7 i 1)) ∧ ¬ G.Adj x2 (c (shift7 i 2)) ∧ ¬ G.Adj x2 (c (shift7 i 3))) := by
      rintro i ⟨h0, h1, h2, h3⟩
      exact P8C5FreeC7.no_p8_3miss G hP8 c hc_inj hc_adj x2 w2 e2 e1
        hx2_c hw2_c he2_c he1_c hx2w2 hw2e2 he1e2.symm hx2e2 hx2e1 hw2e1 hx2e2_ne hx2e1_ne hw2e1_ne i h0 h1 h2 h3
    have hm1_no3 : P8C5FreeC7.okNo3Miss m1 = true := by
      rw [P8C5FreeC7.okNo3Miss, List.all_eq_true]
      intro a _
      cases h0 : P8C5FreeC7.bit m1 a <;> cases h1 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 1) <;>
        cases h2 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 2) <;> cases h3 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 3) <;> simp
      rw [hm1_bit] at h0 h1 h2 h3
      exact h3m1 a ⟨of_decide_eq_true h0, of_decide_eq_false h1, of_decide_eq_false h2, of_decide_eq_false h3⟩
    have hm2_no3 : P8C5FreeC7.okNo3Miss m2 = true := by
      rw [P8C5FreeC7.okNo3Miss, List.all_eq_true]
      intro a _
      cases h0 : P8C5FreeC7.bit m2 a <;> cases h1 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 1) <;>
        cases h2 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 2) <;> cases h3 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 3) <;> simp
      rw [hm2_bit] at h0 h1 h2 h3
      exact h3m2 a ⟨of_decide_eq_true h0, of_decide_eq_false h1, of_decide_eq_false h2, of_decide_eq_false h3⟩
    have hm1_no2 : P8C5FreeC7.okNo2Miss m1 = true := P8C5FreeC7.mask_no2miss m1 hm1_nz hm1_noC5 hm1_no3
    have hm2_no2 : P8C5FreeC7.okNo2Miss m2 = true := P8C5FreeC7.mask_no2miss m2 hm2_nz hm2_noC5 hm2_no3
    have hw1w2 : ¬ G.Adj w1 w2 := by
      intro hww
      rcases P8C5FreeC7.mask_common_of_no2miss m1 m2 hm1_no2 hm2_no2 with ⟨k, hk1, hk2⟩
      rw [hm1_bit] at hk1; rw [hm2_bit] at hk2
      exact P8C5FreeC7.no_c5_w1w2_common G hC5 c x1 x2 w1 w2 hx1x2_ne hx1x2 hx1w1 hx2w1 hx2w2 hx1w2 hw1_c hw2_c hww k
        (of_decide_eq_true hk1) (of_decide_eq_true hk2)
    have hnest : (∀ i : Fin 7, G.Adj x1 (c i) → G.Adj x2 (c i)) ∨ (∀ i : Fin 7, G.Adj x2 (c i) → G.Adj x1 (c i)) := by
      rcases P8C5FreeC7.mask_nested_or_witness m1 m2 hm1_no2 hm2_no2 with h12 | h21 | ⟨i, j, hi1, hi2, hj2, hj1, hij_ne, hij⟩ | ⟨i, j, k, hij, hi1, hi2, hj2, hj1, hk1, hk2, hki_ne, hkj_ne, hki, hkj⟩
      · left; intro i hi
        have := h12 i (by rw [hm1_bit]; exact decide_eq_true hi)
        rw [hm2_bit] at this; exact of_decide_eq_true this
      · right; intro i hi
        have := h21 i (by rw [hm2_bit]; exact decide_eq_true hi)
        rw [hm1_bit] at this; exact of_decide_eq_true this
      · rw [hm1_bit] at hi1 hj1; rw [hm2_bit] at hi2 hj2
        exact False.elim (P8C5FreeC7.no_p8_unaligned_e1e2 G hP8 c hc_inj hc_adj x1 x2 w1 w2 e1 e2
          hx1_c hx2_c hw1_c hw2_c he1_c he2_c hx1x2_ne hx1x2 hx1w1 hx2w1 hx2w2 hx1w2 hw1w2
          hx1e1 hx1e2 hx2e1 hx2e2 he1e2 hw1e1 hw2e2 hw1e2 hw2e1 i j hij_ne hij
          (of_decide_eq_true hi1) (of_decide_eq_false hi2) (of_decide_eq_true hj2) (of_decide_eq_false hj1))
      · rw [hm1_bit] at hi1 hj1 hk1; rw [hm2_bit] at hi2 hj2 hk2
        exact False.elim (P8C5FreeC7.no_c5_bridge G hC5 c hc_inj hc_adj x1 x2 hx1_c hx2_c hx1x2_ne hx1x2
          i j k hij (of_decide_eq_true hi1) (of_decide_eq_false hi2) (of_decide_eq_true hj2) (of_decide_eq_false hj1)
          (of_decide_eq_true hk1) (of_decide_eq_true hk2) hki_ne hkj_ne hki hkj)
    exact ⟨hw1w2, hnest, h3m1, h3m2⟩
  refine ⟨?_, hPartB⟩
  -- Part A
  rintro ⟨s, c1, c2, hs_prop, hc12, hs1, hs2⟩
  have hinter_indep : ∀ i : Fin 7, ¬ (G.Adj x1 (c i) ∧ G.Adj x2 (c i) ∧
      G.Adj x1 (c (shift7 i 1)) ∧ G.Adj x2 (c (shift7 i 1))) := by
    rintro i ⟨h1a, h2a, h1b, h2b⟩
    have heq := P8C5FreeC7.fin3_eq_of_ne hc12 (hs1 i h1a) (hs2 i h2a)
      (hs1 (shift7 i 1) h1b) (hs2 (shift7 i 1) h2b)
    have hadj : AdjCycle 7 i (shift7 i 1) := by fin_cases i <;> decide
    exact hs_prop i (shift7 i 1) hadj heq
  constructor
  · -- Part A1: common E-vertex e
    intro e he_c hx1e hx2e ⟨hw1e, hw2e⟩
    have hx1e_ne : x1 ≠ e := fun h => hx1w2 (h ▸ hw2e.symm)
    have hx2e_ne : x2 ≠ e := fun h => hx2w1 (h ▸ hw1e.symm)
    by_cases hww : G.Adj w1 w2
    · -- Case w1 ~ w2: M1 cap M2 = empty, no 4-consecutive-missing, kill the 14 dihedral pairs
      have hdisj : ∀ i : Fin 7, ¬ (P8C5FreeC7.bit m1 i = true ∧ P8C5FreeC7.bit m2 i = true) := by
        rintro i ⟨h1, h2⟩
        rw [hm1_bit] at h1; rw [hm2_bit] at h2
        exact P8C5FreeC7.no_c5_w1w2_common G hC5 c x1 x2 w1 w2 hx1x2_ne hx1x2 hx1w1 hx2w1 hx2w2 hx1w2 hw1_c hw2_c hww i
          (of_decide_eq_true h1) (of_decide_eq_true h2)
      have hm1_no4 : P8C5FreeC7.okNo4Miss m1 = true := by
        rw [P8C5FreeC7.okNo4Miss, List.all_eq_true]
        intro a _
        cases h0 : P8C5FreeC7.bit m1 a <;> cases h1 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 1) <;>
          cases h2 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 2) <;> cases h3 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 3) <;>
          cases h4 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 4) <;> simp
        rw [hm1_bit] at h0 h1 h2 h3 h4
        exact P8C5FreeC7.no_p8_4miss G hP8 c hc_inj hc_adj x1 w1 e hx1_c hw1_c he_c hx1w1 hw1e hx1e hx1e_ne a
          (of_decide_eq_true h0) (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3) (of_decide_eq_false h4)
      have hm2_no4 : P8C5FreeC7.okNo4Miss m2 = true := by
        rw [P8C5FreeC7.okNo4Miss, List.all_eq_true]
        intro a _
        cases h0 : P8C5FreeC7.bit m2 a <;> cases h1 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 1) <;>
          cases h2 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 2) <;> cases h3 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 3) <;>
          cases h4 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 4) <;> simp
        rw [hm2_bit] at h0 h1 h2 h3 h4
        exact P8C5FreeC7.no_p8_4miss G hP8 c hc_inj hc_adj x2 w2 e hx2_c hw2_c he_c hx2w2 hw2e hx2e hx2e_ne a
          (of_decide_eq_true h0) (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3) (of_decide_eq_false h4)
      rcases P8C5FreeC7.mask_disj_pattern m1 m2 hm1_nz hm2_nz hm1_noC5 hm2_noC5 hm1_no4 hm2_no4 hdisj with
        ⟨a, d, hd, h2_2, h2_5, h1_0, h2_6, h2_0, h1_2, h1_5, h1_6⟩
      rw [hm2_bit] at h2_2 h2_5 h2_6 h2_0
      rw [hm1_bit] at h1_0 h1_2 h1_5 h1_6
      exact P8C5FreeC7.no_p8_disj_14 G hP8 c hc_inj hc_adj x1 x2 w1 e
        hx1_c hx2_c hw1_c he_c hx1x2_ne hx1x2 hx1w1 hx2w1 hx1e hx2e hw1e hx1e_ne hx2e_ne a d hd
        (of_decide_eq_true h2_2) (of_decide_eq_true h2_5) (of_decide_eq_true h1_0)
        (of_decide_eq_false h2_6) (of_decide_eq_false h2_0)
        (of_decide_eq_false h1_2) (of_decide_eq_false h1_5) (of_decide_eq_false h1_6)
    · -- Case w1 !~ w2: no 3-consec-missing via (x1, w1, e, w2) and (x2, w2, e, w1), then C_5 bridge
      have hx1w2_ne : x1 ≠ w2 := fun h => hx1x2 (h ▸ hx2w2.symm)
      have hx2w1_ne : x2 ≠ w1 := fun h => hx1x2 (h ▸ hx1w1)
      have hw1w2_ne : w1 ≠ w2 := fun h => hx1w2 (h ▸ hx1w1)
      have hm1_no3 : P8C5FreeC7.okNo3Miss m1 = true := by
        rw [P8C5FreeC7.okNo3Miss, List.all_eq_true]
        intro a _
        cases h0 : P8C5FreeC7.bit m1 a <;> cases h1 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 1) <;>
          cases h2 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 2) <;> cases h3 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 3) <;> simp
        rw [hm1_bit] at h0 h1 h2 h3
        exact P8C5FreeC7.no_p8_3miss G hP8 c hc_inj hc_adj x1 w1 e w2
          hx1_c hw1_c he_c hw2_c hx1w1 hw1e hw2e.symm hx1e hx1w2 hww hx1e_ne hx1w2_ne hw1w2_ne a
          (of_decide_eq_true h0) (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3)
      have hm2_no3 : P8C5FreeC7.okNo3Miss m2 = true := by
        rw [P8C5FreeC7.okNo3Miss, List.all_eq_true]
        intro a _
        cases h0 : P8C5FreeC7.bit m2 a <;> cases h1 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 1) <;>
          cases h2 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 2) <;> cases h3 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 3) <;> simp
        rw [hm2_bit] at h0 h1 h2 h3
        exact P8C5FreeC7.no_p8_3miss G hP8 c hc_inj hc_adj x2 w2 e w1
          hx2_c hw2_c he_c hw1_c hx2w2 hw2e hw1e.symm hx2e hx2w1 (fun h => hww h.symm) hx2e_ne hx2w1_ne hw1w2_ne.symm a
          (of_decide_eq_true h0) (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3)
      have hm1_no2 : P8C5FreeC7.okNo2Miss m1 = true := P8C5FreeC7.mask_no2miss m1 hm1_nz hm1_noC5 hm1_no3
      have hm2_no2 : P8C5FreeC7.okNo2Miss m2 = true := P8C5FreeC7.mask_no2miss m2 hm2_nz hm2_noC5 hm2_no3
      have hbit_indep : ∀ i : Fin 7, ¬ (P8C5FreeC7.bit m1 i = true ∧ P8C5FreeC7.bit m2 i = true ∧
          P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 i 1) = true ∧ P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 i 1) = true) := by
        rintro i ⟨h1a, h2a, h1b, h2b⟩
        rw [hm1_bit] at h1a h1b; rw [hm2_bit] at h2a h2b
        exact hinter_indep i ⟨of_decide_eq_true h1a, of_decide_eq_true h2a, of_decide_eq_true h1b, of_decide_eq_true h2b⟩
      rcases P8C5FreeC7.mask_bridge_of_no2miss_indep m1 m2 hm1_no2 hm2_no2 hbit_indep with
        ⟨i, j, k, hij, hi1, hi2, hj2, hj1, hk1, hk2, hki_ne, hkj_ne, hki, hkj⟩
      rw [hm1_bit] at hi1 hj1 hk1; rw [hm2_bit] at hi2 hj2 hk2
      exact P8C5FreeC7.no_c5_bridge G hC5 c hc_inj hc_adj x1 x2 hx1_c hx2_c hx1x2_ne hx1x2
        i j k hij (of_decide_eq_true hi1) (of_decide_eq_false hi2) (of_decide_eq_true hj2) (of_decide_eq_false hj1)
        (of_decide_eq_true hk1) (of_decide_eq_true hk2) hki_ne hkj_ne hki hkj
  · -- Part A2: bridging E-edge e1 ~ e2 -> corollary of Part B!
    intro e1 e2 he1_c he2_c hx1e1 hx1e2 hx2e1 hx2e2 he1e2 ⟨hw1e1, hw2e2, hw1e2, hw2e1⟩
    rcases hPartB e1 e2 he1_c he2_c hx1e1 hx1e2 hx2e1 hx2e2 he1e2 hw1e1 hw2e2 hw1e2 hw2e1 with
      ⟨_, hnest, h3m1, h3m2⟩
    rcases hnest with h12 | h21
    · have hm1_no3 : P8C5FreeC7.okNo3Miss m1 = true := by
        rw [P8C5FreeC7.okNo3Miss, List.all_eq_true]
        intro a _
        cases h0 : P8C5FreeC7.bit m1 a <;> cases h1 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 1) <;>
          cases h2 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 2) <;> cases h3 : P8C5FreeC7.bit m1 (P8C5FreeC7.shift7 a 3) <;> simp
        rw [hm1_bit] at h0 h1 h2 h3
        exact h3m1 a ⟨of_decide_eq_true h0, of_decide_eq_false h1, of_decide_eq_false h2, of_decide_eq_false h3⟩
      have hm1_no2 := P8C5FreeC7.mask_no2miss m1 hm1_nz hm1_noC5 hm1_no3
      rcases P8C5FreeC7.mask_not_indep_of_no2miss m1 hm1_no2 with ⟨i, hi, hi1⟩
      rw [hm1_bit] at hi hi1
      have h1a := of_decide_eq_true hi
      have h1b := of_decide_eq_true hi1
      exact hinter_indep i ⟨h1a, h12 i h1a, h1b, h12 _ h1b⟩
    · have hm2_no3 : P8C5FreeC7.okNo3Miss m2 = true := by
        rw [P8C5FreeC7.okNo3Miss, List.all_eq_true]
        intro a _
        cases h0 : P8C5FreeC7.bit m2 a <;> cases h1 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 1) <;>
          cases h2 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 2) <;> cases h3 : P8C5FreeC7.bit m2 (P8C5FreeC7.shift7 a 3) <;> simp
        rw [hm2_bit] at h0 h1 h2 h3
        exact h3m2 a ⟨of_decide_eq_true h0, of_decide_eq_false h1, of_decide_eq_false h2, of_decide_eq_false h3⟩
      have hm2_no2 := P8C5FreeC7.mask_no2miss m2 hm2_nz hm2_noC5 hm2_no3
      rcases P8C5FreeC7.mask_not_indep_of_no2miss m2 hm2_no2 with ⟨i, hi, hi1⟩
      rw [hm2_bit] at hi hi1
      have h2a := of_decide_eq_true hi
      have h2b := of_decide_eq_true hi1
      exact hinter_indep i ⟨h21 i h2a, h2a, h21 _ h2b, h2b⟩

#print axioms t_f26c1debefcd

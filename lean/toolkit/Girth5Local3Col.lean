import Mathlib

/-!
# DMP / PDL Verbose IM Frame (6eacf8dc7a99 — Girth-≥5 4-Local 3-Coloring Distribution)

- **COUNT:** 4-vertex induced subgraphs of a girth-≥5 graph (38 labeled forests out of 64 masks on `Fin 4`, 6 isomorphism classes: `E_4`, `K_2+2K_1`, `2K_2`, `P_3+K_1`, `P_4`, `K_{1,3}`), 81 3-colorings (`Fin 81`), 20 `S_4 × S_3` orbits of proper 4-colorings, 7 `S_3 × S_3` orbits of 3-vertex marginals, total scaled mass 36.
- **WHY-LINKS:**
  1. Every 4-vertex induced subgraph of a triangle-free, `C_4`-free simple graph is a forest (no `C_3`, no `C_4`, and any cycle on ≤ 4 vertices has length 3 or 4).
  2. Define `mu4 a cs` using the manifestly `S_4`-invariant 4-tuple `sig4 a cs = (∑ deg_i, ∑ deg_i^2, #{i ≠ j : c_i = c_j}, ∑_{i ≠ j, c_i = c_j} (deg_i + deg_j))` gated by `!hasMonoEdge a cs`:
     - `S_4`-invariance holds for ALL pullback graphs (even non-injective `vs`) algebraically via `Equiv.sum_comp`.
     - Monochromatic-edge vanishing holds immediately from the `hasMonoEdge` gate.
     - Total mass 36 on every injective 4-tuple reduces to the 38 labeled forests on `Fin 4` (verified by kernel `decide`).
     - 3-vertex marginal consistency reduces to: for every 4-vertex forest `m`, summing `mu4 (maskAdj m)` over `cw : Fin 3` at index 3 equals `nu3 (restrict3 m) c0 c1 c2`, which depends only on the 3-vertex induced subgraph on `{vs 0, vs 1, vs 2}` (verified by kernel `decide`).
- **TICKS:** Algebraic `S_4`-invariance via `Equiv.sum_comp` + finite kernel `decide` over `Fin 64` (38 forests); 0 sorry, no `native_decide`, standard axioms only.
- **BREAK:** Attempting uniform proper 3-colorings fails 3-vertex consistency when `w` has degree 2 into `{v_0, v_1, v_2}`; the 20-orbit integer linear system has rank 25/27 and yields this exact non-negative integer solution of mass 36 with 10 nonzero `sig4` classes.
- **BRICK:** Girth5Local3Col (standalone, zero rest imports, defs: none).
-/

namespace Girth5Local3Col

def bNat (b : Bool) : Nat := if b then 1 else 0

def deg4 (a : Fin 4 → Fin 4 → Bool) (i : Fin 4) : Nat :=
  bNat (a i 0) + bNat (a i 1) + bNat (a i 2) + bNat (a i 3)

def s1 (a : Fin 4 → Fin 4 → Bool) : Nat :=
  deg4 a 0 + deg4 a 1 + deg4 a 2 + deg4 a 3

def s2 (a : Fin 4 → Fin 4 → Bool) : Nat :=
  deg4 a 0 * deg4 a 0 + deg4 a 1 * deg4 a 1 + deg4 a 2 * deg4 a 2 + deg4 a 3 * deg4 a 3

def eqPair (cs : Fin 4 → Fin 3) (i j : Fin 4) : Nat :=
  if i != j && cs i == cs j then 1 else 0

def eqRow (cs : Fin 4 → Fin 3) (i : Fin 4) : Nat :=
  eqPair cs i 0 + eqPair cs i 1 + eqPair cs i 2 + eqPair cs i 3

def numEq (cs : Fin 4 → Fin 3) : Nat :=
  eqRow cs 0 + eqRow cs 1 + eqRow cs 2 + eqRow cs 3

def eqDegPair (a : Fin 4 → Fin 4 → Bool) (cs : Fin 4 → Fin 3) (i j : Fin 4) : Nat :=
  if i != j && cs i == cs j then deg4 a i + deg4 a j else 0

def eqDegRow (a : Fin 4 → Fin 4 → Bool) (cs : Fin 4 → Fin 3) (i : Fin 4) : Nat :=
  eqDegPair a cs i 0 + eqDegPair a cs i 1 + eqDegPair a cs i 2 + eqDegPair a cs i 3

def eqDeg (a : Fin 4 → Fin 4 → Bool) (cs : Fin 4 → Fin 3) : Nat :=
  eqDegRow a cs 0 + eqDegRow a cs 1 + eqDegRow a cs 2 + eqDegRow a cs 3

def hasMonoEdge (a : Fin 4 → Fin 4 → Bool) (cs : Fin 4 → Fin 3) : Bool :=
  (List.finRange 4).any fun i => (List.finRange 4).any fun j => a i j && (cs i == cs j)

def muWeight : Nat × Nat × Nat × Nat → Nat
  | (0, 0, 4, 0) => 2
  | (2, 2, 2, 0) => 2
  | (2, 2, 4, 4) => 2
  | (4, 4, 2, 4) => 1
  | (4, 4, 4, 8) => 1
  | (4, 6, 2, 2) => 2
  | (4, 6, 4, 8) => 2
  | (6, 10, 2, 4) => 2
  | (6, 10, 2, 6) => 2
  | (6, 12, 2, 4) => 2
  | _ => 0

def mu4 (a : Fin 4 → Fin 4 → Bool) (cs : Fin 4 → Fin 3) : Nat :=
  if hasMonoEdge a cs then 0
  else muWeight (s1 a, s2 a, numEq cs, eqDeg a cs)

lemma sum_fin4 (f : Fin 4 → Nat) : (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_four]

lemma deg4_perm (pi : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 4 → Bool) (i : Fin 4) :
    deg4 (fun u v => a (pi u) (pi v)) i = deg4 a (pi i) := by
  unfold deg4
  rw [← sum_fin4 (fun j => bNat (a (pi i) (pi j))), ← sum_fin4 (fun j => bNat (a (pi i) j))]
  exact Equiv.sum_comp pi (fun j => bNat (a (pi i) j))

lemma s1_perm (pi : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 4 → Bool) :
    s1 (fun u v => a (pi u) (pi v)) = s1 a := by
  unfold s1
  rw [← sum_fin4 (fun i => deg4 (fun u v => a (pi u) (pi v)) i), ← sum_fin4 (fun i => deg4 a i)]
  simp_rw [deg4_perm]
  exact Equiv.sum_comp pi (fun i => deg4 a i)

lemma s2_perm (pi : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 4 → Bool) :
    s2 (fun u v => a (pi u) (pi v)) = s2 a := by
  unfold s2
  rw [← sum_fin4 (fun i => deg4 (fun u v => a (pi u) (pi v)) i * deg4 (fun u v => a (pi u) (pi v)) i),
      ← sum_fin4 (fun i => deg4 a i * deg4 a i)]
  simp_rw [deg4_perm]
  exact Equiv.sum_comp pi (fun i => deg4 a i * deg4 a i)

lemma eqPair_perm (pi : Equiv.Perm (Fin 4)) (cs : Fin 4 → Fin 3) (i j : Fin 4) :
    eqPair (fun u => cs (pi u)) i j = eqPair cs (pi i) (pi j) := by
  unfold eqPair
  have h : (i != j) = (pi i != pi j) := by
    by_cases hij : i = j
    · subst hij; simp
    · have hpij : pi i ≠ pi j := fun h => hij (pi.injective h)
      simp [bne, hij, hpij]
  rw [h]

lemma eqRow_perm (pi : Equiv.Perm (Fin 4)) (cs : Fin 4 → Fin 3) (i : Fin 4) :
    eqRow (fun u => cs (pi u)) i = eqRow cs (pi i) := by
  unfold eqRow
  rw [← sum_fin4 (fun j => eqPair (fun u => cs (pi u)) i j),
      ← sum_fin4 (fun j => eqPair cs (pi i) j)]
  simp_rw [eqPair_perm]
  exact Equiv.sum_comp pi (fun j => eqPair cs (pi i) j)

lemma numEq_perm (pi : Equiv.Perm (Fin 4)) (cs : Fin 4 → Fin 3) :
    numEq (fun u => cs (pi u)) = numEq cs := by
  unfold numEq
  rw [← sum_fin4 (fun i => eqRow (fun u => cs (pi u)) i), ← sum_fin4 (fun i => eqRow cs i)]
  simp_rw [eqRow_perm]
  exact Equiv.sum_comp pi (fun i => eqRow cs i)

lemma eqDegPair_perm (pi : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 4 → Bool)
    (cs : Fin 4 → Fin 3) (i j : Fin 4) :
    eqDegPair (fun u v => a (pi u) (pi v)) (fun u => cs (pi u)) i j =
      eqDegPair a cs (pi i) (pi j) := by
  unfold eqDegPair
  have h : (i != j) = (pi i != pi j) := by
    by_cases hij : i = j
    · subst hij; simp
    · have hpij : pi i ≠ pi j := fun h => hij (pi.injective h)
      simp [bne, hij, hpij]
  rw [h, deg4_perm, deg4_perm]

lemma eqDegRow_perm (pi : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 4 → Bool)
    (cs : Fin 4 → Fin 3) (i : Fin 4) :
    eqDegRow (fun u v => a (pi u) (pi v)) (fun u => cs (pi u)) i =
      eqDegRow a cs (pi i) := by
  unfold eqDegRow
  rw [← sum_fin4 (fun j => eqDegPair (fun u v => a (pi u) (pi v)) (fun u => cs (pi u)) i j),
      ← sum_fin4 (fun j => eqDegPair a cs (pi i) j)]
  simp_rw [eqDegPair_perm]
  exact Equiv.sum_comp pi (fun j => eqDegPair a cs (pi i) j)

lemma eqDeg_perm (pi : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 4 → Bool) (cs : Fin 4 → Fin 3) :
    eqDeg (fun u v => a (pi u) (pi v)) (fun u => cs (pi u)) = eqDeg a cs := by
  unfold eqDeg
  rw [← sum_fin4 (fun i => eqDegRow (fun u v => a (pi u) (pi v)) (fun u => cs (pi u)) i),
      ← sum_fin4 (fun i => eqDegRow a cs i)]
  simp_rw [eqDegRow_perm]
  exact Equiv.sum_comp pi (fun i => eqDegRow a cs i)

lemma hasMonoEdge_iff (a : Fin 4 → Fin 4 → Bool) (cs : Fin 4 → Fin 3) :
    hasMonoEdge a cs = true ↔ ∃ i j : Fin 4, a i j = true ∧ cs i = cs j := by
  unfold hasMonoEdge
  simp [List.any_eq_true, List.mem_finRange, Bool.and_eq_true]

lemma hasMonoEdge_perm (pi : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 4 → Bool)
    (cs : Fin 4 → Fin 3) :
    hasMonoEdge (fun u v => a (pi u) (pi v)) (fun u => cs (pi u)) = hasMonoEdge a cs := by
  apply Bool.eq_iff_iff.mpr
  rw [hasMonoEdge_iff, hasMonoEdge_iff]
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨pi i, pi j, hij⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨pi.symm i, pi.symm j, by simpa using hij⟩

lemma mu4_perm (pi : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 4 → Bool) (cs : Fin 4 → Fin 3) :
    mu4 (fun u v => a (pi u) (pi v)) (fun u => cs (pi u)) = mu4 a cs := by
  unfold mu4
  rw [hasMonoEdge_perm, s1_perm, s2_perm, numEq_perm, eqDeg_perm]

def maskBit (m : Fin 64) (k : Nat) : Bool := (m.val / 2 ^ k) % 2 == 1

def maskAdj (m : Fin 64) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 => maskBit m 0
  | 1, 0 => maskBit m 0
  | 0, 2 => maskBit m 1
  | 2, 0 => maskBit m 1
  | 0, 3 => maskBit m 2
  | 3, 0 => maskBit m 2
  | 1, 2 => maskBit m 3
  | 2, 1 => maskBit m 3
  | 1, 3 => maskBit m 4
  | 3, 1 => maskBit m 4
  | 2, 3 => maskBit m 5
  | 3, 2 => maskBit m 5
  | _, _ => false

def isForestMask (m : Fin 64) : Bool :=
  let b0 := maskBit m 0
  let b1 := maskBit m 1
  let b2 := maskBit m 2
  let b3 := maskBit m 3
  let b4 := maskBit m 4
  let b5 := maskBit m 5
  !(b0 && b1 && b3) &&
  !(b0 && b2 && b4) &&
  !(b1 && b2 && b5) &&
  !(b3 && b4 && b5) &&
  !(b0 && b3 && b5 && b2) &&
  !(b0 && b4 && b5 && b1) &&
  !(b1 && b3 && b4 && b2)

def restrict3 (m : Fin 64) : Fin 8 :=
  ⟨bNat (maskBit m 0) + 2 * bNat (maskBit m 1) + 4 * bNat (maskBit m 3), by
    have h0 : bNat (maskBit m 0) ≤ 1 := by cases maskBit m 0 <;> decide
    have h1 : bNat (maskBit m 1) ≤ 1 := by cases maskBit m 1 <;> decide
    have h3 : bNat (maskBit m 3) ≤ 1 := by cases maskBit m 3 <;> decide
    omega⟩

def nu3 (m3 : Fin 8) (c0 c1 c2 : Fin 3) : Nat :=
  let e01 := m3.val % 2 == 1
  let e02 := (m3.val / 2) % 2 == 1
  let e12 := (m3.val / 4) % 2 == 1
  if (e01 && (c0 == c1)) || (e02 && (c0 == c2)) || (e12 && (c1 == c2)) then 0
  else
    let e3 := bNat e01 + bNat e02 + bNat e12
    let eq01 := c0 == c1
    let eq02 := c0 == c2
    let eq12 := c1 == c2
    let allSame := eq01 && eq12
    let allDiff := !eq01 && !eq02 && !eq12
    if e3 == 0 then
      if !allSame && !allDiff then 2 else 0
    else if e3 == 1 then 2
    else if allDiff then 4 else 2

def decode4Local : Fin 81 → Fin 4 → Fin 3 := fun idx i =>
  ⟨(idx.val / 3 ^ i.val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩

lemma total_mass_forest (m : Fin 64) (hm : isForestMask m = true) :
    ((List.finRange 81).foldl (fun (acc : Nat) (idx : Fin 81) =>
      acc + mu4 (maskAdj m) (decode4Local idx)) 0) = 36 := by
  fin_cases m <;> first | exact absurd hm (by decide) | decide

lemma marginal_forest :
    ∀ (m : Fin 64) (c0 c1 c2 : Fin 3), isForestMask m = true →
      ((List.finRange 3).foldl (fun (acc : Nat) (cw : Fin 3) =>
        acc + mu4 (maskAdj m) (fun i => if i.val == 3 then cw else ![c0, c1, c2, 0] i)) 0) =
      nu3 (restrict3 m) c0 c1 c2 := by
  decide

def adjMask (a : Fin 4 → Fin 4 → Bool) : Fin 64 :=
  ⟨bNat (a 0 1) + 2 * bNat (a 0 2) + 4 * bNat (a 0 3) +
   8 * bNat (a 1 2) + 16 * bNat (a 1 3) + 32 * bNat (a 2 3), by
    have h01 : bNat (a 0 1) ≤ 1 := by cases a 0 1 <;> decide
    have h02 : bNat (a 0 2) ≤ 1 := by cases a 0 2 <;> decide
    have h03 : bNat (a 0 3) ≤ 1 := by cases a 0 3 <;> decide
    have h12 : bNat (a 1 2) ≤ 1 := by cases a 1 2 <;> decide
    have h13 : bNat (a 1 3) ≤ 1 := by cases a 1 3 <;> decide
    have h23 : bNat (a 2 3) ≤ 1 := by cases a 2 3 <;> decide
    omega⟩

lemma maskBit_adjMask (a : Fin 4 → Fin 4 → Bool) :
    maskBit (adjMask a) 0 = a 0 1 ∧
    maskBit (adjMask a) 1 = a 0 2 ∧
    maskBit (adjMask a) 2 = a 0 3 ∧
    maskBit (adjMask a) 3 = a 1 2 ∧
    maskBit (adjMask a) 4 = a 1 3 ∧
    maskBit (adjMask a) 5 = a 2 3 := by
  simp only [maskBit, adjMask, bNat]
  cases a 0 1 <;> cases a 0 2 <;> cases a 0 3 <;>
  cases a 1 2 <;> cases a 1 3 <;> cases a 2 3 <;> decide

lemma maskAdj_adjMask (a : Fin 4 → Fin 4 → Bool)
    (hsym : ∀ i j, a i j = a j i) (hirr : ∀ i, a i i = false) :
    maskAdj (adjMask a) = a := by
  have hb := maskBit_adjMask a
  rcases hb with ⟨h0, h1, h2, h3, h4, h5⟩
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [maskAdj, h0, h1, h2, h3, h4, h5, hirr] <;>
    exact hsym _ _

lemma isForestMask_pullback {N : Nat} (adj : Fin N → Fin N → Bool)
    (hsym : ∀ u v : Fin N, adj u v = adj v u)
    (hC3 : ∀ a b c : Fin N, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true))
    (hC4 : ∀ a b c d : Fin N, a ≠ c → b ≠ d →
      ¬ (adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true))
    (vs : Fin 4 → Fin N) (hinj : ∀ i j : Fin 4, vs i = vs j → i = j) :
    isForestMask (adjMask (fun i j => adj (vs i) (vs j))) = true := by
  have hb := maskBit_adjMask (fun i j => adj (vs i) (vs j))
  rcases hb with ⟨h0, h1, h2, h3, h4, h5⟩
  have hne : ∀ i j : Fin 4, i ≠ j → vs i ≠ vs j := fun i j hij h => hij (hinj i j h)
  unfold isForestMask
  rw [h0, h1, h2, h3, h4, h5]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true] at h
    exact hC3 (vs 0) (vs 1) (vs 2) ⟨h.1.1, h.2, (hsym _ _).trans h.1.2⟩
  · by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true] at h
    exact hC3 (vs 0) (vs 1) (vs 3) ⟨h.1.1, h.2, (hsym _ _).trans h.1.2⟩
  · by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true] at h
    exact hC3 (vs 0) (vs 2) (vs 3) ⟨h.1.1, h.2, (hsym _ _).trans h.1.2⟩
  · by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true] at h
    exact hC3 (vs 1) (vs 2) (vs 3) ⟨h.1.1, h.2, (hsym _ _).trans h.1.2⟩
  · by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true] at h
    exact hC4 (vs 0) (vs 1) (vs 2) (vs 3) (hne 0 2 (by decide)) (hne 1 3 (by decide))
      ⟨h.1.1.1, h.1.1.2, h.1.2, (hsym _ _).trans h.2⟩
  · by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true] at h
    exact hC4 (vs 0) (vs 1) (vs 3) (vs 2) (hne 0 3 (by decide)) (hne 1 2 (by decide))
      ⟨h.1.1.1, h.1.1.2, (hsym _ _).trans h.1.2, (hsym _ _).trans h.2⟩
  · by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true] at h
    exact hC4 (vs 0) (vs 2) (vs 1) (vs 3) (hne 0 1 (by decide)) (hne 2 3 (by decide))
      ⟨h.1.1.1, (hsym _ _).trans h.1.1.2, h.1.2, (hsym _ _).trans h.2⟩

end Girth5Local3Col

open Girth5Local3Col in
theorem t_6eacf8dc7a99 :
  ∀ (n : Nat)
    (adj : Fin (n + 4) → Fin (n + 4) → Bool),
    let N : Nat := n + 4
    let decode4 : Fin 81 → Fin 4 → Fin 3 := fun idx i =>
      ⟨(idx.val / 3 ^ i.val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩
    (∀ u v : Fin N, adj u v = adj v u) →
    (∀ u : Fin N, adj u u = false) →
    (∀ a b c : Fin N, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true)) →
    (∀ a b c d : Fin N, a ≠ c → b ≠ d →
      ¬ (adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true)) →
    ∃ (mu : (Fin 4 → Fin N) → (Fin 4 → Fin 3) → Nat),
      (∀ (pi : Fin 4 → Fin 4), (∀ i j : Fin 4, pi i = pi j → i = j) →
        ∀ (vs : Fin 4 → Fin N) (cs : Fin 4 → Fin 3),
          mu (fun i => vs (pi i)) (fun i => cs (pi i)) = mu vs cs) ∧
      (∀ (vs : Fin 4 → Fin N) (cs : Fin 4 → Fin 3),
        (∃ i j : Fin 4, adj (vs i) (vs j) = true ∧ cs i = cs j) → mu vs cs = 0) ∧
      (∀ (vs : Fin 4 → Fin N), (∀ i j : Fin 4, vs i = vs j → i = j) →
        ((List.finRange 81).foldl (fun (acc : Nat) (idx : Fin 81) =>
          acc + mu vs (decode4 idx)) 0) = 36) ∧
      (∀ (vs : Fin 4 → Fin N) (w1 w2 : Fin N) (cs : Fin 4 → Fin 3),
        (∀ i j : Fin 4, i.val < 3 → j.val < 3 → vs i = vs j → i = j) →
        (∀ i : Fin 4, i.val < 3 → w1 ≠ vs i ∧ w2 ≠ vs i) →
        ((List.finRange 3).foldl (fun (acc : Nat) (cw : Fin 3) =>
          acc + mu (fun i => if i.val == 3 then w1 else vs i)
                   (fun i => if i.val == 3 then cw else cs i)) 0) =
        ((List.finRange 3).foldl (fun (acc : Nat) (cw : Fin 3) =>
          acc + mu (fun i => if i.val == 3 then w2 else vs i)
                   (fun i => if i.val == 3 then cw else cs i)) 0)) := by
  intro n adj N decode4 hsym hirr hC3 hC4
  refine ⟨fun vs cs => mu4 (fun i j => adj (vs i) (vs j)) cs, ?_, ?_, ?_, ?_⟩
  · intro pi hpi vs cs
    let e : Equiv.Perm (Fin 4) := Equiv.ofBijective pi (Finite.injective_iff_bijective.mp hpi)
    exact mu4_perm e (fun i j => adj (vs i) (vs j)) cs
  · intro vs cs hmono
    dsimp only
    unfold mu4
    rw [(hasMonoEdge_iff _ _).mpr hmono]
    rfl
  · intro vs hinj
    have hm : maskAdj (adjMask (fun i j => adj (vs i) (vs j))) = fun i j => adj (vs i) (vs j) :=
      maskAdj_adjMask _ (fun i j => hsym (vs i) (vs j)) (fun i => hirr (vs i))
    have hf : isForestMask (adjMask (fun i j => adj (vs i) (vs j))) = true :=
      isForestMask_pullback adj hsym hC3 hC4 vs hinj
    have h := total_mass_forest (adjMask (fun i j => adj (vs i) (vs j))) hf
    rw [hm] at h
    exact h
  · intro vs w1 w2 cs hdist hw
    have hinj1 : ∀ i j : Fin 4,
        (if i.val == 3 then w1 else vs i) = (if j.val == 3 then w1 else vs j) → i = j := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢
      · exact absurd (hdist 0 1 (by decide) (by decide) h) (by decide)
      · exact absurd (hdist 0 2 (by decide) (by decide) h) (by decide)
      · exact absurd h.symm (hw 0 (by decide)).1
      · exact absurd (hdist 1 0 (by decide) (by decide) h) (by decide)
      · exact absurd (hdist 1 2 (by decide) (by decide) h) (by decide)
      · exact absurd h.symm (hw 1 (by decide)).1
      · exact absurd (hdist 2 0 (by decide) (by decide) h) (by decide)
      · exact absurd (hdist 2 1 (by decide) (by decide) h) (by decide)
      · exact absurd h.symm (hw 2 (by decide)).1
      · exact absurd h (hw 0 (by decide)).1
      · exact absurd h (hw 1 (by decide)).1
      · exact absurd h (hw 2 (by decide)).1
    have hinj2 : ∀ i j : Fin 4,
        (if i.val == 3 then w2 else vs i) = (if j.val == 3 then w2 else vs j) → i = j := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢
      · exact absurd (hdist 0 1 (by decide) (by decide) h) (by decide)
      · exact absurd (hdist 0 2 (by decide) (by decide) h) (by decide)
      · exact absurd h.symm (hw 0 (by decide)).2
      · exact absurd (hdist 1 0 (by decide) (by decide) h) (by decide)
      · exact absurd (hdist 1 2 (by decide) (by decide) h) (by decide)
      · exact absurd h.symm (hw 1 (by decide)).2
      · exact absurd (hdist 2 0 (by decide) (by decide) h) (by decide)
      · exact absurd (hdist 2 1 (by decide) (by decide) h) (by decide)
      · exact absurd h.symm (hw 2 (by decide)).2
      · exact absurd h (hw 0 (by decide)).2
      · exact absurd h (hw 1 (by decide)).2
      · exact absurd h (hw 2 (by decide)).2
    let vs1 : Fin 4 → Fin N := fun i => if i.val == 3 then w1 else vs i
    let vs2 : Fin 4 → Fin N := fun i => if i.val == 3 then w2 else vs i
    have hcs : ∀ cw : Fin 3,
        (fun i : Fin 4 => if i.val == 3 then cw else cs i) =
        (fun i : Fin 4 => if i.val == 3 then cw else ![cs 0, cs 1, cs 2, 0] i) := by
      intro cw; funext i; fin_cases i <;> rfl
    have hm1 : maskAdj (adjMask (fun i j => adj (vs1 i) (vs1 j))) =
        fun i j => adj (vs1 i) (vs1 j) :=
      maskAdj_adjMask _ (fun i j => hsym (vs1 i) (vs1 j)) (fun i => hirr (vs1 i))
    have hm2 : maskAdj (adjMask (fun i j => adj (vs2 i) (vs2 j))) =
        fun i j => adj (vs2 i) (vs2 j) :=
      maskAdj_adjMask _ (fun i j => hsym (vs2 i) (vs2 j)) (fun i => hirr (vs2 i))
    have hf1 : isForestMask (adjMask (fun i j => adj (vs1 i) (vs1 j))) = true :=
      isForestMask_pullback adj hsym hC3 hC4 vs1 hinj1
    have hf2 : isForestMask (adjMask (fun i j => adj (vs2 i) (vs2 j))) = true :=
      isForestMask_pullback adj hsym hC3 hC4 vs2 hinj2
    have hres : restrict3 (adjMask (fun i j => adj (vs1 i) (vs1 j))) =
                restrict3 (adjMask (fun i j => adj (vs2 i) (vs2 j))) := by
      have hb1 := maskBit_adjMask (fun i j => adj (vs1 i) (vs1 j))
      have hb2 := maskBit_adjMask (fun i j => adj (vs2 i) (vs2 j))
      apply Fin.ext
      simp only [restrict3, hb1.1, hb1.2.1, hb1.2.2.2.1, hb2.1, hb2.2.1, hb2.2.2.2.1]
      rfl
    have h1 := marginal_forest (adjMask (fun i j => adj (vs1 i) (vs1 j))) (cs 0) (cs 1) (cs 2) hf1
    have h2 := marginal_forest (adjMask (fun i j => adj (vs2 i) (vs2 j))) (cs 0) (cs 1) (cs 2) hf2
    simp only [hm1] at h1
    simp only [hm2] at h2
    have hfold1 : ((List.finRange 3).foldl (fun (acc : Nat) (cw : Fin 3) =>
          acc + mu4 (fun i j => adj (vs1 i) (vs1 j)) (fun i => if i.val == 3 then cw else cs i)) 0) =
        nu3 (restrict3 (adjMask (fun i j => adj (vs1 i) (vs1 j)))) (cs 0) (cs 1) (cs 2) := by
      simpa only [hcs] using h1
    have hfold2 : ((List.finRange 3).foldl (fun (acc : Nat) (cw : Fin 3) =>
          acc + mu4 (fun i j => adj (vs2 i) (vs2 j)) (fun i => if i.val == 3 then cw else cs i)) 0) =
        nu3 (restrict3 (adjMask (fun i j => adj (vs2 i) (vs2 j)))) (cs 0) (cs 1) (cs 2) := by
      simpa only [hcs] using h2
    exact hfold1.trans (by rw [hres]; exact hfold2.symm)


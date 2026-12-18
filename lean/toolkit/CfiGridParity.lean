import Mathlib

/-!
# CFI Grid Parity Obstruction (70857e324a12)

Brick: CfiGridParity.edgeFlip_parity_contradiction.
Quoted source: og --hub pnp show 70857e324a12 (piece 2 of 2 of certified cut depth 2;
Cai-Fürer-Immerman 1992 non-isomorphism on square grids of side N = k + 2 ≥ 3).

DMP IM frame:
- COUNT: ZMod 2 parity sum ∑ g, ∑ h ∈ nb g, toZ2 (q g h) over all directed edges of the N×N grid
  (with N = k + 2 ≥ 3), evaluated in two ways:
  1. Grouped by vertex g: each gadget's internal vertex 16*g + 0 has degree d_g ≥ 2 into
     gadget g's ports, so its image σ(16*g + 0) cannot be a port vertex (a port vertex has
     at most one bridge edge into any other gadget, and none into its own) and must be an
     internal vertex 16*(p g) + s' of gadget p g, forcing q g h = mG d_{p g} s' (pos ...)
     for all h ∈ nb g, whose ZMod 2 sum over h ∈ nb g is 0.
  2. Grouped by unordered edges {g, h} (g < h): each undirected edge contributes
     toZ2 (q g h) + toZ2 (q h g), which by bridge-edge adjacency in E N true equals 1
     iff {p g, p h} = {0, 1} and 0 otherwise. Since p is a grid automorphism on Fin (N*N)
     and 1 ∈ nb N 0, there is a unique unordered edge {a, b} with {p a, p b} = {0, 1},
     making the total sum 1 ≠ 0 in ZMod 2.
- WHY-LINKS:
  1. edgeFlip_parity_contradiction (reusable brick): on any finite symmetric irreflexive
     graph, a ZMod 2 directed-edge labelling with zero row-sums cannot have a unique
     undirected edge {a, b} with f a b + f b a = 1.
  2. nb properties for N ≥ 3: strictly sorted (Pairwise (· < ·)), symmetric, irreflexive,
     2 ≤ (nb N g).length ≤ 4, and 1 ∈ nb N 0.
  3. sum_toZ2_mG: ∑ j ∈ Finset.range d, toZ2 (mG d s j) = 0 for 1 ≤ d.
  4. Port/internal decoding via / 16 and % 16 on E N o establishes Step A (vertex parity)
     and Step B (edge twist).
- TICKS: finite sums over Fin (N * N) and Finset.range d; no brute-force search.
- BREAK: requires 1 ≤ k (so N ≥ 3, ensuring 1 ∈ nb N 0 and d_g ≥ 2 everywhere) and a
  single twisted edge (0, 1) (an even number of twisted edges has total parity 0, breaking
  the contradiction as expected since double-twisted CFI on a connected graph is isomorphic).
-/

namespace CfiGridParity

open Finset

/-- Convert Bool to ZMod 2, sending xor (!=) to +. -/
def toZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

lemma toZ2_bne (a b : Bool) : toZ2 (a != b) = toZ2 a + toZ2 b := by
  cases a <;> cases b <;> decide

lemma toZ2_false : toZ2 false = 0 := rfl

lemma toZ2_true : toZ2 true = 1 := rfl

/-- Reusable DMP brick: on a finite symmetric irreflexive graph, if every vertex has
zero ZMod 2 sum of outgoing edge labels f g h, then there cannot exist a unique
undirected edge {a, b} where f g h + f h g = 1 (with 0 on all other edges). -/
theorem edgeFlip_parity_contradiction {M : ℕ}
    (adj : Fin M → Fin M → Prop) [DecidableRel adj]
    (hadj_symm : ∀ g h, adj g h → adj h g)
    (hadj_irrefl : ∀ g, ¬ adj g g)
    (f : Fin M → Fin M → ZMod 2)
    (hrow : ∀ g : Fin M, ∑ h ∈ univ.filter (adj g), f g h = 0)
    (a b : Fin M) (hab : adj a b)
    (hedge : ∀ g h : Fin M, adj g h →
      f g h + f h g = if (g = a ∧ h = b) ∨ (g = b ∧ h = a) then 1 else 0) :
    False := by
  let E_all : Finset (Fin M × Fin M) := univ.filter (fun p => adj p.1 p.2)
  let E_lt : Finset (Fin M × Fin M) := univ.filter (fun p => adj p.1 p.2 ∧ p.1 < p.2)
  let E_gt : Finset (Fin M × Fin M) := univ.filter (fun p => adj p.1 p.2 ∧ p.2 < p.1)
  have hdisj : Disjoint E_lt E_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [E_lt, E_gt, mem_filter, mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2
  have hunion : E_lt ∪ E_gt = E_all := by
    ext p
    simp only [E_lt, E_gt, E_all, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      have hne : p.1 ≠ p.2 := fun heq => hadj_irrefl p.1 (heq ▸ h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hswap : ∑ p ∈ E_gt, f p.1 p.2 = ∑ p ∈ E_lt, f p.2 p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [E_gt, E_lt, mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨hadj_symm p.1 p.2 hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [E_gt, E_lt, mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨hadj_symm q.1 q.2 hq.1, hq.2⟩
    · intro p _; rfl
  have hsum_all_zero : ∑ p ∈ E_all, f p.1 p.2 = 0 := by
    have hprod : ∑ p ∈ E_all, f p.1 p.2 =
        ∑ g : Fin M, ∑ h ∈ univ.filter (adj g), f g h := by
      calc ∑ p ∈ E_all, f p.1 p.2
          = ∑ p : Fin M × Fin M, if adj p.1 p.2 then f p.1 p.2 else 0 := by
              rw [Finset.sum_filter]
        _ = ∑ g : Fin M, ∑ h : Fin M, if adj g h then f g h else 0 := by
              rw [Fintype.sum_prod_type]
        _ = ∑ g : Fin M, ∑ h ∈ univ.filter (adj g), f g h := by
              congr 1; ext g; rw [Finset.sum_filter]
    rw [hprod]
    exact Finset.sum_eq_zero (fun g _ => hrow g)
  have hsum_lt_zero : ∑ p ∈ E_lt, (f p.1 p.2 + f p.2 p.1) = 0 := by
    rw [Finset.sum_add_distrib, ← hswap, ← Finset.sum_union hdisj, hunion, hsum_all_zero]
  have hab_ne : a ≠ b := fun heq => hadj_irrefl a (heq ▸ hab)
  let e0 : Fin M × Fin M := if a < b then (a, b) else (b, a)
  have he0_mem : e0 ∈ E_lt := by
    simp only [E_lt, mem_filter, mem_univ, true_and, e0]
    split_ifs with hlt
    · exact ⟨hab, hlt⟩
    · exact ⟨hadj_symm a b hab, lt_of_le_of_ne (not_lt.mp hlt) hab_ne.symm⟩
  have hsum_lt_one : ∑ p ∈ E_lt, (f p.1 p.2 + f p.2 p.1) = 1 := by
    rw [Finset.sum_eq_single e0]
    · have hp := he0_mem
      simp only [E_lt, mem_filter, mem_univ, true_and] at hp
      rw [hedge e0.1 e0.2 hp.1]
      have : (e0.1 = a ∧ e0.2 = b) ∨ (e0.1 = b ∧ e0.2 = a) := by
        simp only [e0]; split_ifs <;> simp
      simp [this]
    · intro p hp hne
      simp only [E_lt, mem_filter, mem_univ, true_and] at hp
      rw [hedge p.1 p.2 hp.1]
      have hnot : ¬ ((p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · apply hne; simp [e0, hp.2]
        · apply hne; simp [e0, not_lt.mpr (le_of_lt hp.2)]
      simp [hnot]
    · intro hnot; exact absurd he0_mem hnot
  rw [hsum_lt_one] at hsum_lt_zero
  exact one_ne_zero hsum_lt_zero

-- Local copies of the statement's definitions (definitionally equal to the let bindings).
def nb (N g : ℕ) : List ℕ :=
  (if N ≤ g then [g - N] else []) ++
  (if 1 ≤ g % N then [g - 1] else []) ++
  (if g % N + 2 ≤ N then [g + 1] else []) ++
  (if g + N + 1 ≤ N * N then [g + N] else [])

def par (s d : ℕ) : Bool :=
  (List.range d).foldl (fun b j => b != s.testBit j) false

def mG (d s j : ℕ) : Bool :=
  if j + 2 ≤ d then s.testBit j else par s (d - 1)

def pos (l : List ℕ) (h : ℕ) : ℕ :=
  (l.filter (· + 1 ≤ h)).length

def E_int (N : ℕ) : List (ℕ × ℕ) :=
  (List.range (N * N)).flatMap fun g =>
    (List.range (2 ^ ((nb N g).length - 1))).flatMap fun s =>
      (List.range (nb N g).length).map fun j =>
        (16 * g + s, 16 * g + 8 + 2 * j + (if mG (nb N g).length s j then 1 else 0))

def E_br (N : ℕ) (o : Bool) : List (ℕ × ℕ) :=
  (List.range (N * N)).flatMap fun g =>
    ((nb N g).filter (g + 1 ≤ ·)).flatMap fun h =>
      (List.range 2).map fun i =>
        (16 * g + 8 + 2 * pos (nb N g) h + i,
         16 * h + 8 + 2 * pos (nb N h) g + (if o && g == 0 && h == 1 then 1 - i else i))

def E (N : ℕ) (o : Bool) : List (ℕ × ℕ) := E_int N ++ E_br N o

-- Properties of nb.
lemma mem_nb_iff (N g h : ℕ) :
    h ∈ nb N g ↔
      (N ≤ g ∧ h = g - N) ∨
      (1 ≤ g % N ∧ h = g - 1) ∨
      (g % N + 2 ≤ N ∧ h = g + 1) ∨
      (g + N + 1 ≤ N * N ∧ h = g + N) := by
  unfold nb
  simp only [List.mem_append]
  split_ifs <;> simp <;> omega

lemma nb_lt {N g h : ℕ} (hg : g < N * N) (hh : h ∈ nb N g) : h < N * N := by
  rw [mem_nb_iff] at hh
  rcases hh with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · omega
  · omega
  · have hpos : 0 < N := by omega
    have hq : g / N < N := Nat.div_lt_of_lt_mul hg
    have hdiv : N * (g / N) + g % N = g := Nat.div_add_mod g N
    nlinarith
  · omega

lemma nb_ne {N g h : ℕ} (hN : 3 ≤ N) (hh : h ∈ nb N g) : h ≠ g := by
  rw [mem_nb_iff] at hh
  rcases hh with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · omega
  · have : 1 ≤ g := le_trans h1 (Nat.mod_le g N)
    omega
  · omega
  · omega

lemma nb_symm {N g h : ℕ} (hN : 3 ≤ N) (hg : g < N * N) (hh : h ∈ nb N g) : g ∈ nb N h := by
  rw [mem_nb_iff] at hh ⊢
  rcases hh with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · right; right; right; omega
  · right; right; left
    have hg1 : 1 ≤ g := le_trans h1 (Nat.mod_le g N)
    have hmod : (g - 1) % N = g % N - 1 := by
      have hdiv : g = N * (g / N) + g % N := (Nat.div_add_mod g N).symm
      have hlt : g % N - 1 < N := by have := Nat.mod_lt g (by omega : 0 < N); omega
      have hsub : g - 1 = N * (g / N) + (g % N - 1) := by omega
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hlt : g % N < N := Nat.mod_lt g (by omega)
    omega
  · right; left
    have hmod : (g + 1) % N = g % N + 1 := by
      have hdiv : g = N * (g / N) + g % N := (Nat.div_add_mod g N).symm
      have hadd : g + 1 = N * (g / N) + (g % N + 1) := by omega
      rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · left; omega

lemma nb_length_ge_two {N g : ℕ} (hN : 3 ≤ N) (_hg : g < N * N) : 2 ≤ (nb N g).length := by
  unfold nb
  simp only [List.length_append]
  have h1 : (if N ≤ g then [g - N] else []).length + (if g + N + 1 ≤ N * N then [g + N] else []).length ≥ 1 := by
    by_cases h : N ≤ g
    · simp [h]
    · have : g + N + 1 ≤ N * N := by nlinarith
      simp [h, this]
  have h2 : (if 1 ≤ g % N then [g - 1] else []).length + (if g % N + 2 ≤ N then [g + 1] else []).length ≥ 1 := by
    by_cases h : 1 ≤ g % N
    · simp [h]
    · have : g % N + 2 ≤ N := by omega
      simp [h, this]
  omega

lemma nb_length_le_four (N g : ℕ) : (nb N g).length ≤ 4 := by
  unfold nb
  simp only [List.length_append]
  split_ifs <;> simp

lemma nb_pairwise_lt {N g : ℕ} (hN : 3 ≤ N) : (nb N g).Pairwise (· < ·) := by
  unfold nb
  split_ifs <;> simp <;> omega

lemma nb_nodup {N g : ℕ} (hN : 3 ≤ N) : (nb N g).Nodup :=
  (nb_pairwise_lt hN).imp (fun h => ne_of_lt h)

lemma one_mem_nb_zero {N : ℕ} (hN : 3 ≤ N) : 1 ∈ nb N 0 := by
  rw [mem_nb_iff]
  right; right; left
  simp; omega

-- Properties of pos on strictly sorted lists.
lemma filter_lt_eq_nil_of_forall_gt {t : List ℕ} {a : ℕ} (h : ∀ x ∈ t, a < x) :
    t.filter (· + 1 ≤ a) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  simp only [decide_eq_true_eq]
  have := h x hx
  omega

lemma pos_lt_length {l : List ℕ} {h : ℕ} (hl : l.Pairwise (· < ·)) (hh : h ∈ l) :
    pos l h < l.length := by
  unfold pos
  induction l with
  | nil => cases hh
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rw [List.filter_cons]
    rcases List.mem_cons.mp hh with rfl | ht
    · have hnot : decide (h + 1 ≤ h) = false := by simp
      rw [hnot, filter_lt_eq_nil_of_forall_gt hl.1]
      simp
    · have hlt : a < h := hl.1 h ht
      have hsub := ih hl.2 ht
      have hyes : decide (a + 1 ≤ h) = true := by simp; omega
      rw [hyes]
      simp only [↓reduceIte, List.length_cons]
      omega

lemma pos_inj_on {l : List ℕ} (hl : l.Pairwise (· < ·)) {h₁ h₂ : ℕ}
    (hh₁ : h₁ ∈ l) (hh₂ : h₂ ∈ l) (heq : pos l h₁ = pos l h₂) : h₁ = h₂ := by
  unfold pos at heq
  induction l with
  | nil => cases hh₁
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rw [List.filter_cons, List.filter_cons] at heq
    rcases List.mem_cons.mp hh₁ with rfl | ht₁ <;>
    rcases List.mem_cons.mp hh₂ with rfl | ht₂
    · rfl
    · have hlt : h₁ < h₂ := hl.1 h₂ ht₂
      have h1 : decide (h₁ + 1 ≤ h₁) = false := by simp
      have h2 : decide (h₁ + 1 ≤ h₂) = true := by simp; omega
      rw [h1, h2, filter_lt_eq_nil_of_forall_gt hl.1] at heq
      simp at heq
    · have hlt : h₂ < h₁ := hl.1 h₁ ht₁
      have h1 : decide (h₂ + 1 ≤ h₁) = true := by simp; omega
      have h2 : decide (h₂ + 1 ≤ h₂) = false := by simp
      rw [h1, h2, filter_lt_eq_nil_of_forall_gt hl.1] at heq
      simp at heq
    · have hlt₁ : a < h₁ := hl.1 h₁ ht₁
      have hlt₂ : a < h₂ := hl.1 h₂ ht₂
      have h1 : decide (a + 1 ≤ h₁) = true := by simp; omega
      have h2 : decide (a + 1 ≤ h₂) = true := by simp; omega
      rw [h1, h2] at heq
      simp only [↓reduceIte, List.length_cons, Nat.add_right_cancel_iff] at heq
      exact ih hl.2 ht₁ ht₂ heq

-- Properties of par and mG.
lemma toZ2_par (s d : ℕ) : toZ2 (par s d) = ∑ j ∈ Finset.range d, toZ2 (s.testBit j) := by
  unfold par
  induction d with
  | zero => simp [toZ2_false]
  | succ d ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toZ2_bne, ih, Finset.sum_range_succ]

lemma sum_toZ2_mG (d s : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range d, toZ2 (mG d s j) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Finset.sum_range_succ]
  have h1 : ∑ j ∈ Finset.range m, toZ2 (mG (m + 1) s j) =
      ∑ j ∈ Finset.range m, toZ2 (s.testBit j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    unfold mG
    simp [show j + 2 ≤ m + 1 by omega]
  have h2 : toZ2 (mG (m + 1) s m) = ∑ j ∈ Finset.range m, toZ2 (s.testBit j) := by
    unfold mG
    simp [show ¬ (m + 2 ≤ m + 1) by omega, toZ2_par]
  rw [h1, h2]
  exact CharTwo.add_self_eq_zero _

lemma par_zero (d : ℕ) : par 0 d = false := by
  unfold par
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp

lemma mG_zero (d j : ℕ) : mG d 0 j = false := by
  unfold mG
  split_ifs
  · simp
  · exact par_zero _

-- Decoding edge membership in E_int and E_br.
lemma mem_E_int_iff {N a b : ℕ} :
    (a, b) ∈ E_int N ↔
      ∃ g < N * N, ∃ s < 2 ^ ((nb N g).length - 1), ∃ j < (nb N g).length,
        a = 16 * g + s ∧ b = 16 * g + 8 + 2 * j + (if mG (nb N g).length s j then 1 else 0) := by
  unfold E_int
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨g, hg, s, hs, j, hj, ha, hb⟩
    exact ⟨g, hg, s, hs, j, hj, ha.symm, hb.symm⟩
  · rintro ⟨g, hg, s, hs, j, hj, ha, hb⟩
    exact ⟨g, hg, s, hs, j, hj, ha.symm, hb.symm⟩

lemma mem_E_br_iff {N : ℕ} {o : Bool} {a b : ℕ} :
    (a, b) ∈ E_br N o ↔
      ∃ g < N * N, ∃ h ∈ nb N g, g + 1 ≤ h ∧ ∃ i < 2,
        a = 16 * g + 8 + 2 * pos (nb N g) h + i ∧
        b = 16 * h + 8 + 2 * pos (nb N h) g + (if o && g == 0 && h == 1 then 1 - i else i) := by
  unfold E_br
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨g, hg, h, ⟨hh, hgh⟩, i, hi, ha, hb⟩
    exact ⟨g, hg, h, hh, hgh, i, hi, ha.symm, hb.symm⟩
  · rintro ⟨g, hg, h, hh, hgh, i, hi, ha, hb⟩
    exact ⟨g, hg, h, ⟨hh, hgh⟩, i, hi, ha.symm, hb.symm⟩

lemma E_int_left_mod {N a b : ℕ} (h : (a, b) ∈ E_int N) : a % 16 < 8 := by
  rw [mem_E_int_iff] at h
  rcases h with ⟨g, _, s, hs, _, _, rfl, _⟩
  have hle : (nb N g).length ≤ 4 := nb_length_le_four N g
  have hs8 : s < 8 := lt_of_lt_of_le hs (show 2 ^ ((nb N g).length - 1) ≤ 2 ^ 3 from Nat.pow_le_pow_right (by omega) (by omega))
  omega

lemma E_int_right_mod {N a b : ℕ} (h : (a, b) ∈ E_int N) : 8 ≤ b % 16 := by
  rw [mem_E_int_iff] at h
  rcases h with ⟨g, _, s, _, j, hj, _, rfl⟩
  have hle : (nb N g).length ≤ 4 := nb_length_le_four N g
  have hbit : (if mG (nb N g).length s j then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

lemma E_br_mods {N : ℕ} {o : Bool} {a b : ℕ} (hN : 3 ≤ N) (h : (a, b) ∈ E_br N o) :
    8 ≤ a % 16 ∧ 8 ≤ b % 16 := by
  rw [mem_E_br_iff] at h
  rcases h with ⟨g, hg, h', hh', _, i, hi, rfl, rfl⟩
  have hp1 : pos (nb N g) h' < 4 :=
    lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) hh') (nb_length_le_four N g)
  have hh'_symm : g ∈ nb N h' := nb_symm hN hg hh'
  have hp2 : pos (nb N h') g < 4 :=
    lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) hh'_symm) (nb_length_le_four N h')
  constructor
  · omega
  · split_ifs <;> omega

/-- If two port vertices of distinct gadgets g and h (with h ∈ nb N g) are adjacent in
E N true, then their bit indices i₁, i₂ < 2 satisfy the twist relation. -/
lemma bridge_edge_bits {N : ℕ} (hN : 3 ≤ N) {g h i₁ i₂ : ℕ}
    (hg : g < N * N) (hh : h ∈ nb N g) (hi₁ : i₁ < 2) (hi₂ : i₂ < 2)
    (hadj : (16 * g + 8 + 2 * pos (nb N g) h + i₁, 16 * h + 8 + 2 * pos (nb N h) g + i₂) ∈ E N true ∨
            (16 * h + 8 + 2 * pos (nb N h) g + i₂, 16 * g + 8 + 2 * pos (nb N g) h + i₁) ∈ E N true) :
    i₂ = if (g = 0 ∧ h = 1) ∨ (g = 1 ∧ h = 0) then 1 - i₁ else i₁ := by
  have hp1 : pos (nb N g) h < 4 :=
    lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) hh) (nb_length_le_four N g)
  have hsymm : g ∈ nb N h := nb_symm hN hg hh
  have hp2 : pos (nb N h) g < 4 :=
    lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) hsymm) (nb_length_le_four N h)
  have hmod1 : 8 ≤ (16 * g + 8 + 2 * pos (nb N g) h + i₁) % 16 := by omega
  have hmod2 : 8 ≤ (16 * h + 8 + 2 * pos (nb N h) g + i₂) % 16 := by omega
  rcases hadj with hdir | hrev
  · rw [E, List.mem_append] at hdir
    rcases hdir with hint | hbr
    · exfalso; have := E_int_left_mod hint; omega
    · rw [mem_E_br_iff] at hbr
      rcases hbr with ⟨g', hg', h', hh', hlt', i', hi', ha, hb⟩
      have hp1' : pos (nb N g') h' < 4 :=
        lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) hh') (nb_length_le_four N g')
      have hp2' : pos (nb N h') g' < 4 :=
        lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) (nb_symm hN hg' hh')) (nb_length_le_four N h')
      have hgg : g = g' := by omega
      have hhh : h = h' := by
        split_ifs at hb <;> omega
      subst hgg; subst hhh
      have hii : i₁ = i' := by omega
      subst hii
      by_cases h01 : g = 0 ∧ h = 1
      · rcases h01 with ⟨rfl, rfl⟩
        simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte, true_and, true_or] at hb ⊢
        omega
      · have h10 : ¬ (g = 1 ∧ h = 0) := by omega
        have hcond : (true && (g == 0) && (h == 1)) = false := by
          simp only [Bool.true_and, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases hg0 : g = 0
          · right; intro hh1; exact h01 ⟨hg0, hh1⟩
          · left; exact hg0
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, h01, h10, or_self] at hb ⊢
        omega
  · rw [E, List.mem_append] at hrev
    rcases hrev with hint | hbr
    · exfalso; have := E_int_left_mod hint; omega
    · rw [mem_E_br_iff] at hbr
      rcases hbr with ⟨g', hg', h', hh', hlt', i', hi', ha, hb⟩
      have hp1' : pos (nb N g') h' < 4 :=
        lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) hh') (nb_length_le_four N g')
      have hp2' : pos (nb N h') g' < 4 :=
        lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) (nb_symm hN hg' hh')) (nb_length_le_four N h')
      have hgg : h = g' := by omega
      have hhh : g = h' := by
        split_ifs at hb <;> omega
      subst hgg; subst hhh
      have hii : i₂ = i' := by omega
      subst hii
      by_cases h10 : h = 0 ∧ g = 1
      · rcases h10 with ⟨rfl, rfl⟩
        simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte, true_and, or_true] at hb ⊢
        omega
      · have h01 : ¬ (g = 0 ∧ h = 1) := by omega
        have hcond : (true && (h == 0) && (g == 1)) = false := by
          simp only [Bool.true_and, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases hh0 : h = 0
          · right; intro hg1; exact h10 ⟨hh0, hg1⟩
          · left; exact hh0
        have h10' : ¬ (g = 1 ∧ h = 0) := fun ⟨a, b⟩ => h10 ⟨b, a⟩
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, h01, h10', or_self] at hb ⊢
        omega

/-- A vertex w adjacent in E N true to two distinct port vertices of the same gadget pg
must be an internal vertex of gadget pg (w % 16 < 8). -/
lemma common_neighbor_of_two_ports_is_internal {N pg w v₁ v₂ : ℕ} (hN : 3 ≤ N)
    (_hpg : pg < N * N)
    (hv₁_div : v₁ / 16 = pg) (hv₁_mod : 8 ≤ v₁ % 16)
    (hv₂_div : v₂ / 16 = pg) (hv₂_mod : 8 ≤ v₂ % 16)
    (hne : v₁ ≠ v₂)
    (h1 : (w, v₁) ∈ E N true ∨ (v₁, w) ∈ E N true)
    (h2 : (w, v₂) ∈ E N true ∨ (v₂, w) ∈ E N true) :
    w % 16 < 8 := by
  by_contra hw_lt
  have hw_ge : 8 ≤ w % 16 := not_lt.mp hw_lt
  have to_br : ∀ v, 8 ≤ v % 16 → ((w, v) ∈ E N true ∨ (v, w) ∈ E N true) →
      (w, v) ∈ E_br N true ∨ (v, w) ∈ E_br N true := by
    intro v hv hed
    rcases hed with ha | hb
    · rw [E, List.mem_append] at ha
      rcases ha with hint | hbr
      · exfalso; have := E_int_left_mod hint; omega
      · exact Or.inl hbr
    · rw [E, List.mem_append] at hb
      rcases hb with hint | hbr
      · exfalso; have := E_int_left_mod hint; omega
      · exact Or.inr hbr
  have hb1 := to_br v₁ hv₁_mod h1
  have hb2 := to_br v₂ hv₂_mod h2
  have uniq_br : ∀ v, v / 16 = pg → ((w, v) ∈ E_br N true ∨ (v, w) ∈ E_br N true) →
      ∃ g' h' i', g' < N * N ∧ h' ∈ nb N g' ∧ i' < 2 ∧
        w = 16 * g' + 8 + 2 * pos (nb N g') h' + i' ∧
        v = 16 * h' + 8 + 2 * pos (nb N h') g' + (if (g' = 0 ∧ h' = 1) ∨ (g' = 1 ∧ h' = 0) then 1 - i' else i') := by
    intro v _ hbr
    rcases hbr with ha | hb
    · rw [mem_E_br_iff] at ha
      rcases ha with ⟨g', hg', h', hh', hlt', i', hi', rfl, rfl⟩
      refine ⟨g', h', i', hg', hh', hi', rfl, ?_⟩
      congr 1
      by_cases h01 : g' = 0 ∧ h' = 1
      · rcases h01 with ⟨rfl, rfl⟩; simp
      · have h10 : ¬ (g' = 1 ∧ h' = 0) := by omega
        simp [h01, h10]
    · rw [mem_E_br_iff] at hb
      rcases hb with ⟨g', hg', h', hh', hlt', i', hi', rfl, rfl⟩
      have hsymm : g' ∈ nb N h' := nb_symm hN hg' hh'
      have hh'_lt : h' < N * N := nb_lt hg' hh'
      let i'' := if (true && (g' == 0) && (h' == 1)) then 1 - i' else i'
      have hi'' : i'' < 2 := by dsimp [i'']; split_ifs <;> omega
      refine ⟨h', g', i'', hh'_lt, hsymm, hi'', rfl, ?_⟩
      congr 1
      dsimp [i'']
      by_cases h01 : g' = 0 ∧ h' = 1
      · rcases h01 with ⟨rfl, rfl⟩; simp; omega
      · have h10 : ¬ (h' = 0 ∧ g' = 1) := by omega
        have h01' : ¬ (h' = 1 ∧ g' = 0) := fun ⟨a, b⟩ => h01 ⟨b, a⟩
        simp [h01, h10, h01']
  rcases uniq_br v₁ hv₁_div hb1 with ⟨g₁, h₁, i₁, hg₁, hh₁, hi₁, hw1, hv1⟩
  rcases uniq_br v₂ hv₂_div hb2 with ⟨g₂, h₂, i₂, hg₂, hh₂, hi₂, hw2, hv2⟩
  have hp1 : pos (nb N g₁) h₁ < 4 :=
    lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) hh₁) (nb_length_le_four N g₁)
  have hp2 : pos (nb N g₂) h₂ < 4 :=
    lt_of_lt_of_le (pos_lt_length (nb_pairwise_lt hN) hh₂) (nb_length_le_four N g₂)
  have hweq : 16 * g₁ + 8 + 2 * pos (nb N g₁) h₁ + i₁ = 16 * g₂ + 8 + 2 * pos (nb N g₂) h₂ + i₂ :=
    hw1.symm.trans hw2
  have hgg : g₁ = g₂ := by omega
  subst hgg
  have hpos_eq : pos (nb N g₁) h₁ = pos (nb N g₁) h₂ := by omega
  have hhh : h₁ = h₂ := pos_inj_on (nb_pairwise_lt hN) hh₁ hh₂ hpos_eq
  subst hhh
  have hii : i₁ = i₂ := by omega
  subst hii
  exact hne (hv1.trans hv2.symm)

end CfiGridParity

theorem t_70857e324a12 :
    let nb := fun (N g : ℕ) ↦ (if N ≤ g then [g - N] else []) ++ (if 1 ≤ g % N then [g - 1] else []) ++ (if g % N + 2 ≤ N then [g + 1] else []) ++ (if g + N + 1 ≤ N * N then [g + N] else []); let par := fun (s d : ℕ) ↦ (List.range d).foldl (fun b j ↦ b != s.testBit j) false; let mG := fun (d s j : ℕ) ↦ if j + 2 ≤ d then s.testBit j else par s (d - 1); let pos := fun (l : List ℕ) (h : ℕ) ↦ (l.filter (· + 1 ≤ h)).length; let E := fun (N : ℕ) (o : Bool) ↦ ((List.range (N * N)).flatMap fun g ↦ (List.range (2 ^ ((nb N g).length - 1))).flatMap fun s ↦ (List.range (nb N g).length).map fun j ↦ (16 * g + s, 16 * g + 8 + 2 * j + (if mG (nb N g).length s j then 1 else 0))) ++ ((List.range (N * N)).flatMap fun g ↦ ((nb N g).filter (g + 1 ≤ ·)).flatMap fun h ↦ (List.range 2).map fun i ↦ (16 * g + 8 + 2 * pos (nb N g) h + i, 16 * h + 8 + 2 * pos (nb N h) g + (if o && g == 0 && h == 1 then 1 - i else i))); ∀ k : ℕ, 1 ≤ k → ∀ σ : Equiv.Perm (Fin (16 * (k+2) * (k+2))), (∀ u v : Fin (16 * (k+2) * (k+2)), (u.val ≠ v.val ∧ ((u.val, v.val) ∈ E (k+2) false ∨ (v.val, u.val) ∈ E (k+2) false)) ↔ ((σ u).val ≠ (σ v).val ∧ (((σ u).val, (σ v).val) ∈ E (k+2) true ∨ ((σ v).val, (σ u).val) ∈ E (k+2) true))) → ∀ p : ℕ → ℕ, ∀ q : ℕ → ℕ → Bool, (∀ g, g < (k+2) * (k+2) → p g < (k+2) * (k+2) ∧ (nb (k+2) (p g)).length = (nb (k+2) g).length ∧ ∀ h ∈ nb (k+2) g, p h ∈ nb (k+2) (p g)) ∧ (∀ g g', g < (k+2) * (k+2) → g' < (k+2) * (k+2) → p g = p g' → g = g') ∧ (∀ u : Fin (16 * (k+2) * (k+2)), ∀ g h i : ℕ, g < (k+2) * (k+2) → h ∈ nb (k+2) g → i < 2 → u.val = 16 * g + 8 + 2 * pos (nb (k+2) g) h + i → (σ u).val = 16 * p g + 8 + 2 * pos (nb (k+2) (p g)) (p h) + (if q g h then 1 - i else i)) → False := by
  intro nb par mG pos E k hk σ hσ p q ⟨hp, hp_inj, hq⟩
  let N := k + 2
  have hN : 3 ≤ N := by omega
  have hM : 16 * (k + 2) * (k + 2) = 16 * (N * N) := by ring
  change ∀ u v : Fin (16 * (k + 2) * (k + 2)),
    (u.val ≠ v.val ∧ ((u.val, v.val) ∈ CfiGridParity.E N false ∨
                      (v.val, u.val) ∈ CfiGridParity.E N false)) ↔
    ((σ u).val ≠ (σ v).val ∧ (((σ u).val, (σ v).val) ∈ CfiGridParity.E N true ∨
                              ((σ v).val, (σ u).val) ∈ CfiGridParity.E N true)) at hσ
  change ∀ g, g < N * N →
    p g < N * N ∧ (CfiGridParity.nb N (p g)).length = (CfiGridParity.nb N g).length ∧
      ∀ h ∈ CfiGridParity.nb N g, p h ∈ CfiGridParity.nb N (p g) at hp
  change ∀ g g', g < N * N → g' < N * N → p g = p g' → g = g' at hp_inj
  change ∀ u : Fin (16 * (k + 2) * (k + 2)), ∀ g h i : ℕ,
    g < N * N → h ∈ CfiGridParity.nb N g → i < 2 →
    u.val = 16 * g + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N g) h + i →
    (σ u).val = 16 * p g + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N (p g)) (p h) +
      (if q g h then 1 - i else i) at hq
  have port_lt : ∀ g h i, g < N * N → h ∈ CfiGridParity.nb N g → i < 2 →
      16 * g + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N g) h + i < 16 * (k + 2) * (k + 2) := by
    intro g h i hg hh hi
    have hpos : CfiGridParity.pos (CfiGridParity.nb N g) h < 4 :=
      lt_of_lt_of_le (CfiGridParity.pos_lt_length (CfiGridParity.nb_pairwise_lt hN) hh)
        (CfiGridParity.nb_length_le_four N g)
    omega
  let adj : Fin (N * N) → Fin (N * N) → Prop := fun g h => h.val ∈ CfiGridParity.nb N g.val
  let _ : DecidableRel adj := fun g h => inferInstanceAs (Decidable (h.val ∈ CfiGridParity.nb N g.val))
  have hadj_symm : ∀ g h : Fin (N * N), adj g h → adj h g :=
    fun g h hh => CfiGridParity.nb_symm hN g.isLt hh
  have hadj_irrefl : ∀ g : Fin (N * N), ¬ adj g g :=
    fun g hg => CfiGridParity.nb_ne hN hg rfl
  have hrow : ∀ g : Fin (N * N),
      ∑ h ∈ Finset.univ.filter (adj g), CfiGridParity.toZ2 (q g.val h.val) = 0 := by
    intro g
    have hg : g.val < N * N := g.isLt
    have hu0_lt : 16 * g.val < 16 * (k + 2) * (k + 2) := by omega
    let u0 : Fin (16 * (k + 2) * (k + 2)) := ⟨16 * g.val, hu0_lt⟩
    have hadj_port : ∀ h (hh : h ∈ CfiGridParity.nb N g.val),
        let vh : Fin (16 * (k + 2) * (k + 2)) :=
          ⟨16 * g.val + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N g.val) h + 0,
            port_lt g.val h 0 hg hh (by omega)⟩
        (σ u0).val ≠ (σ vh).val ∧
        (((σ u0).val, (σ vh).val) ∈ CfiGridParity.E N true ∨
         ((σ vh).val, (σ u0).val) ∈ CfiGridParity.E N true) ∧
        (σ vh).val = 16 * p g.val + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h) +
          (if q g.val h then 1 else 0) := by
      intro h hh
      let vh : Fin (16 * (k + 2) * (k + 2)) :=
        ⟨16 * g.val + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N g.val) h + 0,
          port_lt g.val h 0 hg hh (by omega)⟩
      have hpos_lt : CfiGridParity.pos (CfiGridParity.nb N g.val) h < (CfiGridParity.nb N g.val).length :=
        CfiGridParity.pos_lt_length (CfiGridParity.nb_pairwise_lt hN) hh
      have hpos4 : CfiGridParity.pos (CfiGridParity.nb N g.val) h < 4 :=
        lt_of_lt_of_le hpos_lt (CfiGridParity.nb_length_le_four N g.val)
      have hmem_int : (u0.val, vh.val) ∈ CfiGridParity.E_int N := by
        rw [CfiGridParity.mem_E_int_iff]
        refine ⟨g.val, hg, 0, Nat.two_pow_pos _, CfiGridParity.pos (CfiGridParity.nb N g.val) h, hpos_lt,
          by simp [u0], ?_⟩
        simp [vh, CfiGridParity.mG_zero]
      have hne_uv : u0.val ≠ vh.val := by simp [u0, vh]; omega
      have hmem_E : (u0.val, vh.val) ∈ CfiGridParity.E N false :=
        List.mem_append_left _ hmem_int
      have hσ_adj := (hσ u0 vh).mp ⟨hne_uv, Or.inl hmem_E⟩
      have hσ_vh := hq vh g.val h 0 hg hh (by omega) rfl
      refine ⟨hσ_adj.1, hσ_adj.2, ?_⟩
      exact hσ_vh
    have hlen2 : 2 ≤ (CfiGridParity.nb N g.val).length := CfiGridParity.nb_length_ge_two hN hg
    have hnodup : (CfiGridParity.nb N g.val).Nodup := CfiGridParity.nb_nodup hN
    obtain ⟨h₁, h₂, rest, hnb_eq⟩ : ∃ h₁ h₂ rest, CfiGridParity.nb N g.val = h₁ :: h₂ :: rest := by
      cases hL : CfiGridParity.nb N g.val with
      | nil => simp [hL] at hlen2
      | cons a t =>
        cases t with
        | nil => simp [hL] at hlen2
        | cons b r => exact ⟨a, b, r, rfl⟩
    have hh₁ : h₁ ∈ CfiGridParity.nb N g.val := by rw [hnb_eq]; simp
    have hh₂ : h₂ ∈ CfiGridParity.nb N g.val := by rw [hnb_eq]; simp
    have hh₁₂ : h₁ ≠ h₂ := by
      rw [hnb_eq, List.nodup_cons] at hnodup
      intro heq; exact hnodup.1 (by simp [heq])
    have hp_g := hp g.val hg
    have hph₁ : p h₁ ∈ CfiGridParity.nb N (p g.val) := hp_g.2.2 h₁ hh₁
    have hph₂ : p h₂ ∈ CfiGridParity.nb N (p g.val) := hp_g.2.2 h₂ hh₂
    have hph₁₂ : p h₁ ≠ p h₂ := fun heq =>
      hh₁₂ (hp_inj h₁ h₂ (CfiGridParity.nb_lt hg hh₁) (CfiGridParity.nb_lt hg hh₂) heq)
    have hpos_ph₁ : CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h₁) < 4 :=
      lt_of_lt_of_le (CfiGridParity.pos_lt_length (CfiGridParity.nb_pairwise_lt hN) hph₁)
        (CfiGridParity.nb_length_le_four N (p g.val))
    have hpos_ph₂ : CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h₂) < 4 :=
      lt_of_lt_of_le (CfiGridParity.pos_lt_length (CfiGridParity.nb_pairwise_lt hN) hph₂)
        (CfiGridParity.nb_length_le_four N (p g.val))
    have hpos_ne : CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h₁) ≠
        CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h₂) :=
      fun heq => hph₁₂ (CfiGridParity.pos_inj_on (CfiGridParity.nb_pairwise_lt hN) hph₁ hph₂ heq)
    have ha1 := hadj_port h₁ hh₁
    have ha2 := hadj_port h₂ hh₂
    set v₁ := 16 * p g.val + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h₁) +
      (if q g.val h₁ then 1 else 0)
    set v₂ := 16 * p g.val + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h₂) +
      (if q g.val h₂ then 1 else 0)
    have hv₁_div : v₁ / 16 = p g.val := by dsimp [v₁]; split_ifs <;> omega
    have hv₁_mod : 8 ≤ v₁ % 16 := by dsimp [v₁]; split_ifs <;> omega
    have hv₂_div : v₂ / 16 = p g.val := by dsimp [v₂]; split_ifs <;> omega
    have hv₂_mod : 8 ≤ v₂ % 16 := by dsimp [v₂]; split_ifs <;> omega
    have hv₁₂_ne : v₁ ≠ v₂ := by dsimp [v₁, v₂]; split_ifs <;> omega
    have hw_mod : (σ u0).val % 16 < 8 :=
      CfiGridParity.common_neighbor_of_two_ports_is_internal hN hp_g.1
        hv₁_div hv₁_mod hv₂_div hv₂_mod hv₁₂_ne
        (by rw [← ha1.2.2]; exact ha1.2.1)
        (by rw [← ha2.2.2]; exact ha2.2.1)
    set s' := (σ u0).val % 16
    have hq_eq_mG : ∀ h ∈ CfiGridParity.nb N g.val,
        q g.val h = CfiGridParity.mG (CfiGridParity.nb N (p g.val)).length s'
          (CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h)) := by
      intro h hh
      have hah := hadj_port h hh
      have hph : p h ∈ CfiGridParity.nb N (p g.val) := hp_g.2.2 h hh
      have hpos_ph : CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h) < 4 :=
        lt_of_lt_of_le (CfiGridParity.pos_lt_length (CfiGridParity.nb_pairwise_lt hN) hph)
          (CfiGridParity.nb_length_le_four N (p g.val))
      have hed := hah.2.1
      rw [hah.2.2] at hed
      have hmem_int : ((σ u0).val, 16 * p g.val + 8 +
          2 * CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h) +
          (if q g.val h then 1 else 0)) ∈ CfiGridParity.E_int N := by
        rcases hed with hf | hr
        · rw [CfiGridParity.E, List.mem_append] at hf
          rcases hf with hint | hbr
          · exact hint
          · exfalso; have := (CfiGridParity.E_br_mods hN hbr).1; omega
        · rw [CfiGridParity.E, List.mem_append] at hr
          rcases hr with hint | hbr
          · exfalso; have := CfiGridParity.E_int_right_mod hint; omega
          · exfalso; have := (CfiGridParity.E_br_mods hN hbr).2; omega
      rw [CfiGridParity.mem_E_int_iff] at hmem_int
      rcases hmem_int with ⟨g', hg', s₀, hs₀, j₀, hj₀, hsu, hsv⟩
      have hle' : (CfiGridParity.nb N g').length ≤ 4 := CfiGridParity.nb_length_le_four N g'
      have hs₀8 : s₀ < 8 := lt_of_lt_of_le hs₀ (show 2 ^ ((CfiGridParity.nb N g').length - 1) ≤ 2 ^ 3 from Nat.pow_le_pow_right (by omega) (by omega))
      have hb1 : (if q g.val h then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hb2 : (if CfiGridParity.mG (CfiGridParity.nb N g').length s₀ j₀ then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      have hgg' : p g.val = g' := by omega
      subst hgg'
      have hss' : s' = s₀ := by dsimp [s']; rw [hsu]; omega
      subst hss'
      have hjj : CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h) = j₀ := by omega
      subst hjj
      have hbit : (if q g.val h then (1 : ℕ) else 0) =
          (if CfiGridParity.mG (CfiGridParity.nb N (p g.val)).length s'
              (CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h)) then 1 else 0) := by
        omega
      cases hq1 : q g.val h <;>
        cases hm1 : CfiGridParity.mG (CfiGridParity.nb N (p g.val)).length s'
          (CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h)) <;>
        simp [hq1, hm1] at hbit ⊢
    have hbij : ∑ h ∈ Finset.univ.filter (adj g), CfiGridParity.toZ2 (q g.val h.val) =
        ∑ j ∈ Finset.range (CfiGridParity.nb N (p g.val)).length,
          CfiGridParity.toZ2 (CfiGridParity.mG (CfiGridParity.nb N (p g.val)).length s' j) := by
      refine Finset.sum_bij (fun h _ => CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h.val))
        ?_ ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh
        rw [Finset.mem_range]
        exact CfiGridParity.pos_lt_length (CfiGridParity.nb_pairwise_lt hN) (hp_g.2.2 h.val hh.2)
      · intro h₁ hh₁ h₂ hh₂ heq
        rw [Finset.mem_filter] at hh₁ hh₂
        have hp_eq := CfiGridParity.pos_inj_on (CfiGridParity.nb_pairwise_lt hN)
          (hp_g.2.2 h₁.val hh₁.2) (hp_g.2.2 h₂.val hh₂.2) heq
        exact Fin.ext (hp_inj h₁.val h₂.val h₁.isLt h₂.isLt hp_eq)
      · intro j hj
        have hcard_dom : (Finset.univ.filter (adj g)).card = (CfiGridParity.nb N g.val).length := by
          have h1 : (Finset.univ.filter (adj g)).image Fin.val = (CfiGridParity.nb N g.val).toFinset := by
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_toFinset, adj]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx; exact ⟨⟨x, CfiGridParity.nb_lt hg hx⟩, hx, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, h1,
            List.toFinset_card_of_nodup (CfiGridParity.nb_nodup hN)]
        let img := (Finset.univ.filter (adj g)).image
          (fun h : Fin (N * N) => CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h.val))
        have hsub : img ⊆ Finset.range (CfiGridParity.nb N (p g.val)).length := by
          intro x hx
          rw [Finset.mem_image] at hx
          rcases hx with ⟨h, hh, rfl⟩
          rw [Finset.mem_filter] at hh
          rw [Finset.mem_range]
          exact CfiGridParity.pos_lt_length (CfiGridParity.nb_pairwise_lt hN) (hp_g.2.2 h.val hh.2)
        have hcard_img : img.card = (Finset.range (CfiGridParity.nb N (p g.val)).length).card := by
          rw [Finset.card_image_of_injOn]
          · rw [hcard_dom, Finset.card_range, hp_g.2.1]
          · intro h₁ hh₁ h₂ hh₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
            have hp_eq := CfiGridParity.pos_inj_on (CfiGridParity.nb_pairwise_lt hN)
              (hp_g.2.2 h₁.val hh₁) (hp_g.2.2 h₂.val hh₂) heq
            exact Fin.ext (hp_inj h₁.val h₂.val h₁.isLt h₂.isLt hp_eq)
        have himg_eq : img = Finset.range (CfiGridParity.nb N (p g.val)).length :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_img.symm)
        rw [← himg_eq, Finset.mem_image] at hj
        rcases hj with ⟨h, hh, rfl⟩
        exact ⟨h, hh, rfl⟩
      · intro h hh
        rw [Finset.mem_filter] at hh
        rw [hq_eq_mG h.val hh.2]
    rw [hbij]
    exact CfiGridParity.sum_toZ2_mG _ _ (by have := CfiGridParity.nb_length_ge_two hN hp_g.1; omega)
  let pFin : Fin (N * N) → Fin (N * N) := fun g => ⟨p g.val, (hp g.val g.isLt).1⟩
  have hpFin_inj : Function.Injective pFin := by
    intro g₁ g₂ heq
    exact Fin.ext (hp_inj g₁.val g₂.val g₁.isLt g₂.isLt (congrArg Fin.val heq))
  have hpFin_surj : Function.Surjective pFin := Finite.injective_iff_surjective.mp hpFin_inj
  have h0_lt : 0 < N * N := by nlinarith
  have h1_lt : 1 < N * N := by nlinarith
  obtain ⟨a, ha⟩ := hpFin_surj ⟨0, h0_lt⟩
  obtain ⟨b, hb⟩ := hpFin_surj ⟨1, h1_lt⟩
  have hpa : p a.val = 0 := congrArg Fin.val ha
  have hpb : p b.val = 1 := congrArg Fin.val hb
  have hab : adj a b := by
    have hcard_a : (Finset.univ.filter (adj a)).card = (CfiGridParity.nb N a.val).length := by
      have h1 : (Finset.univ.filter (adj a)).image Fin.val = (CfiGridParity.nb N a.val).toFinset := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, adj]
        exact ⟨fun ⟨y, hy, hx⟩ => hx ▸ hy, fun hx => ⟨⟨x, CfiGridParity.nb_lt a.isLt hx⟩, hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, h1,
        List.toFinset_card_of_nodup (CfiGridParity.nb_nodup hN)]
    have hcard_pa : (Finset.univ.filter (adj (pFin a))).card = (CfiGridParity.nb N (p a.val)).length := by
      have h1 : (Finset.univ.filter (adj (pFin a))).image Fin.val = (CfiGridParity.nb N (p a.val)).toFinset := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, adj, pFin]
        exact ⟨fun ⟨y, hy, hx⟩ => hx ▸ hy, fun hx => ⟨⟨x, CfiGridParity.nb_lt (hp a.val a.isLt).1 hx⟩, hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, h1,
        List.toFinset_card_of_nodup (CfiGridParity.nb_nodup hN)]
    have hsub : (Finset.univ.filter (adj a)).image pFin ⊆ Finset.univ.filter (adj (pFin a)) := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨h, hh, rfl⟩
      rw [Finset.mem_filter] at hh ⊢
      exact ⟨Finset.mem_univ _, (hp a.val a.isLt).2.2 h.val hh.2⟩
    have himg_eq : (Finset.univ.filter (adj a)).image pFin = Finset.univ.filter (adj (pFin a)) := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ hpFin_inj, hcard_a, hcard_pa, (hp a.val a.isLt).2.1]
    have hb_in : pFin b ∈ Finset.univ.filter (adj (pFin a)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change p b.val ∈ CfiGridParity.nb N (p a.val)
      rw [hpa, hpb]
      exact CfiGridParity.one_mem_nb_zero hN
    rw [← himg_eq, Finset.mem_image] at hb_in
    rcases hb_in with ⟨b', hb', hpb'⟩
    have hbb : b' = b := hpFin_inj hpb'
    rw [← hbb]
    exact (Finset.mem_filter.mp hb').2
  have hedge : ∀ g h : Fin (N * N), adj g h →
      CfiGridParity.toZ2 (q g.val h.val) + CfiGridParity.toZ2 (q h.val g.val) =
      if (g = a ∧ h = b) ∨ (g = b ∧ h = a) then 1 else 0 := by
    intro g h hgh
    have hhg : adj h g := hadj_symm g h hgh
    let u : Fin (16 * (k + 2) * (k + 2)) :=
      ⟨16 * g.val + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N g.val) h.val + 0,
        port_lt g.val h.val 0 g.isLt hgh (by omega)⟩
    let v : Fin (16 * (k + 2) * (k + 2)) :=
      ⟨16 * h.val + 8 + 2 * CfiGridParity.pos (CfiGridParity.nb N h.val) g.val + 0,
        port_lt h.val g.val 0 h.isLt hhg (by omega)⟩
    have hne_gh : g.val ≠ h.val := (CfiGridParity.nb_ne hN hgh).symm
    have hpos_gh : CfiGridParity.pos (CfiGridParity.nb N g.val) h.val < 4 :=
      lt_of_lt_of_le (CfiGridParity.pos_lt_length (CfiGridParity.nb_pairwise_lt hN) hgh)
        (CfiGridParity.nb_length_le_four N g.val)
    have hpos_hg : CfiGridParity.pos (CfiGridParity.nb N h.val) g.val < 4 :=
      lt_of_lt_of_le (CfiGridParity.pos_lt_length (CfiGridParity.nb_pairwise_lt hN) hhg)
        (CfiGridParity.nb_length_le_four N h.val)
    have hne_uv : u.val ≠ v.val := by simp [u, v]; omega
    have huv_E : (u.val, v.val) ∈ CfiGridParity.E N false ∨ (v.val, u.val) ∈ CfiGridParity.E N false := by
      rcases lt_or_gt_of_ne hne_gh with hlt | hgt
      · left
        refine List.mem_append_right _ ?_
        rw [CfiGridParity.mem_E_br_iff]
        exact ⟨g.val, g.isLt, h.val, hgh, by omega, 0, by omega, by simp [u], by simp [v]⟩
      · right
        refine List.mem_append_right _ ?_
        rw [CfiGridParity.mem_E_br_iff]
        exact ⟨h.val, h.isLt, g.val, hhg, by omega, 0, by omega, by simp [v], by simp [u]⟩
    have hσ_adj := ((hσ u v).mp ⟨hne_uv, huv_E⟩).2
    have hσu : (σ u).val = 16 * p g.val + 8 +
        2 * CfiGridParity.pos (CfiGridParity.nb N (p g.val)) (p h.val) +
        (if q g.val h.val then 1 else 0) := by
      simpa using hq u g.val h.val 0 g.isLt hgh (by omega) rfl
    have hσv : (σ v).val = 16 * p h.val + 8 +
        2 * CfiGridParity.pos (CfiGridParity.nb N (p h.val)) (p g.val) +
        (if q h.val g.val then 1 else 0) := by
      simpa using hq v h.val g.val 0 h.isLt hhg (by omega) rfl
    rw [hσu, hσv] at hσ_adj
    have hbits := CfiGridParity.bridge_edge_bits hN (hp g.val g.isLt).1
      ((hp g.val g.isLt).2.2 h.val hgh)
      (by split_ifs <;> omega) (by split_ifs <;> omega) hσ_adj
    have hiff : ((p g.val = 0 ∧ p h.val = 1) ∨ (p g.val = 1 ∧ p h.val = 0)) ↔
        ((g = a ∧ h = b) ∨ (g = b ∧ h = a)) := by
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨Fin.ext (hp_inj g.val a.val g.isLt a.isLt (h1.trans hpa.symm)),
                       Fin.ext (hp_inj h.val b.val h.isLt b.isLt (h2.trans hpb.symm))⟩
        · right; exact ⟨Fin.ext (hp_inj g.val b.val g.isLt b.isLt (h1.trans hpb.symm)),
                        Fin.ext (hp_inj h.val a.val h.isLt a.isLt (h2.trans hpa.symm))⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨hpa, hpb⟩
        · exact Or.inr ⟨hpb, hpa⟩
    by_cases hc : (g = a ∧ h = b) ∨ (g = b ∧ h = a)
    · have hc' := hiff.mpr hc
      simp only [hc', ↓reduceIte, hc] at hbits ⊢
      cases hq1 : q g.val h.val <;> cases hq2 : q h.val g.val <;>
        simp [hq1, hq2, CfiGridParity.toZ2] at hbits ⊢
    · have hc' : ¬ ((p g.val = 0 ∧ p h.val = 1) ∨ (p g.val = 1 ∧ p h.val = 0)) :=
        fun h' => hc (hiff.mp h')
      simp only [hc', ↓reduceIte, hc] at hbits ⊢
      cases hq1 : q g.val h.val <;> cases hq2 : q h.val g.val
      · simp [CfiGridParity.toZ2]
      · simp [hq1, hq2] at hbits
      · simp [hq1, hq2] at hbits
      · simp [CfiGridParity.toZ2]; decide
  exact CfiGridParity.edgeFlip_parity_contradiction adj hadj_symm hadj_irrefl
    (fun g h => CfiGridParity.toZ2 (q g.val h.val)) hrow a b hab hedge

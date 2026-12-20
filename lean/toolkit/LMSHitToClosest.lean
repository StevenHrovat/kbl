/-
Brick 2ln: LMSHitToClosest (hunt/2026-12-20-2036, Celestia). Created with AI assistance.

Targets hub pnp certified-cut row 87eb7a527d5a (piece 3 of 3 of a certified cut, depth 1,
blocked: DecidableWithin x3; Lokshtanov–Marx–Saurabh SODA 2011, "Slightly superexponential lower
bounds": ETH → NoAlg Closest), continuing Brick 2ll (LMSCliqueToHit.lean).

Uses the exact KKHit and Closest Hamming-distance definitions from 87eb7a527d5a (Mathlib only,
zero hub imports) and proves:
1. Thin-set k × k Hitting Set (IsThin) → Closest String over ℕ (L = k, d = k - 1):
   explicit polynomial-size reduction thinHitToClosestStrings emitting m * (k + 1) strings of
   length k using globally fresh per-(r, q, i) symbols ≥ k for empty rows.
2. Exact soundness & completeness (thinHitToClosest_iff): for every k ≥ 1 and every well-formed
   thin instance, (bits, k) ∈ KKHit ↔ ClosestRaw (thinHitToClosestStrings k bits) k (k - 1),
   proved via a pigeonhole argument over the k + 1 fresh-symbol copies.
3. Sharpness / break tests at k = 2: satisfiable thin instance, unsatisfiable thin instance
   (confirming unbounded ℕ cannot cheat past the k + 1 fresh-symbol copies), and a non-thin
   witness confirming why IsThin is needed for single-column row encoding.
-/
import Mathlib

namespace LMSHitToClosest

/-- The k × k Hitting Set language (verbatim from hub pnp row 87eb7a527d5a). -/
def KKHit : Set (List Bool × ℕ) :=
  {p | p.1.length % (p.2 * p.2) = 0 ∧
    ∃ s : Fin p.2 → Fin p.2, ∀ r : ℕ, r < p.1.length / (p.2 * p.2) →
      ∃ i : Fin p.2, p.1.getD (r * (p.2 * p.2) + (i : ℕ) * p.2 + (s i : ℕ)) false = true}

/-- Hamming distance on the first L positions (verbatim from Closest in 87eb7a527d5a). -/
def hammingDist (L : ℕ) (c s : List ℕ) : ℕ :=
  ((List.range L).filter (fun i => decide (c.getD i 0 ≠ s.getD i 0))).length

/-- Raw Closest String predicate over ℕ (unencoded core of Closest in 87eb7a527d5a). -/
def ClosestRaw (S : List (List ℕ)) (L d : ℕ) : Prop :=
  (∀ s ∈ S, s.length = L) ∧
  ∃ c : List ℕ, c.length = L ∧ ∀ s ∈ S, hammingDist L c s ≤ d

/-- A KKHit instance is thin if each set r contains at most one element in each row i. -/
def IsThin (k : ℕ) (bits : List Bool) : Prop :=
  ∀ r : ℕ, r < bits.length / (k * k) →
    ∀ (i : Fin k) (j₁ j₂ : Fin k),
      bits.getD (r * (k * k) + i.val * k + j₁.val) false = true →
      bits.getD (r * (k * k) + i.val * k + j₂.val) false = true →
      j₁ = j₂

/-- Globally fresh symbol ≥ k assigned to empty row i in copy q of set r. -/
def freshSym (k r q i : ℕ) : ℕ :=
  k + (r * (k + 1) + q) * k + i

lemma freshSym_ge (k r q i : ℕ) : k ≤ freshSym k r q i := by
  unfold freshSym; omega

lemma freshSym_injective_q {k r i q₁ q₂ : ℕ} (hk : 1 ≤ k)
    (h : freshSym k r q₁ i = freshSym k r q₂ i) : q₁ = q₂ := by
  unfold freshSym at h
  have h1 : (r * (k + 1) + q₁) * k = (r * (k + 1) + q₂) * k := by omega
  have h2 : r * (k + 1) + q₁ = r * (k + 1) + q₂ := Nat.eq_of_mul_eq_mul_right hk h1
  omega

/-- First column j < k set to true in row i of set r, if any. -/
def findTrueCol (k : ℕ) (bits : List Bool) (r i : ℕ) : Option ℕ :=
  (List.range k).find? (fun j => bits.getD (r * (k * k) + i * k + j) false)

lemma findTrueCol_eq_some_iff {k : ℕ} {bits : List Bool} {r i j : ℕ}
    (hj : j < k) (hbit : bits.getD (r * (k * k) + i * k + j) false = true) :
    ∃ j' < k, findTrueCol k bits r i = some j' ∧
      bits.getD (r * (k * k) + i * k + j') false = true := by
  unfold findTrueCol
  let p : ℕ → Bool := fun c => bits.getD (r * (k * k) + i * k + c) false
  have hmem : j ∈ List.range k := List.mem_range.mpr hj
  have hne : ((List.range k).find? p).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨j, hmem, hbit⟩
  rcases Option.isSome_iff_exists.mp hne with ⟨j', hj'⟩
  have hmem' : j' ∈ List.range k := List.mem_of_find?_eq_some hj'
  have hbit' : p j' = true := List.find?_some (p := p) hj'
  exact ⟨j', List.mem_range.mp hmem', hj', hbit'⟩

lemma findTrueCol_some_props {k : ℕ} {bits : List Bool} {r i j : ℕ}
    (h : findTrueCol k bits r i = some j) :
    j < k ∧ bits.getD (r * (k * k) + i * k + j) false = true := by
  unfold findTrueCol at h
  let p : ℕ → Bool := fun c => bits.getD (r * (k * k) + i * k + c) false
  have h' : (List.range k).find? p = some j := h
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h'), List.find?_some (p := p) h'⟩

/-- Symbol placed at position i of copy q of set r. -/
def rowSymbol (k : ℕ) (bits : List Bool) (r q i : ℕ) : ℕ :=
  match findTrueCol k bits r i with
  | some j => j
  | none => freshSym k r q i

/-- String of length k emitted for set r and copy q. -/
def hitString (k : ℕ) (bits : List Bool) (r q : ℕ) : List ℕ :=
  (List.range k).map (fun i => rowSymbol k bits r q i)

lemma hitString_length (k : ℕ) (bits : List Bool) (r q : ℕ) :
    (hitString k bits r q).length = k := by
  simp [hitString]

lemma hitString_getD {k : ℕ} (bits : List Bool) (r q i : ℕ) (hi : i < k) :
    (hitString k bits r q).getD i 0 = rowSymbol k bits r q i := by
  unfold hitString
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- Explicit polynomial-size reduction emitting m * (k + 1) strings of length k. -/
def thinHitToClosestStrings (k : ℕ) (bits : List Bool) : List (List ℕ) :=
  (List.range (bits.length / (k * k))).flatMap (fun r =>
    (List.range (k + 1)).map (fun q => hitString k bits r q))

lemma thinHitToClosestStrings_length (k : ℕ) (bits : List Bool) :
    (thinHitToClosestStrings k bits).length = (bits.length / (k * k)) * (k + 1) := by
  unfold thinHitToClosestStrings
  rw [List.length_flatMap]
  have hmap : ((List.range (bits.length / (k * k))).map
      (fun r => ((List.range (k + 1)).map (fun q => hitString k bits r q)).length)) =
      List.replicate (bits.length / (k * k)) (k + 1) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

lemma mem_thinHitToClosestStrings {k : ℕ} {bits : List Bool} {s : List ℕ} :
    s ∈ thinHitToClosestStrings k bits ↔
      ∃ r < bits.length / (k * k), ∃ q < k + 1, s = hitString k bits r q := by
  unfold thinHitToClosestStrings
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, q, hq, rfl⟩
    exact ⟨r, hr, q, hq, rfl⟩
  · rintro ⟨r, hr, q, hq, rfl⟩
    exact ⟨r, hr, q, hq, rfl⟩

lemma filter_length_lt_of_mem_false {α : Type*} {l : List α} {p : α → Bool} {a : α}
    (ha : a ∈ l) (hp : p a = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hxs
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle : (xs.filter p).length ≤ xs.length := List.length_filter_le p xs
      omega
    · have hlt := ih hxs
      rw [List.filter_cons]
      split_ifs <;> simp only [List.length_cons] <;> omega

lemma filter_eq_self_of_all_true {α : Type*} {l : List α} {p : α → Bool}
    (h : ∀ a ∈ l, p a = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : p x = true := h x (by simp)
    have hxs : ∀ a ∈ xs, p a = true := fun a ha => h a (by simp [ha])
    simp [hx, ih hxs]

/-- For L ≥ 1, Hamming distance ≤ L - 1 is equivalent to matching at some position i < L. -/
lemma hammingDist_le_sub_one_iff {L : ℕ} (hL : 1 ≤ L) (c s : List ℕ) :
    hammingDist L c s ≤ L - 1 ↔ ∃ i < L, c.getD i 0 = s.getD i 0 := by
  unfold hammingDist
  let p : ℕ → Bool := fun idx => decide (c.getD idx 0 ≠ s.getD idx 0)
  change ((List.range L).filter p).length ≤ L - 1 ↔ _
  constructor
  · intro hle
    by_contra hnone
    push Not at hnone
    have hall : ∀ i ∈ List.range L, p i = true := by
      intro i hi
      exact decide_eq_true (hnone i (List.mem_range.mp hi))
    rw [filter_eq_self_of_all_true hall, List.length_range] at hle
    omega
  · rintro ⟨i, hi, heq⟩
    have hp : p i = false := decide_eq_false (not_not.mpr heq)
    have hlt := filter_length_lt_of_mem_false (p := p) (List.mem_range.mpr hi) hp
    rw [List.length_range] at hlt
    omega

/-- Exact soundness & completeness of thinHitToClosestStrings for k ≥ 1. -/
theorem thinHitToClosest_iff {k : ℕ} (hk : 1 ≤ k) {bits : List Bool}
    (hmod : bits.length % (k * k) = 0) (hthin : IsThin k bits) :
    (bits, k) ∈ KKHit ↔ ClosestRaw (thinHitToClosestStrings k bits) k (k - 1) := by
  constructor
  · rintro ⟨_, s, hs⟩
    refine ⟨?_, List.ofFn (fun i : Fin k => (s i).val), by simp, ?_⟩
    · intro str hstr
      rcases mem_thinHitToClosestStrings.mp hstr with ⟨r, _, q, _, rfl⟩
      exact hitString_length k bits r q
    · intro str hstr
      rcases mem_thinHitToClosestStrings.mp hstr with ⟨r, hr, q, _, rfl⟩
      rw [hammingDist_le_sub_one_iff hk]
      rcases hs r hr with ⟨i, hbit⟩
      refine ⟨i.val, i.isLt, ?_⟩
      have hc : (List.ofFn (fun j : Fin k => (s j).val)).getD i.val 0 = (s i).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [i.isLt]
      rw [hc, hitString_getD bits r q i.val i.isLt]
      unfold rowSymbol
      rcases findTrueCol_eq_some_iff (s i).isLt hbit with ⟨j', hj', hfind, hbit'⟩
      rw [hfind]
      have heq : (⟨j', hj'⟩ : Fin k) = s i := hthin r hr i ⟨j', hj'⟩ (s i) hbit' hbit
      exact (congrArg Fin.val heq).symm
  · rintro ⟨_, c, _, hc⟩
    refine ⟨hmod, fun i => if h : c.getD i.val 0 < k then ⟨c.getD i.val 0, h⟩ else ⟨0, hk⟩, ?_⟩
    intro r hr
    let badQ : Finset (Fin (k + 1)) :=
      Finset.univ.filter (fun q : Fin (k + 1) =>
        ∃ i : Fin k, c.getD i.val 0 = freshSym k r q.val i.val)
    have hbad_le : badQ.card ≤ k := by
      have hsub : badQ ⊆ Finset.univ.biUnion (fun i : Fin k =>
          Finset.univ.filter (fun q : Fin (k + 1) => c.getD i.val 0 = freshSym k r q.val i.val)) := by
        intro q hq
        simp only [badQ, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨i, hi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ q, hi⟩⟩
      calc badQ.card
          ≤ (Finset.univ.biUnion (fun i : Fin k =>
              Finset.univ.filter (fun q : Fin (k + 1) =>
                c.getD i.val 0 = freshSym k r q.val i.val))).card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin k, (Finset.univ.filter (fun q : Fin (k + 1) =>
              c.getD i.val 0 = freshSym k r q.val i.val)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, 1 := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.card_le_one.mpr
            intro q₁ hq₁ q₂ hq₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
            exact Fin.ext (freshSym_injective_q hk (hq₁.symm.trans hq₂))
        _ = k := by simp
    have hlt : badQ.card < (Finset.univ : Finset (Fin (k + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨q₀, _, hq₀_not⟩
    have hq₀_clean : ∀ i : Fin k, c.getD i.val 0 ≠ freshSym k r q₀.val i.val := by
      intro i heq
      apply hq₀_not
      simp only [badQ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, heq⟩
    have hmem : hitString k bits r q₀.val ∈ thinHitToClosestStrings k bits :=
      mem_thinHitToClosestStrings.mpr ⟨r, hr, q₀.val, q₀.isLt, rfl⟩
    have hdist := hc (hitString k bits r q₀.val) hmem
    rcases (hammingDist_le_sub_one_iff hk c (hitString k bits r q₀.val)).mp hdist with ⟨i, hi, hmatch⟩
    rw [hitString_getD bits r q₀.val i hi] at hmatch
    unfold rowSymbol at hmatch
    cases hfind : findTrueCol k bits r i with
    | none =>
      rw [hfind] at hmatch
      exact False.elim (hq₀_clean ⟨i, hi⟩ hmatch)
    | some j =>
      rw [hfind] at hmatch
      rcases findTrueCol_some_props hfind with ⟨hj, hbit⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      simp only [hmatch, hj, ↓reduceDIte]
      exact hbit

-- Break test 1 (k = 2, thin satisfiable):
-- Set 0 = {(0,0), (1,1)}, Set 1 = {(0,0)}. Selector s(0)=0, s(1)=1 hits both.
private def satBits : List Bool :=
  [true, false, false, true,   true, false, false, false]

theorem break_k2_thin_sat :
    (satBits, 2) ∈ KKHit ∧ ClosestRaw (thinHitToClosestStrings 2 satBits) 2 1 := by
  have hthin : IsThin 2 satBits := by
    intro r hr i j₁ j₂ h1 h2
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      (try rfl) <;>
      (have hr' : r = 0 ∨ r = 1 := by simp [satBits] at hr; omega) <;>
      rcases hr' with rfl | rfl <;>
      simp [satBits] at h1 h2
  have hhit : (satBits, 2) ∈ KKHit := by
    refine ⟨by decide, fun i => i, ?_⟩
    intro r hr
    have hr' : r = 0 ∨ r = 1 := by simp [satBits] at hr; omega
    rcases hr' with rfl | rfl
    · exact ⟨⟨0, by decide⟩, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide⟩
  exact ⟨hhit, (thinHitToClosest_iff (by decide) (by decide) hthin).mp hhit⟩

-- Break test 2 (k = 2, thin unsatisfiable):
-- Set 0 = {(0,0)}, Set 1 = {(0,1)}. Row 1 is empty in both sets.
-- Confirms even over unbounded ℕ, no center c can cheat using fresh symbols.
private def unsatBits : List Bool :=
  [true, false, false, false,   false, true, false, false]

theorem break_k2_thin_unsat :
    (unsatBits, 2) ∉ KKHit ∧ ¬ ClosestRaw (thinHitToClosestStrings 2 unsatBits) 2 1 := by
  have hthin : IsThin 2 unsatBits := by
    intro r hr i j₁ j₂ h1 h2
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      (try rfl) <;>
      (have hr' : r = 0 ∨ r = 1 := by simp [unsatBits] at hr; omega) <;>
      rcases hr' with rfl | rfl <;>
      simp [unsatBits] at h1 h2
  have hno : (unsatBits, 2) ∉ KKHit := by
    rintro ⟨_, s, hs⟩
    rcases hs 0 (by decide) with ⟨i0, h0⟩
    rcases hs 1 (by decide) with ⟨i1, h1⟩
    fin_cases i0 <;> fin_cases i1
    · generalize ha : s ⟨0, by decide⟩ = a
      simp only [ha] at h0 h1
      fin_cases a <;> simp [unsatBits] at h0 h1
    · generalize hb : s ⟨1, by decide⟩ = b
      simp only [hb] at h1
      fin_cases b <;> simp [unsatBits] at h1
    · generalize hb : s ⟨1, by decide⟩ = b
      simp only [hb] at h0
      fin_cases b <;> simp [unsatBits] at h0
    · generalize hb : s ⟨1, by decide⟩ = b
      simp only [hb] at h0
      fin_cases b <;> simp [unsatBits] at h0
  exact ⟨hno, fun hc => hno ((thinHitToClosest_iff (by decide) (by decide) hthin).mpr hc)⟩

-- Break test 3 (k = 2, non-thin witness):
-- Set 0 = {(0,0), (0,1)} has two elements in row 0, so IsThin fails and findTrueCol drops col 1.
private def nonThinBits : List Bool := [true, true, false, false]

theorem break_nonthin_witness :
    ¬ IsThin 2 nonThinBits ∧ findTrueCol 2 nonThinBits 0 0 = some 0 := by
  refine ⟨?_, by decide⟩
  intro hthin
  have h := hthin 0 (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
  exact absurd (congrArg Fin.val h) (by decide)

end LMSHitToClosest

#print axioms LMSHitToClosest.thinHitToClosest_iff
#print axioms LMSHitToClosest.break_k2_thin_sat
#print axioms LMSHitToClosest.break_k2_thin_unsat
#print axioms LMSHitToClosest.break_nonthin_witness

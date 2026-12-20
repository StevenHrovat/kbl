/-
Brick 2lp: LMSBipPermISToThinHit (hunt/2026-12-20-2142, Celestia). Created with AI assistance.

Targets hub pnp certified-cut row 87eb7a527d5a (piece 3 of 3 of a certified cut, depth 1,
blocked: DecidableWithin x3; Lokshtanov–Marx–Saurabh SODA 2011 / SICOMP 2018, "Slightly
superexponential lower bounds": ETH → NoAlg Closest), bridging Brick 2ll (LMSCliqueToHit.lean)
and Brick 2ln (LMSHitToClosest.lean) via LMS Theorem 2.12 (Step 6: thin sets).

Uses the exact KKHit and SubexpKLK definitions from 87eb7a527d5a and IsThin from 2ln
(Mathlib only, zero hub imports) and proves:
1. Explicit polynomial-size bit-table reduction bipPermISToThinHit : List Bool × ℕ → List Bool × ℕ
   from 2k × 2k Bipartite Permutation Independent Set (BipPermIS) to transposed thin 2k × 2k
   Hitting Set (KKHit), emitting m = (2k) + (2k)^4 sets on the (2k) × (2k) grid.
2. Unconditional thinness (bipPermISToThinHit_isThin): every well-formed output table satisfies
   IsThin (2 * k) bits (at most one element per row), plugging directly into Brick 2ln
   (LMSHitToClosest.thinHitToClosest_iff).
3. Exact soundness & completeness (bipPermISToThinHit_iff): for every k ≥ 1 and every well-formed
   graph G of length (2k)^4, (G, k) ∈ BipPermIS ↔ bipPermISToThinHit (G, k) ∈ KKHit.
4. Parameter-doubling closure (subexpKLK_double): SubexpKLK g → SubexpKLK (fun k => g (2 * k)),
   preserving the o(k log₂ k) NoAlg exponent under k ↦ 2k.
5. Sharpness / break tests at k = 1 (satisfiable empty graph, unsatisfiable single cross-block
   edge) and k = 2 (non-permutation selector rejected by row-forcing set S_1^T).
-/
import Mathlib

namespace LMSBipPermISToThinHit

/-- The k × k Hitting Set language (verbatim from hub pnp row 87eb7a527d5a). -/
def KKHit : Set (List Bool × ℕ) :=
  {p | p.1.length % (p.2 * p.2) = 0 ∧
    ∃ s : Fin p.2 → Fin p.2, ∀ r : ℕ, r < p.1.length / (p.2 * p.2) →
      ∃ i : Fin p.2, p.1.getD (r * (p.2 * p.2) + (i : ℕ) * p.2 + (s i : ℕ)) false = true}

/-- A KKHit instance is thin if each set r contains at most one element in each row i
    (verbatim from Brick 2ln LMSHitToClosest.IsThin). -/
def IsThin (k : ℕ) (bits : List Bool) : Prop :=
  ∀ r : ℕ, r < bits.length / (k * k) →
    ∀ (i : Fin k) (j₁ j₂ : Fin k),
      bits.getD (r * (k * k) + i.val * k + j₁.val) false = true →
      bits.getD (r * (k * k) + i.val * k + j₂.val) false = true →
      j₁ = j₂

/-- Subexponential o(k log₂ k) exponent condition (verbatim from NoAlg in 87eb7a527d5a). -/
def SubexpKLK (g : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * g k ≤ k * Nat.log 2 k

/-- 2k × 2k Bipartite Permutation Independent Set (LMS SODA 2011 §2.2–2.3):
    G encodes an adjacency matrix on Fin (2k) × Fin (2k) of length (2k)^4;
    a solution is a block-preserving permutation δ of Fin (2k) (δ i < k ↔ i < k)
    with no cross-block edge between (i₁, δ i₁) (i₁ < k) and (i₂, δ i₂) (k ≤ i₂). -/
def BipPermIS : Set (List Bool × ℕ) :=
  {p | let k := p.2
       let n := 2 * k
       p.1.length = (n * n) * (n * n) ∧
       ∃ δ : Equiv.Perm (Fin n),
         (∀ i : Fin n, (δ i).val < k ↔ i.val < k) ∧
         ∀ i₁ i₂ : Fin n, i₁.val < k → k ≤ i₂.val →
           p.1.getD (((i₁.val * n + (δ i₁).val) * (n * n)) +
                     (i₂.val * n + (δ i₂).val)) false = false}

/-- Number of sets emitted by the transposed LMS Theorem 2.12 reduction for parameter k. -/
def numSets (k : ℕ) : ℕ :=
  let n := 2 * k
  n + (n * n) * (n * n)

/-- Single bit of the transposed thin (2k) × (2k) Hitting Set table for (G, k). -/
def thinHitBit (G : List Bool) (k : ℕ) (idx : Fin (numSets k * ((2 * k) * (2 * k)))) : Bool :=
  let n := 2 * k
  let n2 := n * n
  let r := idx.val / n2
  let off := idx.val % n2
  let j := off / n
  let c := off % n
  if r < n then
    decide (c = r ∧ (r < k ↔ j < k))
  else
    let e := r - n
    let u := e / n2
    let v := e % n2
    let i₁ := u / n
    let j₁ := u % n
    let i₂ := v / n
    let j₂ := v % n
    if i₁ < k ∧ j₁ < k ∧ k ≤ i₂ ∧ k ≤ j₂ ∧ G.getD e false = true then
      decide ((j < k ∧ j ≠ j₁ ∧ c = i₁) ∨ (k ≤ j ∧ j ≠ j₂ ∧ c = i₂))
    else
      decide (c = 0 ∧ j < k)

/-- Explicit polynomial-size reduction from 2k × 2k BipPermIS to thin (2k) × (2k) KKHit. -/
def bipPermISToThinHit (p : List Bool × ℕ) : List Bool × ℕ :=
  let G := p.1
  let k := p.2
  let n := 2 * k
  if G.length = (n * n) * (n * n) then
    (List.ofFn (thinHitBit G k), n)
  else if k = 0 then
    ([false], 0)
  else
    (List.replicate (n * n) false, n)

theorem bipPermISToThinHit_length_wellformed {G : List Bool} {k : ℕ}
    (hlen : G.length = ((2 * k) * (2 * k)) * ((2 * k) * (2 * k))) :
    (bipPermISToThinHit (G, k)).1.length = numSets k * ((2 * k) * (2 * k)) := by
  unfold bipPermISToThinHit
  dsimp only
  rw [if_pos hlen, List.length_ofFn]

theorem bipPermISToThinHit_snd {G : List Bool} {k : ℕ}
    (hlen : G.length = ((2 * k) * (2 * k)) * ((2 * k) * (2 * k))) :
    (bipPermISToThinHit (G, k)).2 = 2 * k := by
  unfold bipPermISToThinHit
  dsimp only
  rw [if_pos hlen]

private lemma thinHitBit_at {G : List Bool} {k r : ℕ} (hr : r < numSets k)
    (j c : Fin (2 * k)) :
    let n := 2 * k
    let n2 := n * n
    let pos := r * n2 + j.val * n + c.val
    ∃ hpos : pos < numSets k * n2,
      (List.ofFn (thinHitBit G k)).getD pos false = thinHitBit G k ⟨pos, hpos⟩ := by
  intro n n2 pos
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro h0; exact Fin.elim0 (h0 ▸ j))
  have hoff_lt : j.val * n + c.val < n2 := by
    have hj : j.val + 1 ≤ n := j.isLt
    calc j.val * n + c.val < j.val * n + n := Nat.add_lt_add_left c.isLt _
      _ = (j.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hj
  have hpos : pos < numSets k * n2 := by
    have hr1 : r + 1 ≤ numSets k := hr
    calc pos = r * n2 + (j.val * n + c.val) := by omega
      _ < r * n2 + n2 := Nat.add_lt_add_left hoff_lt _
      _ = (r + 1) * n2 := by ring
      _ ≤ numSets k * n2 := Nat.mul_le_mul_right n2 hr1
  refine ⟨hpos, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hpos, Option.getD_some]

private lemma div_mod_pos {k r : ℕ} (j c : Fin (2 * k)) :
    let n := 2 * k
    let n2 := n * n
    let pos := r * n2 + j.val * n + c.val
    pos / n2 = r ∧ (pos % n2) / n = j.val ∧ (pos % n2) % n = c.val := by
  intro n n2 pos
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro h0; exact Fin.elim0 (h0 ▸ j))
  have hoff_lt : j.val * n + c.val < n2 := by
    have hj : j.val + 1 ≤ n := j.isLt
    calc j.val * n + c.val < j.val * n + n := Nat.add_lt_add_left c.isLt _
      _ = (j.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hj
  have hpos_eq : pos = (j.val * n + c.val) + n2 * r := by dsimp only [pos]; ring
  have hdiv : pos / n2 = r := by
    rw [hpos_eq, Nat.add_mul_div_left _ _ (Nat.mul_pos hn hn), Nat.div_eq_of_lt hoff_lt, zero_add]
  have hmod : pos % n2 = j.val * n + c.val := by
    rw [hpos_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff_lt]
  have hmod_eq : j.val * n + c.val = c.val + n * j.val := by ring
  have hjdiv : (pos % n2) / n = j.val := by
    rw [hmod, hmod_eq, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt c.isLt, zero_add]
  have hcmod : (pos % n2) % n = c.val := by
    rw [hmod, hmod_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  exact ⟨hdiv, hjdiv, hcmod⟩

private lemma thinHitBit_eval {G : List Bool} {k r : ℕ} (hr : r < numSets k)
    (j c : Fin (2 * k)) :
    let n := 2 * k
    let n2 := n * n
    (List.ofFn (thinHitBit G k)).getD (r * n2 + j.val * n + c.val) false =
      if r < n then
        decide (c.val = r ∧ (r < k ↔ j.val < k))
      else
        let e := r - n
        let u := e / n2
        let v := e % n2
        let i₁ := u / n
        let j₁ := u % n
        let i₂ := v / n
        let j₂ := v % n
        if i₁ < k ∧ j₁ < k ∧ k ≤ i₂ ∧ k ≤ j₂ ∧ G.getD e false = true then
          decide ((j.val < k ∧ j.val ≠ j₁ ∧ c.val = i₁) ∨ (k ≤ j.val ∧ j.val ≠ j₂ ∧ c.val = i₂))
        else
          decide (c.val = 0 ∧ j.val < k) := by
  intro n n2
  rcases thinHitBit_at (G := G) hr j c with ⟨hpos, hget⟩
  rw [hget]
  unfold thinHitBit
  rcases div_mod_pos (r := r) j c with ⟨h1, h2, h3⟩
  dsimp only
  rw [h1, h2, h3]

/-- Unconditional thinness: every well-formed output table of bipPermISToThinHit satisfies
    IsThin (2 * k) (at most one true column per row in every set). -/
theorem bipPermISToThinHit_isThin {G : List Bool} {k : ℕ}
    (hlen : G.length = ((2 * k) * (2 * k)) * ((2 * k) * (2 * k))) :
    IsThin (2 * k) (bipPermISToThinHit (G, k)).1 := by
  intro r hr j c₁ c₂ h₁ h₂
  have hlen' : (bipPermISToThinHit (G, k)).1.length = numSets k * ((2 * k) * (2 * k)) :=
    bipPermISToThinHit_length_wellformed hlen
  have htable : (bipPermISToThinHit (G, k)).1 = List.ofFn (thinHitBit G k) := by
    unfold bipPermISToThinHit; dsimp only; rw [if_pos hlen]
  have hn2_pos : 0 < (2 * k) * (2 * k) := by
    have hn : 0 < 2 * k := Nat.pos_of_ne_zero (by rintro h0; exact Fin.elim0 (h0 ▸ j))
    exact Nat.mul_pos hn hn
  have hr' : r < numSets k := by
    rw [hlen', Nat.mul_div_cancel _ hn2_pos] at hr
    exact hr
  rw [htable, thinHitBit_eval hr' j c₁] at h₁
  rw [htable, thinHitBit_eval hr' j c₂] at h₂
  apply Fin.ext
  by_cases hlt : r < 2 * k
  · rw [if_pos hlt] at h₁ h₂
    simp only [decide_eq_true_eq] at h₁ h₂
    omega
  · rw [if_neg hlt] at h₁ h₂
    dsimp only at h₁ h₂
    split_ifs at h₁ h₂
    · simp only [decide_eq_true_eq] at h₁ h₂
      rcases h₁ with ⟨hj1, _, hc1⟩ | ⟨hj1, _, hc1⟩ <;>
      rcases h₂ with ⟨hj2, _, hc2⟩ | ⟨hj2, _, hc2⟩ <;> omega
    · simp only [decide_eq_true_eq] at h₁ h₂
      omega

/-- Edge index arithmetic for decoding e = (i₁ * n + j₁) * n^2 + (i₂ * n + j₂). -/
private lemma edge_decode {k : ℕ} (i₁ j₁ i₂ j₂ : Fin (2 * k)) :
    let n := 2 * k
    let n2 := n * n
    let u := i₁.val * n + j₁.val
    let v := i₂.val * n + j₂.val
    let e := u * n2 + v
    e < n2 * n2 ∧ e / n2 = u ∧ e % n2 = v ∧
      u / n = i₁.val ∧ u % n = j₁.val ∧ v / n = i₂.val ∧ v % n = j₂.val := by
  intro n n2 u v e
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro h0; exact Fin.elim0 (h0 ▸ i₁))
  have hu_lt : u < n2 := by
    have h1 : i₁.val + 1 ≤ n := i₁.isLt
    calc u = i₁.val * n + j₁.val := rfl
      _ < i₁.val * n + n := Nat.add_lt_add_left j₁.isLt _
      _ = (i₁.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n h1
  have hv_lt : v < n2 := by
    have h2 : i₂.val + 1 ≤ n := i₂.isLt
    calc v = i₂.val * n + j₂.val := rfl
      _ < i₂.val * n + n := Nat.add_lt_add_left j₂.isLt _
      _ = (i₂.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n h2
  have he_lt : e < n2 * n2 := by
    have hu1 : u + 1 ≤ n2 := hu_lt
    calc e = u * n2 + v := rfl
      _ < u * n2 + n2 := Nat.add_lt_add_left hv_lt _
      _ = (u + 1) * n2 := by ring
      _ ≤ n2 * n2 := Nat.mul_le_mul_right n2 hu1
  have he_eq : e = v + n2 * u := by dsimp only [e]; ring
  have hediv : e / n2 = u := by
    rw [he_eq, Nat.add_mul_div_left _ _ (Nat.mul_pos hn hn), Nat.div_eq_of_lt hv_lt, zero_add]
  have hemod : e % n2 = v := by
    rw [he_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv_lt]
  have hu_eq : u = j₁.val + n * i₁.val := by dsimp only [u]; ring
  have hv_eq : v = j₂.val + n * i₂.val := by dsimp only [v]; ring
  have hudiv : u / n = i₁.val := by
    rw [hu_eq, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j₁.isLt, zero_add]
  have humod : u % n = j₁.val := by
    rw [hu_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₁.isLt]
  have hvdiv : v / n = i₂.val := by
    rw [hv_eq, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j₂.isLt, zero_add]
  have hvmod : v % n = j₂.val := by
    rw [hv_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₂.isLt]
  exact ⟨he_lt, hediv, hemod, hudiv, humod, hvdiv, hvmod⟩

/-- Exact soundness & completeness of bipPermISToThinHit for every k ≥ 1 and well-formed G. -/
theorem bipPermISToThinHit_iff {G : List Bool} {k : ℕ} (hk : 1 ≤ k)
    (hlen : G.length = ((2 * k) * (2 * k)) * ((2 * k) * (2 * k))) :
    (G, k) ∈ BipPermIS ↔ bipPermISToThinHit (G, k) ∈ KKHit := by
  set n := 2 * k
  set n2 := n * n
  have hn : 0 < n := by omega
  have hn2 : 0 < n2 := Nat.mul_pos hn hn
  have htable : (bipPermISToThinHit (G, k)).1 = List.ofFn (thinHitBit G k) := by
    unfold bipPermISToThinHit; dsimp only; rw [if_pos hlen]
  have hsnd : (bipPermISToThinHit (G, k)).2 = n := bipPermISToThinHit_snd hlen
  have hpair : bipPermISToThinHit (G, k) = (List.ofFn (thinHitBit G k), n) :=
    Prod.ext htable hsnd
  rw [hpair]
  have hlen' : (List.ofFn (thinHitBit G k)).length = numSets k * n2 := List.length_ofFn
  constructor
  · rintro ⟨_, δ, hblock, hind⟩
    refine ⟨?_, δ.symm, ?_⟩
    · rw [hlen']; exact Nat.mul_mod_left (numSets k) n2
    · intro r hr
      rw [hlen', Nat.mul_div_cancel _ hn2] at hr
      by_cases hlt : r < n
      · let i : Fin n := ⟨r, hlt⟩
        refine ⟨δ i, ?_⟩
        rw [thinHitBit_eval hr (δ i) (δ.symm (δ i)), if_pos hlt]
        simp only [Equiv.symm_apply_apply, decide_eq_true_eq]
        exact ⟨rfl, (hblock i).symm⟩
      · set e := r - n
        set u := e / n2
        set v := e % n2
        set i₁ := u / n
        set j₁ := u % n
        set i₂ := v / n
        set j₂ := v % n
        by_cases hedge : i₁ < k ∧ j₁ < k ∧ k ≤ i₂ ∧ k ≤ j₂ ∧ G.getD e false = true
        · rcases hedge with ⟨hi₁, hj₁, hi₂, hj₂, hG⟩
          have hu_lt : u < n2 := by
            have he_lt : e < n2 * n2 := by
              have : r < n + n2 * n2 := hr
              omega
            exact Nat.div_lt_of_lt_mul he_lt
          have hv_lt : v < n2 := Nat.mod_lt e hn2
          have hi₂_lt : i₂ < n := Nat.div_lt_of_lt_mul hv_lt
          have hj₂_lt : j₂ < n := Nat.mod_lt v hn
          let fi₁ : Fin n := ⟨i₁, by omega⟩
          let fi₂ : Fin n := ⟨i₂, hi₂_lt⟩
          have hno : ¬ ((δ fi₁).val = j₁ ∧ (δ fi₂).val = j₂) := by
            rintro ⟨hd1, hd2⟩
            have hfalse := hind fi₁ fi₂ hi₁ hi₂
            have he_eq : ((fi₁.val * n + (δ fi₁).val) * n2) + (fi₂.val * n + (δ fi₂).val) = e := by
              have hu_eq : i₁ * n + j₁ = u := by
                dsimp only [i₁, j₁]; rw [mul_comm]; exact Nat.div_add_mod u n
              have hv_eq : i₂ * n + j₂ = v := by
                dsimp only [i₂, j₂]; rw [mul_comm]; exact Nat.div_add_mod v n
              have he_rec : u * n2 + v = e := by
                dsimp only [u, v]; rw [mul_comm]; exact Nat.div_add_mod e n2
              dsimp only [fi₁, fi₂]
              rw [hd1, hd2, hu_eq, hv_eq, he_rec]
            rw [he_eq] at hfalse
            rw [hG] at hfalse
            exact Bool.noConfusion hfalse
          by_cases h1 : (δ fi₁).val = j₁
          · have h2 : (δ fi₂).val ≠ j₂ := fun h => hno ⟨h1, h⟩
            refine ⟨δ fi₂, ?_⟩
            rw [thinHitBit_eval hr (δ fi₂) (δ.symm (δ fi₂)), if_neg hlt]
            dsimp only
            rw [if_pos ⟨hi₁, hj₁, hi₂, hj₂, hG⟩]
            simp only [Equiv.symm_apply_apply, decide_eq_true_eq]
            right
            have hd2_ge : k ≤ (δ fi₂).val := by
              by_contra hlt2
              push_neg at hlt2
              have hlti2 := (hblock fi₂).mp hlt2
              dsimp only [fi₂] at hlti2
              omega
            exact ⟨hd2_ge, h2, rfl⟩
          · refine ⟨δ fi₁, ?_⟩
            rw [thinHitBit_eval hr (δ fi₁) (δ.symm (δ fi₁)), if_neg hlt]
            dsimp only
            rw [if_pos ⟨hi₁, hj₁, hi₂, hj₂, hG⟩]
            simp only [Equiv.symm_apply_apply, decide_eq_true_eq]
            left
            exact ⟨(hblock fi₁).mpr hi₁, h1, rfl⟩
        · let f0 : Fin n := ⟨0, hn⟩
          refine ⟨δ f0, ?_⟩
          rw [thinHitBit_eval hr (δ f0) (δ.symm (δ f0)), if_neg hlt]
          dsimp only
          rw [if_neg hedge]
          simp only [Equiv.symm_apply_apply, decide_eq_true_eq]
          exact ⟨rfl, (hblock f0).mpr (by dsimp only [f0]; omega)⟩
  · rintro ⟨_, s, hhit⟩
    dsimp only at hhit
    rw [hlen', Nat.mul_div_cancel _ hn2] at hhit
    have hrow : ∀ i : Fin n, ∃ j : Fin n, s j = i ∧ (i.val < k ↔ j.val < k) := by
      intro i
      have hi_lt : i.val < numSets k := by
        dsimp only [numSets]
        have hi := i.isLt
        omega
      rcases hhit i.val hi_lt with ⟨j, hj⟩
      rw [thinHitBit_eval hi_lt j (s j), if_pos i.isLt] at hj
      simp only [decide_eq_true_eq] at hj
      exact ⟨j, Fin.ext hj.1, hj.2⟩
    -- Block-preservation via Finset.eq_of_subset_of_card_le on A = {j | j < k} and B = {j | k ≤ j}
    let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
    let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => k ≤ j.val)
    have hA_sub : A ⊆ A.image s := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hrow i with ⟨j, hjs, hblk⟩
      rw [Finset.mem_image]
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hblk.mp hi.2⟩, hjs⟩
    have hA_eq : A.image s = A :=
      (Finset.eq_of_subset_of_card_le hA_sub Finset.card_image_le).symm
    have hB_sub : B ⊆ B.image s := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hrow i with ⟨j, hjs, hblk⟩
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hjs⟩
      by_contra hltj
      push_neg at hltj
      have := hblk.mpr hltj
      omega
    have hB_eq : B.image s = B :=
      (Finset.eq_of_subset_of_card_le hB_sub Finset.card_image_le).symm
    have hs_block : ∀ j : Fin n, (s j).val < k ↔ j.val < k := by
      intro j
      constructor
      · intro hsj
        by_contra hge
        push_neg at hge
        have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
        have hsjB : s j ∈ B := hB_eq ▸ Finset.mem_image_of_mem s hjB
        rw [Finset.mem_filter] at hsjB
        omega
      · intro hj
        have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hsjA : s j ∈ A := hA_eq ▸ Finset.mem_image_of_mem s hjA
        rw [Finset.mem_filter] at hsjA
        exact hsjA.2
    have hsurj : Function.Surjective s := fun i =>
      let ⟨j, hj, _⟩ := hrow i; ⟨j, hj⟩
    have hbij : Function.Bijective s :=
      ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    let δ : Equiv.Perm (Fin n) := (Equiv.ofBijective s hbij).symm
    have hs_eq : ∀ j : Fin n, s j = δ.symm j := fun j => rfl
    refine ⟨hlen, δ, ?_, ?_⟩
    · intro i
      have := hs_block (δ i)
      rw [hs_eq, Equiv.symm_apply_apply] at this
      exact this.symm
    · intro i₁ i₂ hi₁ hi₂
      by_contra hne
      have hG : G.getD (((i₁.val * n + (δ i₁).val) * n2) + (i₂.val * n + (δ i₂).val)) false = true := by
        cases hval : G.getD (((i₁.val * n + (δ i₁).val) * n2) + (i₂.val * n + (δ i₂).val)) false
        · exact absurd hval hne
        · rfl
      rcases edge_decode i₁ (δ i₁) i₂ (δ i₂) with ⟨he_lt, hediv, hemod, hudiv, humod, hvdiv, hvmod⟩
      set e := (i₁.val * n + (δ i₁).val) * n2 + (i₂.val * n + (δ i₂).val)
      have hr_lt : n + e < numSets k := by
        dsimp only [numSets]
        exact Nat.add_lt_add_left he_lt n
      rcases hhit (n + e) hr_lt with ⟨j, hj⟩
      have hnotlt : ¬ (n + e < n) := by omega
      rw [thinHitBit_eval hr_lt j (s j), if_neg hnotlt] at hj
      dsimp only at hj
      have hsub : n + e - n = e := Nat.add_sub_cancel_left n e
      rw [hsub, hediv, hemod, hudiv, humod, hvdiv, hvmod] at hj
      have hd1_lt : (δ i₁).val < k := by
        have := hs_block (δ i₁)
        rw [hs_eq, Equiv.symm_apply_apply] at this
        exact this.mp hi₁
      have hd2_ge : k ≤ (δ i₂).val := by
        have := hs_block (δ i₂)
        rw [hs_eq, Equiv.symm_apply_apply] at this
        by_contra hlt2; push_neg at hlt2
        have := this.mpr hlt2; omega
      rw [if_pos ⟨hi₁, hd1_lt, hi₂, hd2_ge, hG⟩] at hj
      simp only [decide_eq_true_eq] at hj
      rcases hj with ⟨_, hne1, hsi1⟩ | ⟨_, hne2, hsi2⟩
      · have hseq : δ.symm j = i₁ := Fin.ext hsi1
        have hjeq : j = δ i₁ := by
          have := congrArg δ hseq
          simpa using this
        exact hne1 (congrArg Fin.val hjeq)
      · have hseq : δ.symm j = i₂ := Fin.ext hsi2
        have hjeq : j = δ i₂ := by
          have := congrArg δ hseq
          simpa using this
        exact hne2 (congrArg Fin.val hjeq)

/-- Parameter-doubling closure: SubexpKLK (o(k log₂ k)) is preserved under k ↦ 2k. -/
theorem subexpKLK_double {g : ℕ → ℕ} (hg : SubexpKLK g) :
    SubexpKLK (fun k => g (2 * k)) := by
  intro m
  rcases hg (4 * m) with ⟨K, hK⟩
  refine ⟨max K 2, ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := le_trans (le_max_right K 2) hk
  have h2kK : K ≤ 2 * k := by omega
  have hbound := hK (2 * k) h2kK
  have hlog_ge : 1 ≤ Nat.log 2 k := by
    have h1 : Nat.log 2 2 = 1 := by decide
    exact h1 ▸ Nat.log_mono_right hk2
  have hlog_double : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
    rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have hlog_le : Nat.log 2 (2 * k) ≤ 2 * Nat.log 2 k := by omega
  have hmul : 4 * (m * g (2 * k)) ≤ 4 * (k * Nat.log 2 k) := by
    calc 4 * (m * g (2 * k)) = (4 * m) * g (2 * k) := by ring
      _ ≤ (2 * k) * Nat.log 2 (2 * k) := hbound
      _ ≤ (2 * k) * (2 * Nat.log 2 k) := Nat.mul_le_mul_left (2 * k) hlog_le
      _ = 4 * (k * Nat.log 2 k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

-- ============================================================================
-- Sharpness / Break Tests (k = 1 and k = 2)
-- ============================================================================

/-- Break test 1 (k = 1, SAT): empty 2 × 2 grid graph is in BipPermIS and maps to a thin
    satisfiable KKHit instance. -/
theorem break_k1_sat :
    let G := List.replicate 16 false
    (G, 1) ∈ BipPermIS ∧
    IsThin 2 (bipPermISToThinHit (G, 1)).1 ∧
    bipPermISToThinHit (G, 1) ∈ KKHit := by
  intro G
  have hlen : G.length = ((2 * 1) * (2 * 1)) * ((2 * 1) * (2 * 1)) := by simp [G]
  have hmem : (G, 1) ∈ BipPermIS := by
    refine ⟨hlen, Equiv.refl (Fin 2), fun i => Iff.rfl, ?_⟩
    intro i₁ i₂ _ _
    simp only [G, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  exact ⟨hmem, bipPermISToThinHit_isThin hlen, (bipPermISToThinHit_iff (by omega) hlen).mp hmem⟩

/-- Break test 2 (k = 1, UNSAT): single cross-block edge ((0,0), (1,1)) eliminates the unique
    block-preserving permutation δ = id, so (G, 1) ∉ BipPermIS and its thin KKHit image is UNSAT. -/
theorem break_k1_unsat :
    let G : List Bool := List.ofFn (fun idx : Fin 16 => decide (idx.val = 3))
    (G, 1) ∉ BipPermIS ∧
    IsThin 2 (bipPermISToThinHit (G, 1)).1 ∧
    bipPermISToThinHit (G, 1) ∉ KKHit := by
  intro G
  have hlen : G.length = ((2 * 1) * (2 * 1)) * ((2 * 1) * (2 * 1)) := by simp [G]
  have hnot : (G, 1) ∉ BipPermIS := by
    rintro ⟨_, δ, hblock, hind⟩
    have h0 : (δ ⟨0, by omega⟩).val = 0 := by
      have h0lt : (δ ⟨0, by omega⟩).val < 1 := (hblock ⟨0, by omega⟩).mpr (by show 0 < 1; omega)
      omega
    have h1 : (δ ⟨1, by omega⟩).val = 1 := by
      have hlt2 := (δ ⟨1, by omega⟩).isLt
      have hnotlt : ¬ (δ ⟨1, by omega⟩).val < 1 := by
        intro hlt
        have h1lt : (1 : ℕ) < 1 := (hblock ⟨1, by omega⟩).mp hlt
        omega
      omega
    have hfalse := hind ⟨0, by omega⟩ ⟨1, by omega⟩ (by show 0 < 1; omega) (by show 1 ≤ 1; omega)
    dsimp only at hfalse
    rw [h0, h1] at hfalse
    simp only [G, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hfalse
    norm_num at hfalse
  exact ⟨hnot, bipPermISToThinHit_isThin hlen,
    fun h => hnot ((bipPermISToThinHit_iff (by omega) hlen).mpr h)⟩

/-- Break test 3 (k = 2, non-permutation selector rejected): the constant-per-block selector
    s = ![0, 0, 2, 2] misses row-forcing set r = 1 (S_1^T), confirming the row-forcing sets
    are necessary to enforce bijectivity on Fin (2k). -/
theorem break_k2_nonperm_rejected :
    let G := List.replicate 256 false
    let s : Fin 4 → Fin 4 := fun j => if j.val < 2 then ⟨0, by omega⟩ else ⟨2, by omega⟩
    ∀ j : Fin 4,
      (bipPermISToThinHit (G, 2)).1.getD (1 * (4 * 4) + j.val * 4 + (s j).val) false = false := by
  intro G s j
  have hlen : G.length = ((2 * 2) * (2 * 2)) * ((2 * 2) * (2 * 2)) := by
    dsimp only [G]; rw [List.length_replicate]
  have htable : (bipPermISToThinHit (G, 2)).1 = List.ofFn (thinHitBit G 2) := by
    unfold bipPermISToThinHit; dsimp only; rw [if_pos hlen]
  rw [htable]
  have hr : (1 : ℕ) < numSets 2 := by decide
  rw [thinHitBit_eval hr j (s j), if_pos (by omega)]
  simp only [decide_eq_false_iff_not, s]
  rintro ⟨hval, _⟩
  split_ifs at hval <;> simp at hval

end LMSBipPermISToThinHit

#print axioms LMSBipPermISToThinHit.bipPermISToThinHit_isThin
#print axioms LMSBipPermISToThinHit.bipPermISToThinHit_iff
#print axioms LMSBipPermISToThinHit.subexpKLK_double
#print axioms LMSBipPermISToThinHit.break_k1_sat
#print axioms LMSBipPermISToThinHit.break_k1_unsat
#print axioms LMSBipPermISToThinHit.break_k2_nonperm_rejected

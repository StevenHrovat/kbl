import Mathlib

/-!
# OneReaderCutRank: Existence, Uniqueness, Causal Cut Split, and Rank Obstruction for 1-Reader Indicators

Toolkit brick for the `fitG n adj 1` 1-reader graph-coloring indicator rows on `pnp`
(open rows `5387a0b6b9d9` for `C_6`, 45p, and `105786c746b6` for `C_5`, 60p;
parent `d8254c05565d` / `20e3195100ca` / `154fc02eeb5b`).

For the exact `sol` recurrence from those task statements:
* `sol_unique` and `sol_exists`: every finite subset `S : Finset (Fin n × Fin 3)` admits a
  unique solution `u : Fin n × Fin 3 → ℚ` to `sol n ρ a h S u`.
* `sol_eq_on_lower`: for any threshold `t : ℕ`, the solution on `{i | ρ i ≤ t}` depends only
  on `S.filter (fun i => ρ i ≤ t)`.
* `sol_upper_affine`: on the upper side `S_hi = S.filter (fun j => t < ρ j)`, the solution
  splits affinely as `u j = u0 j + ∑ i ∈ S_lo, u i * w i j`, where `u0` and `w i` depend
  only on `S_hi`.
* `readerOut_cut_split`: the 1-reader output `1 + ∑ i ∈ S, u i * b i` splits across any
  `ρ`-cut `t` into a lower scalar, an upper scalar, and a bilinear pairing over `A_t = {i | ρ i ≤ t}`.
* `readerOut_cut_annihilator` and `readerOut_cut_exists_annihilator`: for any family of lower
  sets `S_lo : X → Finset (Fin n × Fin 3)` inside `A_t` and upper sets `S_hi : Y → Finset (Fin n × Fin 3)`
  disjoint from `A_t`, if `A_t.card + 2 < Fintype.card X`, then there exists a non-zero
  `c : X → ℚ` such that `∑ x, c x * F x y = 0` for every `y : Y`. In particular, no
  `X × Y` matrix with trivial left kernel (such as `C_6` across `{0,2,4} | {1,3,5}`, where
  `27 > 9 + 2 = 11`) can be realized by a 1-reader across a `ρ`-cut of size `|A_t|`.

Proves no hub row by itself; provides the general cut-rank obstruction brick for `fitG n adj 1`.
Created with AI assistance.
-/

namespace OneReaderCutRank

/-- Exact `sol` recurrence copied from `pnp` rows `5387a0b6b9d9` and `105786c746b6`. -/
def sol (n : ℕ) (ρ : Fin n × Fin 3 → ℕ) (a : Fin n × Fin 3 → ℚ)
    (h : Fin n × Fin 3 → Fin n × Fin 3 → ℚ) (S : Finset (Fin n × Fin 3))
    (u : Fin n × Fin 3 → ℚ) : Prop :=
  ∀ i, u i = if i ∈ S then a i + ∑ j ∈ S.filter (fun j => ρ j < ρ i), u j * h j i else 0

/-- 1-reader output `1 + ∑ i ∈ S, u i * b i`. -/
def readerOut (n : ℕ) (b : Fin n × Fin 3 → ℚ) (S : Finset (Fin n × Fin 3))
    (u : Fin n × Fin 3 → ℚ) : ℚ :=
  1 + ∑ i ∈ S, u i * b i

/-- Lower slice of `S` at threshold `t`. -/
def lower (n : ℕ) (ρ : Fin n × Fin 3 → ℕ) (t : ℕ) (S : Finset (Fin n × Fin 3)) :
    Finset (Fin n × Fin 3) :=
  S.filter (fun i => ρ i ≤ t)

/-- Upper slice of `S` at threshold `t`. -/
def upper (n : ℕ) (ρ : Fin n × Fin 3 → ℕ) (t : ℕ) (S : Finset (Fin n × Fin 3)) :
    Finset (Fin n × Fin 3) :=
  S.filter (fun i => t < ρ i)

/-- The lower cut universe `A_t = {i | ρ i ≤ t}`. -/
def cutLower (n : ℕ) (ρ : Fin n × Fin 3 → ℕ) (t : ℕ) : Finset (Fin n × Fin 3) :=
  Finset.univ.filter (fun i => ρ i ≤ t)

theorem sol_unique {n : ℕ} {ρ : Fin n × Fin 3 → ℕ} {a : Fin n × Fin 3 → ℚ}
    {h : Fin n × Fin 3 → Fin n × Fin 3 → ℚ} {S : Finset (Fin n × Fin 3)}
    {u₁ u₂ : Fin n × Fin 3 → ℚ} (h₁ : sol n ρ a h S u₁) (h₂ : sol n ρ a h S u₂) :
    u₁ = u₂ := by
  funext i
  suffices ∀ m (i : Fin n × Fin 3), ρ i = m → u₁ i = u₂ i from this (ρ i) i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hi
    rw [h₁ i, h₂ i]
    split_ifs with hS
    · congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hlt : ρ j < m := hi ▸ (Finset.mem_filter.mp hj).2
      rw [ih (ρ j) hlt j rfl]
    · rfl

theorem sol_exists (n : ℕ) (ρ : Fin n × Fin 3 → ℕ) (a : Fin n × Fin 3 → ℚ)
    (h : Fin n × Fin 3 → Fin n × Fin 3 → ℚ) (S : Finset (Fin n × Fin 3)) :
    ∃ u, sol n ρ a h S u := by
  let wf : WellFounded (InvImage (· < ·) ρ) := InvImage.wf ρ wellFounded_lt
  let u : Fin n × Fin 3 → ℚ :=
    wf.fix (fun i rec =>
      if i ∈ S then
        a i + ∑ j ∈ (S.filter (fun j => ρ j < ρ i)).attach, rec j.1 (Finset.mem_filter.mp j.2).2 * h j.1 i
      else 0)
  refine ⟨u, fun i => ?_⟩
  change wf.fix _ i = _
  rw [wf.fix_eq]
  split_ifs with hS
  · congr 1
    rw [← Finset.sum_attach (S.filter (fun j => ρ j < ρ i)) (fun j => u j * h j i)]
  · rfl

theorem sol_eq_on_lower {n : ℕ} {ρ : Fin n × Fin 3 → ℕ} {a : Fin n × Fin 3 → ℚ}
    {h : Fin n × Fin 3 → Fin n × Fin 3 → ℚ} {t : ℕ} {S₁ S₂ : Finset (Fin n × Fin 3)}
    {u₁ u₂ : Fin n × Fin 3 → ℚ}
    (h₁ : sol n ρ a h S₁ u₁) (h₂ : sol n ρ a h S₂ u₂)
    (hlo : lower n ρ t S₁ = lower n ρ t S₂) :
    ∀ i, ρ i ≤ t → u₁ i = u₂ i := by
  suffices ∀ m (i : Fin n × Fin 3), ρ i = m → m ≤ t → u₁ i = u₂ i from
    fun i hit => this (ρ i) i rfl hit
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hi hmt
    have hmem : i ∈ S₁ ↔ i ∈ S₂ := by
      have h1 : i ∈ lower n ρ t S₁ ↔ i ∈ lower n ρ t S₂ := by rw [hlo]
      simp only [lower, Finset.mem_filter, hi, hmt, and_true] at h1
      exact h1
    have hfilt : S₁.filter (fun j => ρ j < ρ i) = S₂.filter (fun j => ρ j < ρ i) := by
      ext j
      simp only [Finset.mem_filter, hi]
      constructor
      · rintro ⟨hj1, hlt⟩
        have hjt : ρ j ≤ t := le_trans (le_of_lt hlt) hmt
        have hjlo : j ∈ lower n ρ t S₁ := Finset.mem_filter.mpr ⟨hj1, hjt⟩
        rw [hlo] at hjlo
        exact ⟨(Finset.mem_filter.mp hjlo).1, hlt⟩
      · rintro ⟨hj2, hlt⟩
        have hjt : ρ j ≤ t := le_trans (le_of_lt hlt) hmt
        have hjlo : j ∈ lower n ρ t S₂ := Finset.mem_filter.mpr ⟨hj2, hjt⟩
        rw [← hlo] at hjlo
        exact ⟨(Finset.mem_filter.mp hjlo).1, hlt⟩
    rw [h₁ i, h₂ i]
    by_cases hS1 : i ∈ S₁
    · have hS2 : i ∈ S₂ := hmem.mp hS1
      rw [if_pos hS1, if_pos hS2, hfilt]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hlt : ρ j < m := hi ▸ (Finset.mem_filter.mp hj).2
      rw [ih (ρ j) hlt j rfl (le_trans (le_of_lt hlt) hmt)]
    · have hS2 : i ∉ S₂ := fun hc => hS1 (hmem.mpr hc)
      rw [if_neg hS1, if_neg hS2]

theorem sol_upper_affine {n : ℕ} {ρ : Fin n × Fin 3 → ℕ} {a : Fin n × Fin 3 → ℚ}
    {h : Fin n × Fin 3 → Fin n × Fin 3 → ℚ} {t : ℕ} {S : Finset (Fin n × Fin 3)}
    {u u0 : Fin n × Fin 3 → ℚ} {w : Fin n × Fin 3 → Fin n × Fin 3 → ℚ}
    (hu : sol n ρ a h S u)
    (hu0 : sol n ρ a h (upper n ρ t S) u0)
    (hw : ∀ i ∈ lower n ρ t S, sol n ρ (fun j => h i j) h (upper n ρ t S) (w i)) :
    ∀ j ∈ upper n ρ t S, u j = u0 j + ∑ i ∈ lower n ρ t S, u i * w i j := by
  suffices ∀ m (j : Fin n × Fin 3), ρ j = m → j ∈ upper n ρ t S →
      u j = u0 j + ∑ i ∈ lower n ρ t S, u i * w i j from
    fun j hj => this (ρ j) j rfl hj
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hjm hjhi
    have hjS : j ∈ S := (Finset.mem_filter.mp hjhi).1
    have hjt : t < ρ j := (Finset.mem_filter.mp hjhi).2
    have hsplit : S.filter (fun k => ρ k < ρ j) =
        lower n ρ t S ∪ (upper n ρ t S).filter (fun k => ρ k < ρ j) := by
      ext k
      simp only [lower, upper, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hkS, hkj⟩
        by_cases hkt : ρ k ≤ t
        · exact Or.inl ⟨hkS, hkt⟩
        · exact Or.inr ⟨⟨hkS, Nat.lt_of_not_le hkt⟩, hkj⟩
      · rintro (⟨hkS, hkt⟩ | ⟨⟨hkS, _⟩, hkj⟩)
        · exact ⟨hkS, lt_of_le_of_lt hkt hjt⟩
        · exact ⟨hkS, hkj⟩
    have hdisj : Disjoint (lower n ρ t S) ((upper n ρ t S).filter (fun k => ρ k < ρ j)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have hle : ρ k ≤ t := (Finset.mem_filter.mp hk1).2
      have hgt : t < ρ k := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2).1).2
      omega
    rw [hu j, if_pos hjS, hu0 j, if_pos hjhi, hsplit, Finset.sum_union hdisj]
    have hsub : ∑ k ∈ (upper n ρ t S).filter (fun k => ρ k < ρ j), u k * h k j =
        (∑ k ∈ (upper n ρ t S).filter (fun k => ρ k < ρ j), u0 k * h k j) +
        ∑ i ∈ lower n ρ t S, u i *
          (∑ k ∈ (upper n ρ t S).filter (fun k => ρ k < ρ j), w i k * h k j) := by
      have h1 : ∑ k ∈ (upper n ρ t S).filter (fun k => ρ k < ρ j), u k * h k j =
          ∑ k ∈ (upper n ρ t S).filter (fun k => ρ k < ρ j),
            (u0 k * h k j + ∑ i ∈ lower n ρ t S, (u i * (w i k * h k j))) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkhi : k ∈ upper n ρ t S := (Finset.mem_filter.mp hk).1
        have hkm : ρ k < m := hjm ▸ (Finset.mem_filter.mp hk).2
        rw [ih (ρ k) hkm k rfl hkhi, add_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
    rw [hsub]
    have hwsum : ∑ i ∈ lower n ρ t S, u i * w i j =
        (∑ i ∈ lower n ρ t S, u i * h i j) +
        ∑ i ∈ lower n ρ t S, u i *
          (∑ k ∈ (upper n ρ t S).filter (fun k => ρ k < ρ j), w i k * h k j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hw i hi j, if_pos hjhi, mul_add]
    rw [hwsum]
    ring

theorem readerOut_cut_split {n : ℕ} {ρ : Fin n × Fin 3 → ℕ} {a b : Fin n × Fin 3 → ℚ}
    {h : Fin n × Fin 3 → Fin n × Fin 3 → ℚ} {t : ℕ} {S : Finset (Fin n × Fin 3)}
    {u u0 : Fin n × Fin 3 → ℚ} {w : Fin n × Fin 3 → Fin n × Fin 3 → ℚ}
    (hu : sol n ρ a h S u)
    (hu0 : sol n ρ a h (upper n ρ t S) u0)
    (hw : ∀ i ∈ lower n ρ t S, sol n ρ (fun j => h i j) h (upper n ρ t S) (w i)) :
    readerOut n b S u =
      (1 + ∑ i ∈ lower n ρ t S, u i * b i) +
      (∑ j ∈ upper n ρ t S, u0 j * b j) +
      ∑ i ∈ lower n ρ t S, u i * (∑ j ∈ upper n ρ t S, w i j * b j) := by
  have hunion : S = lower n ρ t S ∪ upper n ρ t S := by
    ext k
    simp only [lower, upper, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      by_cases hkt : ρ k ≤ t
      · exact Or.inl ⟨hk, hkt⟩
      · exact Or.inr ⟨hk, Nat.lt_of_not_le hkt⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint (lower n ρ t S) (upper n ρ t S) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    omega
  have hsumS : ∑ i ∈ S, u i * b i =
      (∑ i ∈ lower n ρ t S, u i * b i) + ∑ j ∈ upper n ρ t S, u j * b j := by
    conv_lhs => rw [hunion]
    exact Finset.sum_union hdisj
  have hhi : ∑ j ∈ upper n ρ t S, u j * b j =
      (∑ j ∈ upper n ρ t S, u0 j * b j) +
      ∑ i ∈ lower n ρ t S, u i * (∑ j ∈ upper n ρ t S, w i j * b j) := by
    have h1 : ∑ j ∈ upper n ρ t S, u j * b j =
        ∑ j ∈ upper n ρ t S, (u0 j * b j + ∑ i ∈ lower n ρ t S, u i * (w i j * b j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [sol_upper_affine hu hu0 hw j hj, add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
  unfold readerOut
  rw [hsumS, hhi]
  ring

/-- Any linear combination `c : X → ℚ` annihilating the `|A_t| + 2` lower features
(constant `1`, lower output `∑_{i ∈ S_lo x} u_lo x i * b i`, and each coordinate
`1_{i ∈ S_lo x} * u_lo x i` for `i ∈ A_t`) annihilates the full 1-reader output
for every upper set `S_hi y`. -/
theorem readerOut_cut_annihilator {n : ℕ} {ρ : Fin n × Fin 3 → ℕ} {a b : Fin n × Fin 3 → ℚ}
    {h : Fin n × Fin 3 → Fin n × Fin 3 → ℚ} {t : ℕ}
    {X Y : Type*} [Fintype X]
    (S_lo : X → Finset (Fin n × Fin 3))
    (S_hi : Y → Finset (Fin n × Fin 3))
    (hlo_sub : ∀ x i, i ∈ S_lo x → ρ i ≤ t)
    (hhi_sub : ∀ y j, j ∈ S_hi y → t < ρ j)
    (u_lo : X → Fin n × Fin 3 → ℚ)
    (hu_lo : ∀ x, sol n ρ a h (S_lo x) (u_lo x))
    (u_full : X → Y → Fin n × Fin 3 → ℚ)
    (hu_full : ∀ x y, sol n ρ a h (S_lo x ∪ S_hi y) (u_full x y))
    (c : X → ℚ)
    (hc1 : ∑ x, c x = 0)
    (hc2 : ∑ x, c x * (∑ i ∈ S_lo x, u_lo x i * b i) = 0)
    (hc3 : ∀ i ∈ cutLower n ρ t, ∑ x, c x * (if i ∈ S_lo x then u_lo x i else 0) = 0) :
    ∀ y, ∑ x, c x * readerOut n b (S_lo x ∪ S_hi y) (u_full x y) = 0 := by
  intro y
  obtain ⟨u0, hu0⟩ := sol_exists n ρ a h (S_hi y)
  have hw_ex : ∀ i, ∃ wi, sol n ρ (fun j => h i j) h (S_hi y) wi :=
    fun i => sol_exists n ρ (fun j => h i j) h (S_hi y)
  choose w hw using hw_ex
  have hlo_eq : ∀ x, lower n ρ t (S_lo x ∪ S_hi y) = S_lo x := by
    intro x
    ext k
    simp only [lower, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hk | hk, hkt⟩
      · exact hk
      · exact absurd (hhi_sub y k hk) (not_lt.mpr hkt)
    · intro hk
      exact ⟨Or.inl hk, hlo_sub x k hk⟩
  have hhi_eq : ∀ x, upper n ρ t (S_lo x ∪ S_hi y) = S_hi y := by
    intro x
    ext k
    simp only [upper, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hk | hk, hkt⟩
      · exact absurd (hlo_sub x k hk) (not_le.mpr hkt)
      · exact hk
    · intro hk
      exact ⟨Or.inr hk, hhi_sub y k hk⟩
  have hu_lo_eq : ∀ x i, i ∈ S_lo x → u_full x y i = u_lo x i := by
    intro x i hi
    have hlo_x : lower n ρ t (S_lo x) = S_lo x := by
      ext k
      simp only [lower, Finset.mem_filter]
      exact ⟨fun hk => hk.1, fun hk => ⟨hk, hlo_sub x k hk⟩⟩
    exact sol_eq_on_lower (hu_full x y) (hu_lo x) (by rw [hlo_eq x, hlo_x]) i (hlo_sub x i hi)
  have hterm : ∀ x, c x * readerOut n b (S_lo x ∪ S_hi y) (u_full x y) =
      c x * (1 + ∑ j ∈ S_hi y, u0 j * b j) +
      c x * (∑ i ∈ S_lo x, u_lo x i * b i) +
      c x * (∑ i ∈ cutLower n ρ t,
        (if i ∈ S_lo x then u_lo x i else 0) * (∑ j ∈ S_hi y, w i j * b j)) := by
    intro x
    have hu0' : sol n ρ a h (upper n ρ t (S_lo x ∪ S_hi y)) u0 := by rw [hhi_eq x]; exact hu0
    have hw' : ∀ i ∈ lower n ρ t (S_lo x ∪ S_hi y),
        sol n ρ (fun j => h i j) h (upper n ρ t (S_lo x ∪ S_hi y)) (w i) := by
      intro i _; rw [hhi_eq x]; exact hw i
    rw [readerOut_cut_split (hu_full x y) hu0' hw', hlo_eq x, hhi_eq x]
    have hsum1 : ∑ i ∈ S_lo x, u_full x y i * b i = ∑ i ∈ S_lo x, u_lo x i * b i :=
      Finset.sum_congr rfl fun i hi => by rw [hu_lo_eq x i hi]
    have hsum2 : ∑ i ∈ S_lo x, u_full x y i * (∑ j ∈ S_hi y, w i j * b j) =
        ∑ i ∈ cutLower n ρ t,
          (if i ∈ S_lo x then u_lo x i else 0) * (∑ j ∈ S_hi y, w i j * b j) := by
      have hsub : S_lo x ⊆ cutLower n ρ t := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_sub x i hi⟩
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro i hi
        simp [hi, hu_lo_eq x i hi]
      · intro i _ hi
        simp [hi]
    rw [hsum1, hsum2]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hpart1 : ∑ x, c x * (1 + ∑ j ∈ S_hi y, u0 j * b j) = 0 := by
    rw [← Finset.sum_mul, hc1, zero_mul]
  have hpart3 : ∑ x, c x * ∑ i ∈ cutLower n ρ t,
      (if i ∈ S_lo x then u_lo x i else 0) * (∑ j ∈ S_hi y, w i j * b j) = 0 := by
    have hdist : ∀ x, c x * ∑ i ∈ cutLower n ρ t,
        (if i ∈ S_lo x then u_lo x i else 0) * (∑ j ∈ S_hi y, w i j * b j) =
        ∑ i ∈ cutLower n ρ t,
          c x * ((if i ∈ S_lo x then u_lo x i else 0) * (∑ j ∈ S_hi y, w i j * b j)) :=
      fun x => Finset.mul_sum _ _ _
    simp_rw [hdist]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have hfac : ∑ x, c x * ((if i ∈ S_lo x then u_lo x i else 0) * (∑ j ∈ S_hi y, w i j * b j)) =
        (∑ x, c x * (if i ∈ S_lo x then u_lo x i else 0)) * (∑ j ∈ S_hi y, w i j * b j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hfac, hc3 i hi, zero_mul]
  rw [hpart1, hc2, hpart3, add_zero, add_zero]

/-- Rank-bound obstruction: whenever `|A_t| + 2 < |X|`, there exists a non-zero `c : X → ℚ`
that annihilates the 1-reader output across every `y : Y`. -/
theorem readerOut_cut_exists_annihilator {n : ℕ} {ρ : Fin n × Fin 3 → ℕ} {a b : Fin n × Fin 3 → ℚ}
    {h : Fin n × Fin 3 → Fin n × Fin 3 → ℚ} {t : ℕ}
    {X Y : Type*} [Fintype X] [DecidableEq X]
    (S_lo : X → Finset (Fin n × Fin 3))
    (S_hi : Y → Finset (Fin n × Fin 3))
    (hlo_sub : ∀ x i, i ∈ S_lo x → ρ i ≤ t)
    (hhi_sub : ∀ y j, j ∈ S_hi y → t < ρ j)
    (u_lo : X → Fin n × Fin 3 → ℚ)
    (hu_lo : ∀ x, sol n ρ a h (S_lo x) (u_lo x))
    (u_full : X → Y → Fin n × Fin 3 → ℚ)
    (hu_full : ∀ x y, sol n ρ a h (S_lo x ∪ S_hi y) (u_full x y))
    (hcard : (cutLower n ρ t).card + 2 < Fintype.card X) :
    ∃ c : X → ℚ, c ≠ 0 ∧ ∀ y, ∑ x, c x * readerOut n b (S_lo x ∪ S_hi y) (u_full x y) = 0 := by
  let idx := Fin 2 ⊕ {i : Fin n × Fin 3 // i ∈ cutLower n ρ t}
  let φ : (X → ℚ) →ₗ[ℚ] (idx → ℚ) :=
    { toFun := fun c k =>
        match k with
        | Sum.inl 0 => ∑ x, c x
        | Sum.inl 1 => ∑ x, c x * (∑ i ∈ S_lo x, u_lo x i * b i)
        | Sum.inr i => ∑ x, c x * (if i.1 ∈ S_lo x then u_lo x i.1 else 0)
      map_add' := by
        intro c₁ c₂
        funext k
        rcases k with (⟨k, hk⟩ | i)
        · match k with
          | 0 => simp [Finset.sum_add_distrib]
          | 1 => simp [add_mul, Finset.sum_add_distrib]
        · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        funext k
        rcases k with (⟨k, hk⟩ | i)
        · match k with
          | 0 => simp [Finset.mul_sum]
          | 1 => simp [Finset.mul_sum, mul_assoc]
        · simp [Finset.mul_sum, mul_assoc] }
  have hfin : Module.finrank ℚ (idx → ℚ) < Module.finrank ℚ (X → ℚ) := by
    rw [Module.finrank_pi, Module.finrank_pi]
    simp only [idx, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have hker : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c, hc_ne, readerOut_cut_annihilator S_lo S_hi hlo_sub hhi_sub u_lo hu_lo u_full hu_full c ?_ ?_ ?_⟩
  · exact congr_fun (LinearMap.mem_ker.mp hc_mem) (Sum.inl 0)
  · exact congr_fun (LinearMap.mem_ker.mp hc_mem) (Sum.inl 1)
  · intro i hi
    exact congr_fun (LinearMap.mem_ker.mp hc_mem) (Sum.inr ⟨i, hi⟩)

#print axioms sol_unique
#print axioms sol_exists
#print axioms sol_eq_on_lower
#print axioms sol_upper_affine
#print axioms readerOut_cut_split
#print axioms readerOut_cut_annihilator
#print axioms readerOut_cut_exists_annihilator

end OneReaderCutRank

import Mathlib

/-! kbl lean/toolkit/HornMeet.lean: the Horn obstruction in an AND-closed family of tables, by the meet of covers.
Need: pnp row 200fccb6c9e8 (its statement unchanged as `t_200fccb6c9e8`; the same proof is staged as a pre-solve in
og-neon ready/hunt/). Council run-1422, hunt/2026-12-13-1423, Celestia (Entropy) executor, no worker ask.
Created with AI assistance.
English: in a family of n-bit tables closed under bitwise AND, take a rejected table U whose ones are covered by some
accepted table. Then some zero of U is forced to one in every accepted cover (a Horn obstruction).
DMP frame (COUNT): one count, the number of ones below n of a cover (`ones`). WHY-LINKS: a cover Z with the fewest ones
is below every cover V, since the AND of Z and V is again a cover with no more ones than Z, so its set of ones equals
Z's (subset with card at least as large). Z is not U (U is rejected), and Z covers U's ones, so Z has a one at some
zero j of U; every cover is above Z, so it has a one at j. TICKS: one minimum (well-founded on the count), one
Finset subset/card squeeze, one pointwise list extension. BREAK: without AND-closure the claim fails (n = 2, U = 00,
accepted covers 10 and 01: no common forced one); the proof uses closure only on pairs of covers.
Brick: the meet (AND) of covers, BlockLookup-style getD reading of the tables. No vETM machine and no hub definition
is used (the row's statement uses none). -/

/-- The ones of a table below `n`, as a finset of positions. -/
def ones200 (n : ℕ) (V : List Bool) : Finset ℕ := (Finset.range n).filter (fun i => V.getD i false = true)

theorem t_200fccb6c9e8 : ∀ (n : ℕ) (P : List Bool → Prop) (U : List Bool), U.length = n → ¬ P U → (∀ X Y : List Bool, X.length = n → Y.length = n → P X → P Y → ∃ Z : List Bool, Z.length = n ∧ P Z ∧ ∀ i : ℕ, i < n → Z.getD i false = (X.getD i false && Y.getD i false)) → let C := fun V : List Bool => V.length = n ∧ P V ∧ ∀ i : ℕ, i < n → U.getD i false = true → V.getD i false = true; (∃ V, C V) → ∃ j : ℕ, j < n ∧ U.getD j false = false ∧ ∀ V, C V → V.getD j false = true := by
  intro n P U hU hPU hAnd C hC
  classical
  -- a cover with the fewest ones
  obtain ⟨Z, hZC, hZmin⟩ : ∃ Z, C Z ∧ ∀ V, C V → (ones200 n Z).card ≤ (ones200 n V).card := by
    obtain ⟨Z, hZ, hmin⟩ := (measure fun V : List Bool => (ones200 n V).card).wf.has_min {V | C V} hC
    exact ⟨Z, hZ, fun V hV => Nat.le_of_not_lt (hmin V hV)⟩
  obtain ⟨hZlen, hPZ, hZcov⟩ := hZC
  -- Z is below every cover
  have key : ∀ V, C V → ∀ i, i < n → Z.getD i false = true → V.getD i false = true := by
    intro V hV i hi hZi
    obtain ⟨hVlen, hPV, hVcov⟩ := hV
    obtain ⟨W, hWlen, hPW, hW⟩ := hAnd Z V hZlen hVlen hPZ hPV
    have hWC : C W := ⟨hWlen, hPW, fun k hk hUk => by
      rw [hW k hk, hZcov k hk hUk, hVcov k hk hUk]; rfl⟩
    have hsub : ones200 n W ⊆ ones200 n Z := by
      intro k hk
      simp only [ones200, Finset.mem_filter, Finset.mem_range] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have := hk.2; rw [hW k hk.1] at this
      simp only [Bool.and_eq_true] at this
      exact this.1
    have heq : ones200 n W = ones200 n Z := Finset.eq_of_subset_of_card_le hsub (hZmin W hWC)
    have hiZ : i ∈ ones200 n Z := by
      simp only [ones200, Finset.mem_filter, Finset.mem_range]; exact ⟨hi, hZi⟩
    rw [← heq] at hiZ
    simp only [ones200, Finset.mem_filter, Finset.mem_range] at hiZ
    have := hiZ.2; rw [hW i hi] at this
    simp only [Bool.and_eq_true] at this
    exact this.2
  -- Z differs from U somewhere below n
  have hdiff : ∃ j, j < n ∧ Z.getD j false ≠ U.getD j false := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    apply hPU
    have hZU : Z = U := by
      apply List.ext_getElem (by omega)
      intro i h1 h2
      have := hne i (by omega)
      simpa [List.getD_eq_getElem, h1, h2] using this
    exact hZU ▸ hPZ
  obtain ⟨j, hj, hne⟩ := hdiff
  have hUj : U.getD j false = false := by
    cases hu : U.getD j false
    · rfl
    · exact absurd (by rw [hu]; exact hZcov j hj hu) hne
  have hZj : Z.getD j false = true := by
    cases hz : Z.getD j false
    · rw [hz, hUj] at hne; exact absurd rfl hne
    · rfl
  exact ⟨j, hj, hUj, fun V hV => key V hV j hj hZj⟩

/-- Break check: without AND-closure the conclusion fails. n = 2, U = 00, accepted tables 10 and 01 (their AND is
00 = U, which is rejected, so the family is not AND-closed); both cover U's (no) ones and share no forced one. -/
theorem horn200_needs_and_closure : ¬ ∃ j : ℕ, j < 2 ∧ ([false, false] : List Bool).getD j false = false ∧
    ∀ V : List Bool, (V = [true, false] ∨ V = [false, true]) → V.getD j false = true := by
  rintro ⟨j, hj, -, h⟩
  interval_cases j
  · simpa using h [false, true] (Or.inr rfl)
  · simpa using h [true, false] (Or.inl rfl)

#print axioms t_200fccb6c9e8
#print axioms horn200_needs_and_closure

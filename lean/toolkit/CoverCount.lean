import Mathlib

/-!
# CoverCount: covering union bounds and division-free sampling rates (KBL toolkit)

Read from the live pnp row cf512471fcf5 (84p, family c1fe7038541a, "paired MA dense rejection via
bounded width affine XOR tests and rare prefix covers"; og show 10:40 CET, council pnp/2026-12-12-1038,
run-1037). Need: the row's proof is a union bound over covers plus rates kept as products
(`D * count ≤ 2^n`, no division). The row statement is proved unchanged as `row_cf512471fcf5`.
Created with AI assistance.
-/

namespace KBL.CoverCount

/-- Covering union bound: if every `P`-point is covered by some `Q i`, the `P`-count is at most the
sum of the cover counts. -/
theorem card_filter_le_sum_cover {α ι : Type*} [Fintype α] [Fintype ι] (P : α → Bool)
    (Q : ι → α → Bool) (h : ∀ x, P x = true → ∃ i, Q i x = true) :
    (Finset.univ.filter (fun x => P x = true)).card ≤
      ∑ i, (Finset.univ.filter (fun x => Q i x = true)).card := by
  classical
  have hsub : (Finset.univ.filter (fun x => P x = true)) ⊆
      (Finset.univ : Finset ι).biUnion (fun i => Finset.univ.filter (fun x => Q i x = true)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := h x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨i, hi⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Division-free rate sum: if each of `m` counts has rate at most `1/D` of `N` (as `D * c i ≤ N`),
their sum has rate at most `m/D` (as `D * ∑ c ≤ m * N`). -/
theorem sum_rate_le {m : ℕ} (D N : ℕ) (c : Fin m → ℕ) (h : ∀ i, D * c i ≤ N) :
    D * ∑ i, c i ≤ m * N := by
  rw [Finset.mul_sum]
  calc ∑ i, D * c i ≤ ∑ _i : Fin m, N := Finset.sum_le_sum (fun i _ => h i)
    _ = m * N := by simp

/-- Row cf512471fcf5 (statement unchanged): compose the paired MA hitting reduction. If no sample
`g j` satisfies `f`, every sampled `t`-point is a covered disagreement point
(`card_filter_le_sum_cover`); the cover upper approximations (`sum_rate_le`) and the one lower
approximation for `t` give `2D ≤ 9m + 3`, against `12(m+1) ≤ D`. -/
theorem row_cf512471fcf5 : ∀ (n m s D : ℕ) (g : Fin s → (Fin n → Bool)) (f t : (Fin n → Bool) → Bool) (B : Fin m → (Fin n → Bool) → Bool) , 0 < s → 12 * (m + 1) ≤ D → (∀ x, f x ≠ t x → ∃ i, B i x = true) → (∀ i, D * (Finset.filter (fun x => (B i) x = true) (Finset.univ : Finset (Fin n → Bool))).card ≤ 2^n) → (∀ i, D * (Finset.filter (fun x => (B i) (g x) = true) (Finset.univ : Finset (Fin s))).card * 2^n ≤ D * (Finset.filter (fun x => (B i) x = true) (Finset.univ : Finset (Fin n → Bool))).card * s + 2^n * s) → D * (Finset.filter (fun x => t x = true) (Finset.univ : Finset (Fin n → Bool))).card * s ≤ D * (Finset.filter (fun x => t (g x) = true) (Finset.univ : Finset (Fin s))).card * 2^n + 2^n * s → 2 * 2^n ≤ 3 * (Finset.filter (fun x => f x = true) (Finset.univ : Finset (Fin n → Bool))).card → ∃ j, f (g j) = true := by
  intro n m s D g f t B hs hD hcov hB hBg ht hf
  by_contra hno
  have hfalse : ∀ j, f (g j) = false := fun j => by
    cases hj : f (g j)
    · rfl
    · exact absurd ⟨j, hj⟩ hno
  set N := 2 ^ n with hN
  have hNpos : 0 < N := by positivity
  set cB : Fin m → ℕ := fun i => (Finset.filter (fun x => (B i) x = true) (Finset.univ : Finset (Fin n → Bool))).card with hcB
  set cBg : Fin m → ℕ := fun i => (Finset.filter (fun x => (B i) (g x) = true) (Finset.univ : Finset (Fin s))).card with hcBg
  set ct := (Finset.filter (fun x => t x = true) (Finset.univ : Finset (Fin n → Bool))).card with hct
  set ctg := (Finset.filter (fun x => t (g x) = true) (Finset.univ : Finset (Fin s))).card with hctg
  set cf := (Finset.filter (fun x => f x = true) (Finset.univ : Finset (Fin n → Bool))).card with hcf
  set T := ∑ i, cB i with hT
  set S := ∑ i, cBg i with hS
  -- C1: sampled t-points are covered
  have C1 : ctg ≤ S :=
    card_filter_le_sum_cover (fun j => t (g j)) (fun i j => B i (g j))
      (fun j hj => hcov (g j) (by rw [hfalse j, hj]; decide))
  -- C2: f-points are t-points or covered disagreement points
  have C2 : cf ≤ ct + T := by
    have hsub : (Finset.filter (fun x => f x = true) (Finset.univ : Finset (Fin n → Bool))) ⊆
        (Finset.filter (fun x => t x = true) (Finset.univ : Finset (Fin n → Bool))) ∪
        (Finset.univ : Finset (Fin m)).biUnion
          (fun i => Finset.filter (fun x => (B i) x = true) (Finset.univ : Finset (Fin n → Bool))) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases htx : t x = true
      · exact Finset.mem_union_left _ (by simpa using htx)
      · have hne : f x ≠ t x := by rw [hx]; intro h; exact htx h.symm
        obtain ⟨i, hi⟩ := hcov x hne
        apply Finset.mem_union_right
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨i, hi⟩
    calc cf ≤ _ := Finset.card_le_card hsub
      _ ≤ ct + _ := Finset.card_union_le _ _
      _ ≤ ct + T := Nat.add_le_add_left Finset.card_biUnion_le _
  -- cover sums
  have hBsum : D * T ≤ m * N := sum_rate_le D N cB hB
  have hBgsum : D * S * N ≤ D * T * s + m * (N * s) := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hBg i)
    rw [hS, hT, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    simpa [Finset.sum_add_distrib] using this
  have A2 : D * T * s ≤ m * N * s := Nat.mul_le_mul_right _ hBsum
  have A3 : D * S ≤ 2 * m * s := by
    apply Nat.le_of_mul_le_mul_right _ hNpos
    nlinarith [hBgsum, A2]
  have A4 : D * ctg * N ≤ 2 * m * s * N := by
    have : D * ctg ≤ D * S := Nat.mul_le_mul_left _ C1
    exact Nat.mul_le_mul_right _ (this.trans A3)
  have A5 : D * ct ≤ (2 * m + 1) * N := by
    apply Nat.le_of_mul_le_mul_right _ hs
    nlinarith [ht, A4]
  have A6 : D * cf ≤ (3 * m + 1) * N := by
    have : D * cf ≤ D * ct + D * T := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ C2
    nlinarith [this, A5, hBsum]
  have A7 : 2 * D * N ≤ 3 * ((3 * m + 1) * N) := by
    have h1 : 2 * N * D ≤ 3 * cf * D := Nat.mul_le_mul_right _ hf
    nlinarith [h1, A6]
  have A8 : 2 * D ≤ 3 * (3 * m + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hNpos
    nlinarith [A7]
  omega

end KBL.CoverCount

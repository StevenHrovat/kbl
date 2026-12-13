import Mathlib

/-! RadiusOneVolume: the radius-one volume bound on k-bit words and the "far word outside every ball of one fibre"
count, written out without any hub rest (council pnp/2026-12-13-2100, run-2100, Celestia (formerly Entropy)).
Created with AI assistance.
Need evidence [R]: pnp row d5b1f273ed45 (lead-not-equal, L2 60p) asks "Schedule the first k programs for k at least
five trailing bits. Establish the strict radius-one volume bound by induction and apply the checked counting lemma to
total outputs including defaults." Its parent is 0052c0ce0e6a; the hub's accepted rest 9bb5d47c4230 states the
counting lemma (m programs, m·(k+1) < 2^k). `exists_far_of_mul_lt` below is a self-contained proof of that rest's
statement (same shape, our own file; it is not the hub's proof and adds no witness to it), and `t_d5b1f273ed45` is the
row's statement, unchanged, compiled with no import beyond Mathlib.
Bricks: `near_ball_card_le` (a radius-one ball in `Fin k → Bool` has ≤ k + 1 points: y and its k one-bit flips),
`mul_succ_lt_two_pow` (k·(k+1) < 2^k from k = 5), `exists_far_of_mul_lt` (pigeonhole over the 2^n fibres, then the
union of the ≤ m balls of the light fibre misses a word).
BREAK: at k = 4, 4·5 = 20 > 16 = 2^4, so `mul_succ_lt_two_pow` needs its `5 ≤ k`; without the averaging step the
ball count is m·2^n·(k+1), which no fixed k beats. -/

namespace OGrun2100

/-- Radius-one volume: the words at Hamming distance ≤ 1 from `y` (`near`) number at most `k + 1`. -/
theorem near_ball_card_le (k : ℕ) (y : Fin k → Bool) :
    (Finset.univ.filter fun x : Fin k → Bool => ∀ i j, x i ≠ y i → x j ≠ y j → i = j).card ≤ k + 1 := by
  have hsub : (Finset.univ.filter fun x : Fin k → Bool => ∀ i j, x i ≠ y i → x j ≠ y j → i = j) ⊆
      insert y (Finset.univ.image fun j : Fin k => Function.update y j (!(y j))) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases hxy : x = y
    · exact Finset.mem_insert.mpr (Or.inl hxy)
    · obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
        by_contra h
        push Not at h
        exact hxy (funext h)
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩))
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        cases h1 : x i <;> cases h2 : y i <;> simp_all
      · rw [Function.update_of_ne hij]
        by_contra hne
        exact hij (hx i j (Ne.symm hne) hj)
  calc _ ≤ (insert y (Finset.univ.image fun j : Fin k => Function.update y j (!(y j)))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.image fun j : Fin k => Function.update y j (!(y j))).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ k + 1 := by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
          (f := fun j : Fin k => Function.update y j (!(y j)))
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega

/-- `k·(k+1) < 2^k` from `k = 5` on (5·6 = 30 < 32). -/
theorem mul_succ_lt_two_pow (k : ℕ) (hk : 5 ≤ k) : k * (k + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith


/-- The counting lemma (shape of the hub rest 9bb5d47c4230, proved here from Mathlib alone): with `m` programs and
`m·(k+1) < 2^k` there is a first output `p` and a `k`-bit word `x` at Hamming distance ≥ 2 from every second output
whose first output is `p`. -/
theorem exists_far_of_mul_lt (n k m : ℕ) (f : Fin m → (Fin n → Bool) → (Fin n → Bool) × (Fin k → Bool))
    (hm : m * (k + 1) < 2 ^ k) : ∃ (p : Fin n → Bool) (x : Fin k → Bool),
      ∀ i a, p = (f i a).1 → ¬ (∀ i' j', x i' ≠ (f i a).2 i' → x j' ≠ (f i a).2 j' → i' = j') := by
  obtain ⟨p, hp⟩ := Fintype.exists_card_fiber_le_of_card_le_mul
    (f := fun ia : Fin m × (Fin n → Bool) => (f ia.1 ia.2).1) (n := m)
    (by simp [Fintype.card_prod, Fintype.card_fin, mul_comm])
  set S := Finset.univ.filter fun ia : Fin m × (Fin n → Bool) => (f ia.1 ia.2).1 = p with hS
  set U := S.biUnion fun ia => Finset.univ.filter fun x : Fin k → Bool =>
    ∀ i' j', x i' ≠ (f ia.1 ia.2).2 i' → x j' ≠ (f ia.1 ia.2).2 j' → i' = j' with hU
  have hUcard : U.card ≤ S.card * (k + 1) :=
    Finset.card_biUnion_le_card_mul _ _ _ fun ia _ => near_ball_card_le k _
  have hlt : U.card < Fintype.card (Fin k → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc U.card ≤ S.card * (k + 1) := hUcard
      _ ≤ m * (k + 1) := Nat.mul_le_mul_right _ hp
      _ < 2 ^ k := hm
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := U) (t := Finset.univ) (by simpa using hlt)
  refine ⟨p, x, fun i a hpa hnear => hx ?_⟩
  exact Finset.mem_biUnion.mpr ⟨(i, a), by simp [hS, hpa], by simpa using hnear⟩

end OGrun2100

/-- Row d5b1f273ed45, statement unchanged: the counting lemma at `m = k`, with `k·(k+1) < 2^k` for `k ≥ 5`. -/
theorem t_d5b1f273ed45 : ∀ (n k : ℕ) (f : Fin k → (Fin n → Bool) → (Fin n → Bool) × (Fin k → Bool)),
  let near := fun (x y : Fin k → Bool) => ∀ i j, x i ≠ y i → x j ≠ y j → i = j
  5 ≤ k → ∃ (p : Fin n → Bool) (x : Fin k → Bool), ∀ i a, p = (f i a).1 → ¬ near x (f i a).2 := by
  intro n k f near hk
  exact OGrun2100.exists_far_of_mul_lt n k k f (OGrun2100.mul_succ_lt_two_pow k hk)

#print axioms OGrun2100.exists_far_of_mul_lt
#print axioms t_d5b1f273ed45

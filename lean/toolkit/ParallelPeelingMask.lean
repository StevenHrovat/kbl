import Mathlib

/-!
# ParallelPeelingMask (brick 2ls, pnp/2026-12-21-0053)

DMP / PDL frame:
- COUNT: grid `Fin n × Fin n` of cardinality `n * n`; round index `k : ℕ`; remaining omission mask
  `U k : Fin n → Fin n → Prop` (or `Finset (Fin n × Fin n)`); first-deletion rank `r a b := Nat.find ⟨K, hK a b⟩`.
- WHY-LINKS:
  1. (`peeling_antitone`: one-step retention `U (k+1) a b → U k a b` lifts to `k ≤ m → U m a b → U k a b` by induction) — phase yes (1.0)
  2. (`peeling_obstruction_survives`: any submask `D ≤ U 0` with two omissions per occupied row and column is preserved by every peeling pass) — phase yes (1.0)
  3. (`peeling_fixed_point_halts`, `peeling_fixed_point_obstruction`, `peeling_residual_greatest_obstruction`: once `U (k+1) = U k`, peeling halts forever and `U k` is the greatest obstruction submask of `U 0`) — phase yes (1.0)
  4. (`peeling_ranked_bound`: induction on `k` shows every survivor at round `k` satisfies `k ≤ r a b` under any valid ranking `r`) — phase yes (1.0)
  5. (`peeling_extract_ranking`, `peeling_ranked_iff_clears`: first deletion time `Nat.find` yields a valid ranking when peeling clears; conversely `sup r + 1` clears every ranked mask) — phase yes (1.0)
  6. (`peeling_finset_stabilizes`, `peeling_failure_obstruction`: any descending `Finset (Fin n × Fin n)` chain stabilizes by step `(U 0).card ≤ n * n`, so survival at `n * n` yields a nonempty obstruction `D = U k`) — phase yes (1.0)
- TICKS: `Nat.le_induction`, `Nat.find` / `Nat.find_spec` / `Nat.find_min` / `Nat.find_min'`, `Finset.sup`, `Finset.card_lt_card`.
- BREAK:
  - `peeling_obstruction_blocks_clearance`: on `n = 2` with the full 2×2 mask `U _ _ _ = True`, peeling never clears (clearance hypothesis is tight).
  - `peeling_stabilization_bound_tight`: on `n = 1` with `U 0 = {(0,0)}` and `U (k+1) = ∅`, stabilization occurs at `k = 1 = (U 0).card` and not at `k = 0` (`k ≤ (U 0).card` cannot be sharpened to `<`).

Matches OpenGoat pnp Yato & Seta (2003) Sudoku verifier parallel-peeling family (parent `44e867d94c52`):
tier-2 60p rows `6d12ceadb39f`, `fef2a0de39cd`, `07e035c7b71a`, `f900ba4231c0`, `a4f4a23f3d97`
and tier-1 30p rows `32e2da8e19bb`, `1dc53e151721`, `fa99bab293e1`, `d23cf21fd417`, `b1a3ff03ac48`.
Mathlib only; no hub imports.
-/

theorem peeling_antitone :
    ∀ (n : ℕ) (U : ℕ → Fin n → Fin n → Prop),
      (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) →
      ∀ k m, k ≤ m → ∀ a b, U m a b → U k a b := by
  intro n U hU k m hkm
  induction hkm with
  | refl => intro a b h; exact h
  | @step m _ ih =>
    intro a b hm
    exact ih a b ((hU m a b).mp hm).1

theorem peeling_obstruction_survives :
    ∀ (n : ℕ) (U : ℕ → Fin n → Fin n → Prop),
      (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) →
      ∀ D : Fin n → Fin n → Prop,
        (∀ a b, D a b → U 0 a b) →
        (∀ a b, D a b → (∃ c, c ≠ b ∧ D a c) ∧ (∃ d, d ≠ a ∧ D d b)) →
        ∀ k a b, D a b → U k a b := by
  intro n U hU D hD0 hD k
  induction k with
  | zero => exact hD0
  | succ k ih =>
    intro a b hab
    obtain ⟨⟨c, hcb, hac⟩, ⟨d, hda, hdb⟩⟩ := hD a b hab
    exact (hU k a b).mpr ⟨ih a b hab, ⟨c, hcb, ih a c hac⟩, ⟨d, hda, ih d b hdb⟩⟩

theorem peeling_fixed_point_halts :
    ∀ (n : ℕ) (U : ℕ → Fin n → Fin n → Prop),
      (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) →
      ∀ k, U (k + 1) = U k → ∀ m, k ≤ m → U m = U k := by
  intro n U hU k hfix m hkm
  induction hkm with
  | refl => rfl
  | @step m _ ih =>
    have hstep : U (m + 1) = U (k + 1) := by
      funext a b
      exact propext (by rw [hU m a b, hU k a b, ih])
    rw [hstep, hfix]

theorem peeling_fixed_point_obstruction :
    ∀ (n : ℕ) (U : ℕ → Fin n → Fin n → Prop),
      (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) →
      ∀ k, U (k + 1) = U k → ∀ a b, U k a b → (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b) := by
  intro n U hU k hfix a b hab
  have hab' : U (k + 1) a b := by simpa [hfix] using hab
  exact ((hU k a b).mp hab').2

theorem peeling_residual_greatest_obstruction :
    ∀ (n : ℕ) (U : ℕ → Fin n → Fin n → Prop),
      (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) →
      ∀ k, U (k + 1) = U k → ∀ a b,
        U k a b ↔
          ∃ D : Fin n → Fin n → Prop,
            D a b ∧ (∀ i j, D i j → U 0 i j) ∧
            (∀ a b, D a b → (∃ c, c ≠ b ∧ D a c) ∧ (∃ d, d ≠ a ∧ D d b)) := by
  intro n U hU k hfix a b
  constructor
  · intro hab
    exact ⟨U k, hab,
      fun i j hij => peeling_antitone n U hU 0 k (Nat.zero_le k) i j hij,
      peeling_fixed_point_obstruction n U hU k hfix⟩
  · rintro ⟨D, hab, hD0, hD⟩
    exact peeling_obstruction_survives n U hU D hD0 hD k a b hab

theorem peeling_ranked_bound :
    ∀ (n : ℕ) (U : ℕ → Fin n → Fin n → Prop),
      (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) →
      ∀ r : Fin n → Fin n → ℕ,
        (∀ a b, U 0 a b →
          (∀ c, c ≠ b → U 0 a c → r a c + 1 ≤ r a b) ∨
          (∀ d, d ≠ a → U 0 d b → r d b + 1 ≤ r a b)) →
        ∀ k a b, U k a b → k ≤ r a b := by
  intro n U hU r hr k
  induction k with
  | zero => intro a b _; exact Nat.zero_le _
  | succ k ih =>
    intro a b hab
    obtain ⟨hUk, ⟨c, hcb, hUc⟩, ⟨d, hda, hUd⟩⟩ := (hU k a b).mp hab
    have h0ab : U 0 a b := peeling_antitone n U hU 0 k (Nat.zero_le k) a b hUk
    rcases hr a b h0ab with hrow | hcol
    · have h0ac : U 0 a c := peeling_antitone n U hU 0 k (Nat.zero_le k) a c hUc
      have hkc : k ≤ r a c := ih a c hUc
      have hrc : r a c + 1 ≤ r a b := hrow c hcb h0ac
      omega
    · have h0db : U 0 d b := peeling_antitone n U hU 0 k (Nat.zero_le k) d b hUd
      have hkd : k ≤ r d b := ih d b hUd
      have hrd : r d b + 1 ≤ r a b := hcol d hda h0db
      omega

theorem peeling_extract_ranking :
    ∀ (n : ℕ) (U : ℕ → Fin n → Fin n → Prop),
      (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) →
      (∃ k, ∀ a b, ¬ U k a b) →
      ∃ r : Fin n → Fin n → ℕ,
        (∀ a b, U 0 a b →
          (∀ c, c ≠ b → U 0 a c → r a c + 1 ≤ r a b) ∨
          (∀ d, d ≠ a → U 0 d b → r d b + 1 ≤ r a b)) := by
  classical
  intro n U hU ⟨K, hK⟩
  let r : Fin n → Fin n → ℕ := fun a b => Nat.find (⟨K, hK a b⟩ : ∃ k, ¬ U k a b)
  refine ⟨r, fun a b h0ab => ?_⟩
  have hspec : ¬ U (r a b) a b := Nat.find_spec (⟨K, hK a b⟩ : ∃ k, ¬ U k a b)
  have hrpos : 0 < r a b := by
    by_contra h0
    have hreq : r a b = 0 := by omega
    rw [hreq] at hspec
    exact hspec h0ab
  let m : ℕ := r a b - 1
  have hm1 : m + 1 = r a b := by omega
  have hmlt : m < r a b := by omega
  have hUm : U m a b := by
    by_contra hnm
    exact Nat.find_min (⟨K, hK a b⟩ : ∃ k, ¬ U k a b) hmlt hnm
  have hnUm1 : ¬ U (m + 1) a b := by simpa [hm1] using hspec
  have hnotboth : ¬ ((∃ c, c ≠ b ∧ U m a c) ∧ (∃ d, d ≠ a ∧ U m d b)) := by
    intro hboth
    exact hnUm1 ((hU m a b).mpr ⟨hUm, hboth.1, hboth.2⟩)
  by_cases hrow : ∃ c, c ≠ b ∧ U m a c
  · right
    intro d hda _
    have hnd : ¬ U m d b := fun hUd => hnotboth ⟨hrow, ⟨d, hda, hUd⟩⟩
    have hle : r d b ≤ m := Nat.find_min' (⟨K, hK d b⟩ : ∃ k, ¬ U k d b) hnd
    omega
  · left
    intro c hcb _
    have hnc : ¬ U m a c := fun hUc => hrow ⟨c, hcb, hUc⟩
    have hle : r a c ≤ m := Nat.find_min' (⟨K, hK a c⟩ : ∃ k, ¬ U k a c) hnc
    omega

theorem peeling_ranked_iff_clears :
    ∀ (n : ℕ) (U : ℕ → Fin n → Fin n → Prop),
      (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) →
      ((∃ r : Fin n → Fin n → ℕ,
        (∀ a b, U 0 a b →
          (∀ c, c ≠ b → U 0 a c → r a c + 1 ≤ r a b) ∨
          (∀ d, d ≠ a → U 0 d b → r d b + 1 ≤ r a b))) ↔
       (∃ k, ∀ a b, ¬ U k a b)) := by
  intro n U hU
  constructor
  · rintro ⟨r, hr⟩
    let M : ℕ := (Finset.univ : Finset (Fin n × Fin n)).sup (fun p => r p.1 p.2)
    refine ⟨M + 1, fun a b hab => ?_⟩
    have hbound : M + 1 ≤ r a b := peeling_ranked_bound n U hU r hr (M + 1) a b hab
    have hle : r a b ≤ M :=
      Finset.le_sup (f := fun p : Fin n × Fin n => r p.1 p.2) (Finset.mem_univ (a, b))
    omega
  · exact peeling_extract_ranking n U hU

theorem peeling_finset_stabilizes :
    ∀ (n : ℕ) (U : ℕ → Finset (Fin n × Fin n)),
      (∀ k, U (k + 1) ⊆ U k) →
      ∃ k, k ≤ (U 0).card ∧ U (k + 1) = U k := by
  intro n U hsub
  by_contra hno
  have hlt : ∀ k, k ≤ (U 0).card → (U (k + 1)).card + 1 ≤ (U k).card := by
    intro k hk
    have hne : U (k + 1) ≠ U k := fun heq => hno ⟨k, hk, heq⟩
    have hss : U (k + 1) ⊂ U k := ssubset_iff_subset_ne.mpr ⟨hsub k, hne⟩
    exact Finset.card_lt_card hss
  have hdec : ∀ k, k ≤ (U 0).card + 1 → (U k).card + k ≤ (U 0).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk0 : k ≤ (U 0).card := by omega
      have h1 := ih (by omega)
      have h2 := hlt k hk0
      omega
  have hcontra := hdec ((U 0).card + 1) (le_refl _)
  omega

theorem peeling_failure_obstruction :
    ∀ (n : ℕ) (U : ℕ → Fin n → Fin n → Prop),
      (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) →
      (∃ a b, U (n * n) a b) →
      ∃ D : Fin n → Fin n → Prop,
        (∃ a b, D a b) ∧
        (∀ a b, D a b → U 0 a b) ∧
        (∀ a b, D a b → (∃ c, c ≠ b ∧ D a c) ∧ (∃ d, d ≠ a ∧ D d b)) := by
  classical
  intro n U hU ⟨a0, b0, hnn⟩
  let S : ℕ → Finset (Fin n × Fin n) :=
    fun k => Finset.univ.filter (fun p : Fin n × Fin n => U k p.1 p.2)
  have hSsub : ∀ k, S (k + 1) ⊆ S k := by
    intro k p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ((hU k p.1 p.2).mp hp).1
  obtain ⟨k, hk, hSfix⟩ := peeling_finset_stabilizes n S hSsub
  have hcard : (S 0).card ≤ n * n := by
    calc (S 0).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
      _ = n * n := by simp [Fintype.card_prod, Fintype.card_fin]
  have hknn : k ≤ n * n := le_trans hk hcard
  have hUfix : U (k + 1) = U k := by
    funext a b
    apply propext
    have hmem : (a, b) ∈ S (k + 1) ↔ (a, b) ∈ S k := by rw [hSfix]
    simpa [S] using hmem
  refine ⟨U k, ⟨a0, b0, peeling_antitone n U hU k (n * n) hknn a0 b0 hnn⟩,
    fun a b hab => peeling_antitone n U hU 0 k (Nat.zero_le k) a b hab,
    peeling_fixed_point_obstruction n U hU k hUfix⟩

/-- BREAK 1: a 2×2 all-true mask is a nonempty obstruction, so parallel peeling never clears it. -/
theorem peeling_obstruction_blocks_clearance :
    let U : ℕ → Fin 2 → Fin 2 → Prop := fun _ _ _ => True
    (∀ k a b, U (k + 1) a b ↔ U k a b ∧ (∃ c, c ≠ b ∧ U k a c) ∧ (∃ d, d ≠ a ∧ U k d b)) ∧
    ¬ ∃ k, ∀ a b, ¬ U k a b := by
  constructor
  · intro k a b
    simp only [true_iff, true_and]
    constructor
    · refine ⟨⟨1 - b.val, by omega⟩, ?_, trivial⟩
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    · refine ⟨⟨1 - a.val, by omega⟩, ?_, trivial⟩
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
  · rintro ⟨k, hk⟩
    exact hk ⟨0, by omega⟩ ⟨0, by omega⟩ trivial

/-- BREAK 2: for `n = 1` with `U 0 = {(0,0)}` and `U (k+1) = ∅`, stabilization holds at `k = 1 = (U 0).card` and not at `k = 0`. -/
theorem peeling_stabilization_bound_tight :
    let U : ℕ → Finset (Fin 1 × Fin 1) := fun k => if k = 0 then {(⟨0, by omega⟩, ⟨0, by omega⟩)} else ∅
    (∀ k, U (k + 1) ⊆ U k) ∧ U 1 ≠ U 0 ∧ (U 0).card = 1 ∧ U 2 = U 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    cases k <;> simp
  · intro h
    have hcard : (if 1 = 0 then ({(⟨0, by omega⟩, ⟨0, by omega⟩)} : Finset (Fin 1 × Fin 1)) else ∅).card =
        (if 0 = 0 then ({(⟨0, by omega⟩, ⟨0, by omega⟩)} : Finset (Fin 1 × Fin 1)) else ∅).card :=
      congrArg Finset.card h
    simp at hcard
  · simp
  · simp

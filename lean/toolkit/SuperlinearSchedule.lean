import Mathlib

/-! SuperlinearSchedule: a monotone unbounded height schedule under any superlinear budget, and the cumulative
padding bound of pnp row 8503e88410e1 (council pnp/2026-12-12-2347, run-2342, Entropy). Created with AI assistance.
Need evidence [R]: pnp row 8503e88410e1 (lead-not-equal, L3 120p) asks "Prove the full schedule and cumulative bound
for arbitrary irregular superlinear padding"; its FEEDS line: "Decide whether concentrated commitments can exhaust a
future oracle row under irregular superlinear padding." `t_8503e88410e1` is that row's statement, unchanged (no
open-in prefix on the row). `superlinear_schedule` is the reusable first half (the schedule alone). -/

/-- The schedule brick: for any `r` that eventually dominates every line `n * k`, the height
`h m = Nat.findGreatest (fun k => ∀ n ≥ m, n * k ≤ r n) m` is nondecreasing, unbounded and keeps `m * h m ≤ r m`
at every `m` (not only eventually). -/
theorem superlinear_schedule (r : ℕ → ℕ) (hr : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, n*k ≤ r n) :
    ∃ h : ℕ → ℕ, (∀ i j : ℕ, i ≤ j → h i ≤ h j) ∧ (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ≤ h n) ∧
      (∀ m : ℕ, m*h m ≤ r m) := by
  classical
  let P : ℕ → ℕ → Prop := fun m k => ∀ n ≥ m, n * k ≤ r n
  refine ⟨fun m => Nat.findGreatest (P m) m, ?_, ?_, ?_⟩
  · intro i j hij
    exact Nat.findGreatest_mono (fun k hk n hn => hk n (le_trans hij hn)) hij
  · intro k
    obtain ⟨N, hN⟩ := hr k
    refine ⟨max k N, fun n hn => ?_⟩
    exact Nat.le_findGreatest (le_trans (le_max_left _ _) hn)
      (fun n' hn' => hN n' (le_trans (le_max_right _ _) (le_trans hn hn')))
  · intro m
    exact Nat.findGreatest_spec (P := P m) (Nat.zero_le m) (fun n _ => by simp) m le_rfl

/- Pre-solve for pnp row 8503e88410e1 (staged in council og-neon ready/pnp/), same text as the staged file below
this line. -/
/- Pre-solve for pnp row 8503e88410e1 (council run-2342, pnp/2026-12-12-2347). Created with AI assistance.
English: for every superlinear r (each linear k*n is eventually below r n) there is a nondecreasing unbounded
height schedule h with m * h m <= r m everywhere, and every padding sum S with S 0 = 8 and
S (n+1) = S n + 8 * 4^(n+1) * 2^((n+1)*(h (n+1) - 4)) is eventually below 2^(r m) / 3.
DMP frame (COUNT): h m = the greatest k <= m whose line n*k stays under r n from m on (Nat.findGreatest);
the sum has m terms, each at most 8 * 4^m * 2^(m*(h m - 4)), so 3 S m <= 24 + 24 m 4^m 2^e with e + 4m <= r m.
WHY-LINKS: monotone (the predicate only weakens as m grows); unbounded (k <= h n once n >= max k N_k);
m * h m <= r m (findGreatest meets its predicate at n = m); final inequality from 48 m < 4^m for m >= 5.
TICKS: one induction for the sum bound, one for 48 m < 4^m, one case split on h m >= 4 (truncated minus).
BREAK: the schedule cannot be taken as large as r m / m pointwise without losing monotonicity; and if the
bound used 2^(r m) with r only linear (k fixed) the 4^m * 4^m slack would be missing: superlinearity at k = 4
is exactly what pays for the 4^(n+1) factor and the 16^m margin. -/

theorem t_8503e88410e1 : ∀ r : ℕ → ℕ, (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, n*k ≤ r n) → ∃ h : ℕ → ℕ, (∀ i j : ℕ, i ≤ j → h i ≤ h j) ∧ (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ≤ h n) ∧ (∀ m : ℕ, m*h m ≤ r m) ∧ (∀ S : ℕ → ℕ, (S 0 = 8) → (∀ n : ℕ, S (n+1) = S n + 8 * 4^(n+1) * 2^((n+1)*(h (n+1)-4))) → ∃ N : ℕ, ∀ m ≥ N, 3*S m < 2^r m) := by
  classical
  intro r hr
  let P : ℕ → ℕ → Prop := fun m k => ∀ n ≥ m, n * k ≤ r n
  let h : ℕ → ℕ := fun m => Nat.findGreatest (P m) m
  have hmono : ∀ i j : ℕ, i ≤ j → h i ≤ h j := by
    intro i j hij
    exact Nat.findGreatest_mono (fun k hk n hn => hk n (le_trans hij hn)) hij
  have hspec : ∀ m : ℕ, P m (h m) :=
    fun m => Nat.findGreatest_spec (P := P m) (Nat.zero_le m) (fun n _ => by simp)
  have hle : ∀ m : ℕ, m * h m ≤ r m := fun m => hspec m m le_rfl
  refine ⟨h, hmono, ?_, hle, ?_⟩
  · intro k
    obtain ⟨N, hN⟩ := hr k
    refine ⟨max k N, fun n hn => ?_⟩
    exact Nat.le_findGreatest (le_trans (le_max_left _ _) hn)
      (fun n' hn' => hN n' (le_trans (le_max_right _ _) (le_trans hn hn')))
  · intro S hS0 hSs
    have bound : ∀ m : ℕ, S m ≤ 8 + 8 * m * (4 ^ m * 2 ^ (m * (h m - 4))) := by
      intro m
      induction m with
      | zero => simp [hS0]
      | succ m ih =>
        have key : 4 ^ m * 2 ^ (m * (h m - 4)) ≤ 4 ^ (m + 1) * 2 ^ ((m + 1) * (h (m + 1) - 4)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
            (Nat.pow_le_pow_right (by norm_num)
              (Nat.mul_le_mul (Nat.le_succ m) (Nat.sub_le_sub_right (hmono m (m + 1) (Nat.le_succ m)) 4)))
        have hmul := Nat.mul_le_mul_left (8 * m) key
        rw [hSs m]
        have e1 : 8 * 4 ^ (m + 1) * 2 ^ ((m + 1) * (h (m + 1) - 4))
            = 8 * (4 ^ (m + 1) * 2 ^ ((m + 1) * (h (m + 1) - 4))) := by ring
        have e2 : 8 * (m + 1) * (4 ^ (m + 1) * 2 ^ ((m + 1) * (h (m + 1) - 4)))
            = 8 * m * (4 ^ (m + 1) * 2 ^ ((m + 1) * (h (m + 1) - 4)))
              + 8 * (4 ^ (m + 1) * 2 ^ ((m + 1) * (h (m + 1) - 4))) := by ring
        rw [e1, e2]
        omega
    have grow : ∀ m : ℕ, 5 ≤ m → 48 * m < 4 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ]
        omega
    obtain ⟨N4, hN4⟩ := hr 4
    refine ⟨max 5 N4, fun m hm => ?_⟩
    have hm5 : 5 ≤ m := le_trans (le_max_left _ _) hm
    have hr4 : m * 4 ≤ r m := hN4 m (le_trans (le_max_right _ _) hm)
    have he : m * (h m - 4) + m * 4 ≤ r m := by
      rcases Nat.lt_or_ge (h m) 4 with h4 | h4
      · have : h m - 4 = 0 := by omega
        rw [this, Nat.mul_zero, Nat.zero_add]; exact hr4
      · have : m * (h m - 4) + m * 4 = m * h m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel h4]
        rw [this]; exact hle m
    set X := 2 ^ (m * (h m - 4)) with hX
    set Y := (4 : ℕ) ^ m with hY
    have hYY : Y * Y = 2 ^ (m * 4) := by
      rw [hY, ← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1; ring
    have htop : X * (Y * Y) ≤ 2 ^ r m := by
      rw [hYY, hX, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) he
    have hXpos : 1 ≤ X := Nat.one_le_two_pow
    have hYg : 48 * m < Y := grow m hm5
    have hb := bound m
    have hYpos : 1 ≤ Y := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 48 * m * (Y * X) < Y * (Y * X) :=
      Nat.mul_lt_mul_of_pos_right hYg (Nat.mul_pos (by omega) (by omega))
    have h2 : 1 ≤ m * (Y * X) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    have e3 : X * (Y * Y) = Y * (Y * X) := by ring
    have e4 : 48 * m * (Y * X) = 48 * (m * (Y * X)) := by ring
    have e5 : 8 * m * (Y * X) = 8 * (m * (Y * X)) := by ring
    have hb' : S m ≤ 8 + 8 * (m * (Y * X)) := by rw [← e5]; exact hb
    rw [e4] at h1
    rw [e3] at htop
    omega

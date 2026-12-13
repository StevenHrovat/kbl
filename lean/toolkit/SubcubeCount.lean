import Mathlib

/-! # SubcubeCount: counting Boolean subcubes, and polynomial overhead under the binary length

Council hunt/2026-12-13-0123 (run-0122, Entropy executor). Created with AI assistance.
Need evidence [R]: pnp rows fecece12f66a and 160a9fe30d60 (feeding e39d337b2282, "decide when subcube queries attain
the adaptive OR lower bound of 8332d977feda on the multilinear extension") and 163a7b38d9a8 (feeding 753ac3a1fb98,
"convert the linked Andreev bound ... into a padded lower bound"), og show 01:25 CET; statements copied byte for byte.
The three theorems are the leancheck-PASS pre-solves of those rows (ready/hunt/), unchanged.

* `t_fecece12f66a`: vertices of {0,1}^n agreeing with c outside the first k coordinates: exactly 2^k.
* `t_160a9fe30d60`: representatives with the first k coordinates zeroed: exactly 2^(n-k).
* `t_163a7b38d9a8`: for all A d, eventually A*(k+1)^d <= 2^k.

Method (COUNT): the two subcube sets are product boxes `Fintype.piFinset`, so `Fintype.card_piFinset` makes each
count a product of 1s and 2s; the first k coordinates are the image of `Fin.castLEEmb`. The overhead bound is
Mathlib `tendsto_pow_const_div_const_pow_of_one_lt` shifted by one. DMP gloss [S], a reading, not a claim:
a subcube is a vBox-shaped region only in the informal sense; vBox has no written definition (Q-deskhunt-003).
-/

theorem t_fecece12f66a : ∀ (n k : ℕ) (c : (Fin n → Bool)), k ≤ n → (∑ x : (Fin n → Bool), if (∀ i : Fin n, k ≤ i.val → x i = c i) then (1 : ℕ) else 0) = 2 ^ k := by
  classical
  intro n k c hk
  rw [Finset.sum_boole]
  have hset : (Finset.univ.filter fun x : Fin n → Bool => ∀ i : Fin n, k ≤ i.val → x i = c i)
      = Fintype.piFinset (fun i : Fin n => if k ≤ i.val then ({c i} : Finset Bool) else Finset.univ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · simp [h i hi]
      · simp
    · intro h i hi
      have := h i
      simp only [hi, ↓reduceIte] at this
      simpa using this
  rw [hset, Fintype.card_piFinset]
  have hprod : ∀ i : Fin n, (if k ≤ i.val then ({c i} : Finset Bool) else Finset.univ).card
      = if i.val < k then 2 else 1 := by
    intro i
    split_ifs with h1 h2 h2 <;> first | omega | simp
  simp only [hprod]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have : (Finset.univ.filter fun i : Fin n => i.val < k) = Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨i.val, h⟩, rfl⟩
    · rintro ⟨j, rfl⟩; simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rfl

theorem t_160a9fe30d60 : ∀ (n k : ℕ), k ≤ n → (∑ c : (Fin n → Bool), if (∀ i : Fin n, i.val < k → c i = false) then (1 : ℕ) else 0) = 2 ^ (n - k) := by
  classical
  intro n k hk
  rw [Finset.sum_boole]
  have hset : (Finset.univ.filter fun c : Fin n → Bool => ∀ i : Fin n, i.val < k → c i = false)
      = Fintype.piFinset (fun i : Fin n => if i.val < k then ({false} : Finset Bool) else Finset.univ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · simp [h i hi]
      · simp
    · intro h i hi
      have := h i
      simp only [hi, ↓reduceIte] at this
      simpa using this
  rw [hset, Fintype.card_piFinset]
  have hprod : ∀ i : Fin n, (if i.val < k then ({false} : Finset Bool) else Finset.univ).card
      = if i.val < k then 1 else 2 := by
    intro i
    split_ifs <;> simp
  simp only [hprod]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hc : (Finset.univ.filter fun i : Fin n => ¬ i.val < k).card + (Finset.univ.filter fun i : Fin n => i.val < k).card = n := by
    rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.univ.filter fun i : Fin n => i.val < k) = Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨i.val, h⟩, rfl⟩
    · rintro ⟨j, rfl⟩; simp
  rw [h2, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
  have h3 : (Finset.univ.filter fun i : Fin n => ¬ i.val < k).card = n - k := by omega
  rw [h3]
  rfl

theorem t_163a7b38d9a8 : ∀ A d : ℕ, ∃ t : ℕ, ∀ k : ℕ, t ≤ k → A*(k+1)^d ≤ 2^k := by
  intro A d
  have h1 : Filter.Tendsto (fun n : ℕ => ((n:ℝ))^d / (2:ℝ)^n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num)
  have h2 : Filter.Tendsto (fun k : ℕ => (((k+1:ℕ):ℝ))^d / (2:ℝ)^(k+1)) Filter.atTop (nhds 0) :=
    h1.comp (Filter.tendsto_add_atTop_nat 1)
  have hpos : (0:ℝ) < 1 / (2 * ((A:ℝ) + 1)) := by positivity
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 (h2.eventually (gt_mem_nhds hpos))
  refine ⟨t, fun k hk => ?_⟩
  have hk' := ht k hk
  have hb : (0:ℝ) ≤ (((k+1:ℕ):ℝ))^d := by positivity
  have h2pos : (0:ℝ) < (2:ℝ)^(k+1) := by positivity
  rw [div_lt_iff₀ h2pos] at hk'
  have e : (1 / (2 * ((A:ℝ) + 1))) * (2:ℝ)^(k+1) = (2:ℝ)^k / ((A:ℝ)+1) := by
    rw [pow_succ]; field_simp
  rw [e, lt_div_iff₀ (by positivity)] at hk'
  have : ((A:ℝ)) * (((k+1:ℕ):ℝ))^d ≤ (2:ℝ)^k := by nlinarith
  exact_mod_cast this

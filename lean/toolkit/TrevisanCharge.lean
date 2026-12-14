import Mathlib

/-! Trevisan (2009) MAX-CUT auxiliary rows under parent 82c0f2ea4d2e: c96dc06a56e3, 722f699abbca, c588c8b69353,
76689e94da52, 37ce982bded1, 2f103dc006e8, 3efd7b8a60ef, aaf3299d65cc, 0be66ec570bd (pnp hub; pnp desk,
council run-0310-1214, pnp/2026-12-14-0311, Celestia executor, no worker ask). Created with AI assistance.
English: in the rows' recursive threshold scan, every winning round assigns both endpoints of some positive-weight
edge whose endpoints got opposite signs; those endpoints touch no later edge, so the winning rounds number at most
p/2 (p = endpoints of positive edges) and at most the total of any fractional vertex cover of the assigned
crossing edges; hence the first losing round T exists with T ≤ L, the work sum is at most (L+1)·m·(...), and after
T the edge set is frozen with the removed weight telescoping.
DMP frame. COUNT: one scan fold (`fold_rec`: every kept record is a prefix record of the descending threshold list),
one witness edge per winning round (`scan_win`, `win_B`), two endpoints per witness, pairwise disjoint across rounds
(`gone`). WHY-LINKS: winning means the J prefix sum is positive; J sums ±w over edges with lo ≥ threshold
(`swap_sum`, `lo_mem`), so some positive crossing edge sits at or above the threshold and both its endpoints are
assigned; assigned endpoints leave every later edge set (the filter R), so r drops by 2 per round and the cover
pays at least 1 per round on disjoint pairs. TICKS: `fold_rec`, `filter_split`, `scan_win`, `win_B`, `gone`,
`rounds_le` (the charge, row 722f699abbca), `exists_stop` (Nat.find; row 2f103dc006e8), `key_c96` (work bound),
`key_c588` (freeze + telescoping), `win_iff` (76689e94da52), `pairs_le` (37ce982bded1), `late_lose`
(3efd7b8a60ef), `B_sub_G` (aaf3299d65cc), `freeze_B` (0be66ec570bd). BREAK first: with negative weights allowed the J sum could be positive through a
non-crossing edge and the witness would fail (the rows assume 0 ≤ w on E); if the threshold list were not
strictly descending a record could see a partial threshold class and the prefix/filter identity breaks
(`sort_strict` rules this out). The proof uses the rows' own definitions unchanged (top-level copies, bridged by
`exact`); no statement changed. -/

namespace OGrun0310Trevisan

set_option linter.unusedSectionVars false

noncomputable section

open Finset

/-! ## The scan fold -/

def stepD (P J : ℝ → ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (z.1 + P t, z.2 + P t + J t)
def okD (r : ℝ × ℝ × ℝ) : Bool := decide (0 < r.1 ∧ 0 < r.2.1)
def pickD (r t : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r
def pushD (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) : Option (ℝ × ℝ × ℝ) :=
  if okD r then some (pickD (o.getD r) r) else o
def runD (P J : ℝ → ℝ) (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ) :=
  let z := stepD P J h.1 t; (z, pushD h.2 (t,z))

theorem pick_cases (r t : ℝ × ℝ × ℝ) : pickD r t = r ∨ pickD r t = t := by
  unfold pickD; split_ifs <;> simp

theorem push_cases (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) : pushD o r = o ∨ pushD o r = some r := by
  unfold pushD
  split_ifs
  · cases o with
    | none => rcases pick_cases r r with h | h <;> simp [h]
    | some q => rcases pick_cases q r with h | h <;> simp [h]
  · left; rfl

/-- Every record the scan keeps is a prefix record: its second-minus-first sum is the `J` sum over the prefix
of the threshold list up to and including its own threshold. -/
theorem fold_rec (P J : ℝ → ℝ) (l : List ℝ) : ∀ (acc : ℝ × ℝ) (o : Option (ℝ × ℝ × ℝ)),
    (l.foldl (runD P J) (acc, o)).2 = o ∨ ∃ pre t post, l = pre ++ t :: post ∧ ∃ z : ℝ × ℝ,
      (l.foldl (runD P J) (acc, o)).2 = some (t, z) ∧ z.2 - z.1 = acc.2 - acc.1 + ((pre ++ [t]).map J).sum := by
  induction l with
  | nil => intro acc o; left; rfl
  | cons t l ih =>
    intro acc o
    rw [List.foldl_cons]
    have hrun : runD P J (acc, o) t = (stepD P J acc t, pushD o (t, stepD P J acc t)) := rfl
    rw [hrun]
    rcases ih (stepD P J acc t) (pushD o (t, stepD P J acc t)) with h | ⟨pre, t', post, hl, z, hz, hd⟩
    · rw [h]
      rcases push_cases o (t, stepD P J acc t) with h2 | h2
      · left; exact h2
      · right
        refine ⟨[], t, l, rfl, stepD P J acc t, h2, ?_⟩
        simp [stepD]; ring
    · right
      refine ⟨t :: pre, t', post, by rw [hl]; rfl, z, hz, ?_⟩
      rw [hd]; simp [stepD]; ring

theorem filter_split (pre post : List ℝ) (t : ℝ) (h : List.Pairwise (· > ·) (pre ++ t :: post)) :
    (pre ++ t :: post).filter (fun x => decide (t ≤ x)) = pre ++ [t] := by
  rw [List.pairwise_append] at h
  obtain ⟨_, h2, h3⟩ := h
  rw [List.pairwise_cons] at h2
  rw [List.filter_append, List.filter_cons]
  have e1 : pre.filter (fun x => decide (t ≤ x)) = pre := by
    rw [List.filter_eq_self]
    intro x hx
    have := h3 x hx t (by simp)
    simp only [decide_eq_true_eq]; exact le_of_lt this
  have e2 : post.filter (fun x => decide (t ≤ x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    have := h2.1 y hy
    simp only [decide_eq_true_eq, not_le]; exact this
  rw [e1, e2]; simp

/-! ## The scan over an edge set -/

section scan
variable {V I : Type} [DecidableEq V] [DecidableEq I]

def ZD (a b : I → V) (x : V → ℝ) (E : Finset I) : Finset ℝ :=
  (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2))
def loD (a b : I → V) (x : V → ℝ) (i : I) : ℝ := min (x (a i)^2) (x (b i)^2)
def hiD (a b : I → V) (x : V → ℝ) (i : I) : ℝ := max (x (a i)^2) (x (b i)^2)
def PD (a b : I → V) (w : I → ℝ) (x : V → ℝ) (E : Finset I) (t : ℝ) : ℝ :=
  ∑ i ∈ E, if hiD a b x i = t then w i else 0
def gD (a b : I → V) (w : I → ℝ) (x : V → ℝ) (i : I) : ℝ :=
  if decide (0 ≤ x (a i)) = decide (0 ≤ x (b i)) then -w i else w i
def JD (a b : I → V) (w : I → ℝ) (x : V → ℝ) (E : Finset I) (t : ℝ) : ℝ :=
  ∑ i ∈ E, if loD a b x i = t then gD a b w x i else 0
def scanD (a b : I → V) (w : I → ℝ) (x : V → ℝ) (E : Finset I) : Option (ℝ × ℝ × ℝ) :=
  (((ZD a b x E).sort (· ≥ ·)).foldl (runD (PD a b w x E) (JD a b w x E)) ((0,0), none)).2

theorem sort_strict (Z : Finset ℝ) : List.Pairwise (· > ·) (Z.sort (· ≥ ·)) := by
  have h1 := Finset.pairwise_sort Z (fun x1 x2 : ℝ => x1 ≥ x2)
  have h2 := Finset.sort_nodup Z (fun x1 x2 : ℝ => x1 ≥ x2)
  exact (h1.and h2).imp fun ⟨p, q⟩ => lt_of_le_of_ne p (Ne.symm q)

theorem list_finset_sum (l : List ℝ) (hl : l.Nodup) (f : ℝ → ℝ) (t : ℝ) :
    ((l.filter (fun x => decide (t ≤ x))).map f).sum = ∑ x ∈ l.toFinset.filter (fun x => t ≤ x), f x := by
  rw [← List.sum_toFinset f (hl.filter _), List.toFinset_filter]
  simp

omit [DecidableEq V] [DecidableEq I] in
theorem lo_mem (a b : I → V) (x : V → ℝ) (E : Finset I) (i : I) (hi : i ∈ E) : loD a b x i ∈ ZD a b x E := by
  unfold loD ZD
  rcases min_choice (x (a i)^2) (x (b i)^2) with h | h <;> rw [h] <;> simp only [mem_union, mem_image]
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

omit [DecidableEq V] [DecidableEq I] in
theorem swap_sum (a b : I → V) (w : I → ℝ) (x : V → ℝ) (E : Finset I) (t : ℝ) :
    ∑ t' ∈ (ZD a b x E).filter (fun x => t ≤ x), JD a b w x E t' =
      ∑ i ∈ E, if t ≤ loD a b x i then gD a b w x i else 0 := by
  unfold JD
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_filter, lo_mem a b x E i hi]

/-- A winning scan record exhibits a positive crossing edge with both endpoints at or above the threshold. -/
theorem scan_win (a b : I → V) (w : I → ℝ) (x : V → ℝ) (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i)
    (t : ℝ) (z : ℝ × ℝ) (h : scanD a b w x E = some (t, z)) (hz : z.1 < z.2) :
    ∃ i ∈ E, 0 < w i ∧ decide (0 ≤ x (a i)) ≠ decide (0 ≤ x (b i)) ∧ t ≤ x (a i)^2 ∧ t ≤ x (b i)^2 := by
  unfold scanD at h
  set l := (ZD a b x E).sort (· ≥ ·) with hl
  rcases fold_rec (PD a b w x E) (JD a b w x E) l (0,0) none with h0 | ⟨pre, t', post, hsplit, z', hz', hd⟩
  · rw [h0] at h; exact absurd h (by simp)
  rw [hz'] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hstrict := sort_strict (ZD a b x E)
  rw [← hl, hsplit] at hstrict
  have hf := filter_split pre post t' hstrict
  rw [← hsplit] at hf
  have hpos : 0 < ((l.filter (fun y => decide (t' ≤ y))).map (JD a b w x E)).sum := by
    rw [hf]; simp at hd ⊢; linarith
  rw [list_finset_sum l (Finset.sort_nodup _ _) _ t', hl, Finset.sort_toFinset, swap_sum] at hpos
  have hpos' : ∑ i ∈ E, (0:ℝ) < ∑ i ∈ E, (if t' ≤ loD a b x i then gD a b w x i else 0) := by simpa using hpos
  obtain ⟨i, hi, hlt⟩ := Finset.exists_lt_of_sum_lt hpos'
  refine ⟨i, hi, ?_⟩
  split_ifs at hlt with hle
  · unfold gD at hlt
    split_ifs at hlt with hc
    · linarith [hw i hi]
    · unfold loD at hle
      exact ⟨hlt, hc, le_trans hle (min_le_left _ _), le_trans hle (min_le_right _ _)⟩
  · exact absurd hlt (lt_irrefl 0)

end scan

/-! ## Rounds -/

section rounds
variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ)

def winD (H : Finset I) : Bool :=
  match scanD a b w (Y H) H with | none => false | some z => decide (z.2.1 < z.2.2)
def sD (H : Finset I) (v : V) : Bool :=
  match scanD a b w (Y H) H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)
def RD (F : Finset I) : Finset I := F.filter (fun i => sD a b w Y F (a i) = false ∧ sD a b w Y F (b i) = false)
def FD (E : Finset I) (j : ℕ) : Finset I := (RD a b w Y)^[j] E
def UD (H : Finset I) : Finset V := H.image a ∪ H.image b
def PPD (E : Finset I) (j : ℕ) : Finset I := (FD a b w Y E j).filter (fun i => 0 < w i)
def AD (E : Finset I) (j : ℕ) : Finset V := UD a b (PPD a b w Y E j)
def BD (E : Finset I) (j : ℕ) : Finset I :=
  (PPD a b w Y E j).filter (fun i => decide (0 ≤ Y (FD a b w Y E j) (a i)) ≠ decide (0 ≤ Y (FD a b w Y E j) (b i)) ∧
    sD a b w Y (FD a b w Y E j) (a i) = true ∧ sD a b w Y (FD a b w Y E j) (b i) = true)
def GD (E : Finset I) : Finset I :=
  (Finset.range ((AD a b w Y E 0).card / 2 + 1)).biUnion (BD a b w Y E)

theorem win_B (H : Finset I) (hw : ∀ i ∈ H, 0 ≤ w i) (h : winD a b w Y H = true) :
    ∃ i ∈ H, 0 < w i ∧ decide (0 ≤ Y H (a i)) ≠ decide (0 ≤ Y H (b i)) ∧
      sD a b w Y H (a i) = true ∧ sD a b w Y H (b i) = true := by
  unfold winD at h
  cases hs : scanD a b w (Y H) H with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some r =>
    obtain ⟨t, z⟩ := r
    rw [hs] at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨i, hi, hwi, hc, ha, hb⟩ := scan_win a b w (Y H) H hw t z hs h
    refine ⟨i, hi, hwi, hc, ?_, ?_⟩
    · unfold sD; rw [hs]; simp only [decide_eq_true_eq]; exact ⟨h, ha⟩
    · unfold sD; rw [hs]; simp only [decide_eq_true_eq]; exact ⟨h, hb⟩

theorem nowin_s (H : Finset I) (h : winD a b w Y H = false) (v : V) : sD a b w Y H v = false := by
  unfold winD at h; unfold sD
  cases hs : scanD a b w (Y H) H with
  | none => rfl
  | some r =>
    rw [hs] at h
    simp only [decide_eq_false_iff_not] at h ⊢
    exact fun hh => h hh.1

theorem F_succ (E : Finset I) (j : ℕ) : FD a b w Y E (j+1) = RD a b w Y (FD a b w Y E j) :=
  Function.iterate_succ_apply' _ _ _

theorem F_zero (E : Finset I) : FD a b w Y E 0 = E := rfl

theorem F_anti (E : Finset I) {j k : ℕ} (h : j ≤ k) : FD a b w Y E k ⊆ FD a b w Y E j := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => rw [F_succ]; exact (filter_subset _ _).trans ih

theorem F_E (E : Finset I) (j : ℕ) : FD a b w Y E j ⊆ E := F_anti a b w Y E (Nat.zero_le j)

theorem gone (E : Finset I) {j k : ℕ} (hjk : j < k) (v : V) (hv : sD a b w Y (FD a b w Y E j) v = true) :
    v ∉ UD a b (FD a b w Y E k) := by
  intro hm
  have hsub : FD a b w Y E k ⊆ FD a b w Y E (j+1) := F_anti a b w Y E hjk
  rw [F_succ] at hsub
  unfold UD at hm
  rw [mem_union, mem_image, mem_image] at hm
  rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have := (mem_filter.mp (hsub hi)).2.1; rw [this] at hv; exact absurd hv (by simp)
  · have := (mem_filter.mp (hsub hi)).2.2; rw [this] at hv; exact absurd hv (by simp)

theorem PP_anti (E : Finset I) {j k : ℕ} (h : j ≤ k) : PPD a b w Y E k ⊆ PPD a b w Y E j :=
  filter_subset_filter _ (F_anti a b w Y E h)

theorem U_mono {H K : Finset I} (h : H ⊆ K) : UD a b H ⊆ UD a b K :=
  union_subset_union (image_subset_image h) (image_subset_image h)

/-- The charge: winning rounds number at most `p/2` and at most the fractional cover's total. -/
theorem rounds_le (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hG : ∀ i ∈ GD a b w Y E, 1 ≤ c (a i) + c (b i)) (T : ℕ)
    (hT : ∀ j < T, winD a b w Y (FD a b w Y E j) = true) :
    T ≤ min ((AD a b w Y E 0).card / 2) ⌊∑ v ∈ UD a b (GD a b w Y E), c v⌋₊ := by
  have hB : ∀ j, j < T → ∃ i, i ∈ BD a b w Y E j := by
    intro j hj
    obtain ⟨i, hi, hwi, hcx, ha, hb⟩ := win_B a b w Y (FD a b w Y E j)
      (fun i hi => hw i (F_E a b w Y E j hi)) (hT j hj)
    exact ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hwi⟩, hcx, ha, hb⟩⟩
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · exact Nat.zero_le _
  have : Nonempty I := ⟨(hB 0 hTpos).choose⟩
  choose! e he using hB
  have hmem : ∀ j < T, e j ∈ FD a b w Y E j ∧ 0 < w (e j) ∧
      decide (0 ≤ Y (FD a b w Y E j) (a (e j))) ≠ decide (0 ≤ Y (FD a b w Y E j) (b (e j))) ∧
      sD a b w Y (FD a b w Y E j) (a (e j)) = true ∧ sD a b w Y (FD a b w Y E j) (b (e j)) = true := by
    intro j hj
    have h := he j hj
    unfold BD PPD at h
    rw [mem_filter, mem_filter] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hne : ∀ j < T, a (e j) ≠ b (e j) := by
    intro j hj heq
    have := (hmem j hj).2.2.1
    rw [heq] at this; exact this rfl
  have hA : ∀ j < T, a (e j) ∈ AD a b w Y E j ∧ b (e j) ∈ AD a b w Y E j := by
    intro j hj
    have hp : e j ∈ PPD a b w Y E j := mem_filter.mpr ⟨(hmem j hj).1, (hmem j hj).2.1⟩
    unfold AD UD
    exact ⟨mem_union_left _ (mem_image_of_mem _ hp), mem_union_right _ (mem_image_of_mem _ hp)⟩
  -- r drops by two per winning round
  have hdrop : ∀ j < T, (AD a b w Y E (j+1)).card + 2 ≤ (AD a b w Y E j).card := by
    intro j hj
    have hsub : AD a b w Y E (j+1) ⊆ AD a b w Y E j \ {a (e j), b (e j)} := by
      intro v hv
      rw [mem_sdiff]
      refine ⟨U_mono a b (PP_anti a b w Y E (Nat.le_succ j)) hv, ?_⟩
      have hvU : v ∈ UD a b (FD a b w Y E (j+1)) := U_mono a b (filter_subset _ _) hv
      intro hpair
      rw [mem_insert, mem_singleton] at hpair
      rcases hpair with rfl | rfl
      · exact gone a b w Y E (Nat.lt_succ_self j) _ (hmem j hj).2.2.2.1 hvU
      · exact gone a b w Y E (Nat.lt_succ_self j) _ (hmem j hj).2.2.2.2 hvU
    have hpsub : ({a (e j), b (e j)} : Finset V) ⊆ AD a b w Y E j := by
      intro v hv; rw [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (hA j hj).1
      · exact (hA j hj).2
    have h1 := card_le_card hsub
    rw [card_sdiff_of_subset hpsub, card_pair (hne j hj)] at h1
    have h2 := card_le_card hpsub
    rw [card_pair (hne j hj)] at h2
    omega
  have hind : ∀ j ≤ T, (AD a b w Y E j).card + 2 * j ≤ (AD a b w Y E 0).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := hdrop k (by omega)
      have := ih (by omega)
      omega
  have hTp : T ≤ (AD a b w Y E 0).card / 2 := by
    have := hind T le_rfl; omega
  refine le_min hTp (Nat.le_floor ?_)
  -- the cover
  let D : ℕ → Finset V := fun j => {a (e j), b (e j)}
  have hdisj : ((range T : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro j hj k hk hjk
    simp only [coe_range, Set.mem_Iio] at hj hk
    have key : ∀ j k, j < T → k < T → j < k → Disjoint (D j) (D k) := by
      intro j k hj hk hlt
      rw [Finset.disjoint_left]
      intro v hvj hvk
      have hvU : v ∈ UD a b (FD a b w Y E k) := by
        have hp : e k ∈ FD a b w Y E k := (hmem k hk).1
        simp only [D, mem_insert, mem_singleton] at hvk
        unfold UD
        rcases hvk with rfl | rfl
        · exact mem_union_left _ (mem_image_of_mem _ hp)
        · exact mem_union_right _ (mem_image_of_mem _ hp)
      simp only [D, mem_insert, mem_singleton] at hvj
      rcases hvj with rfl | rfl
      · exact gone a b w Y E hlt _ (hmem j hj).2.2.2.1 hvU
      · exact gone a b w Y E hlt _ (hmem j hj).2.2.2.2 hvU
    rcases lt_or_gt_of_ne hjk with h | h
    · exact key j k hj hk h
    · exact (key k j hk hj h).symm
  have hsubG : (range T).biUnion D ⊆ UD a b (GD a b w Y E) := by
    intro v hv
    rw [mem_biUnion] at hv
    obtain ⟨j, hj, hvj⟩ := hv
    rw [mem_range] at hj
    have heG : e j ∈ GD a b w Y E := by
      unfold GD; rw [mem_biUnion]
      refine ⟨j, mem_range.mpr ?_, he j hj⟩
      omega
    simp only [D, mem_insert, mem_singleton] at hvj
    unfold UD
    rcases hvj with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem _ heG)
    · exact mem_union_right _ (mem_image_of_mem _ heG)
  have hcov : ∀ j < T, 1 ≤ c (a (e j)) + c (b (e j)) := by
    intro j hj
    apply hG
    unfold GD; rw [mem_biUnion]
    refine ⟨j, mem_range.mpr ?_, he j hj⟩
    omega
  calc (T : ℝ) = ∑ j ∈ range T, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ range T, (c (a (e j)) + c (b (e j))) := by
        apply sum_le_sum; intro j hj; exact hcov j (mem_range.mp hj)
    _ = ∑ j ∈ range T, ∑ v ∈ D j, c v := by
        apply sum_congr rfl; intro j hj; simp only [D]; rw [sum_pair (hne j (mem_range.mp hj))]
    _ = ∑ v ∈ (range T).biUnion D, c v := (sum_biUnion hdisj).symm
    _ ≤ ∑ v ∈ UD a b (GD a b w Y E), c v :=
        sum_le_sum_of_subset_of_nonneg hsubG (fun v _ _ => hc v)

end rounds


/-! ## The three row forms -/

section keys
variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ)

theorem exists_stop (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hG : ∀ i ∈ GD a b w Y E, 1 ≤ c (a i) + c (b i)) :
    ∃ T : ℕ, T ≤ min ((AD a b w Y E 0).card / 2) ⌊∑ v ∈ UD a b (GD a b w Y E), c v⌋₊ ∧
      (∀ j < T, winD a b w Y (FD a b w Y E j) = true) ∧ winD a b w Y (FD a b w Y E T) = false := by
  classical
  have hex : ∃ T, winD a b w Y (FD a b w Y E T) = false := by
    by_contra hne
    simp only [not_exists] at hne
    have hall : ∀ j < min ((AD a b w Y E 0).card / 2) ⌊∑ v ∈ UD a b (GD a b w Y E), c v⌋₊ + 1,
        winD a b w Y (FD a b w Y E j) = true := fun j _ => by simpa using hne j
    have := rounds_le a b w Y E hw c hc hG _ hall
    omega
  have hmin : ∀ j < Nat.find hex, winD a b w Y (FD a b w Y E j) = true := fun j hj => by
    simpa using Nat.find_min hex hj
  exact ⟨Nat.find hex, rounds_le a b w Y E hw c hc hG _ hmin, hmin, Nat.find_spec hex⟩

theorem key_c96 (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hG : ∀ i ∈ GD a b w Y E, 1 ≤ c (a i) + c (b i)) :
    ∃ T : ℕ, T ≤ min ((AD a b w Y E 0).card / 2) ⌊∑ v ∈ UD a b (GD a b w Y E), c v⌋₊ ∧
      (∀ j < T, winD a b w Y (FD a b w Y E j) = true) ∧ winD a b w Y (FD a b w Y E T) = false ∧
      ∀ D : ℕ, (∑ j ∈ Finset.range (T+1), ((FD a b w Y E j).card * ((AD a b w Y E j).card *
        (128 * (AD a b w Y E j).card * D^4)) + (FD a b w Y E j).card * (3 + 2*(AD a b w Y E j).card +
        2*((UD a b (FD a b w Y E j)).image (fun v => (Y (FD a b w Y E j) v)^2)).card +
        2*(UD a b (FD a b w Y E j)).card))) ≤
      (min ((AD a b w Y E 0).card / 2) ⌊∑ v ∈ UD a b (GD a b w Y E), c v⌋₊ + 1) * E.card *
        (128*D^4*(AD a b w Y E 0).card^2 + 3 + 2*(AD a b w Y E 0).card + 4*(UD a b (FD a b w Y E 0)).card) := by
  obtain ⟨T, hTL, hwin, hstop⟩ := exists_stop a b w Y E hw c hc hG
  refine ⟨T, hTL, hwin, hstop, ?_⟩
  intro D
  set L := min ((AD a b w Y E 0).card / 2) ⌊∑ v ∈ UD a b (GD a b w Y E), c v⌋₊
  set p := (AD a b w Y E 0).card
  set n := (UD a b (FD a b w Y E 0)).card
  set m := E.card
  refine le_trans (Finset.sum_le_card_nsmul _ _ (m * (128*D^4*p^2 + 3 + 2*p + 4*n)) ?_) ?_
  · intro j _
    have hF : (FD a b w Y E j).card ≤ m := card_le_card (F_E a b w Y E j)
    have hr : (AD a b w Y E j).card ≤ p :=
      card_le_card (U_mono a b (PP_anti a b w Y E (Nat.zero_le j)))
    have hu : (UD a b (FD a b w Y E j)).card ≤ n :=
      card_le_card (U_mono a b (F_anti a b w Y E (Nat.zero_le j)))
    have him : ((UD a b (FD a b w Y E j)).image (fun v => (Y (FD a b w Y E j) v)^2)).card ≤ n :=
      card_image_le.trans hu
    calc _ ≤ m * (p * (128 * p * D^4)) + m * (3 + 2*p + 2*n + 2*n) := by gcongr
      _ = m * (128*D^4*p^2 + 3 + 2*p + 4*n) := by ring
  · rw [card_range, smul_eq_mul]
    calc (T + 1) * (m * (128*D^4*p^2 + 3 + 2*p + 4*n)) ≤ (L + 1) * (m * (128*D^4*p^2 + 3 + 2*p + 4*n)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (L + 1) * m * (128*D^4*p^2 + 3 + 2*p + 4*n) := by ring

theorem key_c588 (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hG : ∀ i ∈ GD a b w Y E, 1 ≤ c (a i) + c (b i)) :
    ∃ T : ℕ, T ≤ min ((AD a b w Y E 0).card / 2) ⌊∑ v ∈ UD a b (GD a b w Y E), c v⌋₊ ∧
      (∀ j < T, winD a b w Y (FD a b w Y E j) = true) ∧ winD a b w Y (FD a b w Y E T) = false ∧
      ∀ j : ℕ, T ≤ j → FD a b w Y E j = FD a b w Y E T ∧ (∑ i ∈ FD a b w Y E j, w i) = (∑ i ∈ E, w i) -
        ∑ k ∈ Finset.range T, (∑ i ∈ (FD a b w Y E k).filter (fun i => sD a b w Y (FD a b w Y E k) (a i) = true ∨
          sD a b w Y (FD a b w Y E k) (b i) = true), w i) := by
  obtain ⟨T, hTL, hwin, hstop⟩ := exists_stop a b w Y E hw c hc hG
  refine ⟨T, hTL, hwin, hstop, ?_⟩
  have hR : RD a b w Y (FD a b w Y E T) = FD a b w Y E T := by
    unfold RD
    apply filter_true_of_mem
    intro i _
    exact ⟨nowin_s a b w Y _ hstop _, nowin_s a b w Y _ hstop _⟩
  have hfix : ∀ k, FD a b w Y E (T + k) = FD a b w Y E T := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, F_succ, ih, hR]
  have htel : ∀ k, (∑ i ∈ FD a b w Y E k, w i) = (∑ i ∈ E, w i) -
      ∑ j ∈ Finset.range k, (∑ i ∈ (FD a b w Y E j).filter (fun i => sD a b w Y (FD a b w Y E j) (a i) = true ∨
        sD a b w Y (FD a b w Y E j) (b i) = true), w i) := by
    intro k
    induction k with
    | zero => simp [F_zero]
    | succ k ih =>
      rw [sum_range_succ, F_succ]
      have hsplit := sum_filter_add_sum_filter_not (FD a b w Y E k)
        (fun i => sD a b w Y (FD a b w Y E k) (a i) = true ∨ sD a b w Y (FD a b w Y E k) (b i) = true) w
      have hRk : RD a b w Y (FD a b w Y E k) = (FD a b w Y E k).filter
          (fun i => ¬ (sD a b w Y (FD a b w Y E k) (a i) = true ∨ sD a b w Y (FD a b w Y E k) (b i) = true)) := by
        unfold RD
        apply filter_congr
        intro i _
        simp
      rw [hRk]
      linarith
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨hfix k, ?_⟩
  rw [hfix k]
  exact htel T

theorem s_win (H : Finset I) (v : V) (h : sD a b w Y H v = true) : winD a b w Y H = true := by
  revert h; unfold sD winD
  cases scanD a b w (Y H) H with
  | none => simp
  | some z => simp only [decide_eq_true_eq]; exact fun h => h.1

/-- Row 76689e94da52: a round wins exactly when it has an assigned positive crossing edge. -/
theorem win_iff (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i) (j : ℕ) :
    winD a b w Y (FD a b w Y E j) = true ↔ (BD a b w Y E j).Nonempty := by
  constructor
  · intro h
    obtain ⟨i, hi, hwi, hcx, ha, hb⟩ := win_B a b w Y (FD a b w Y E j)
      (fun i hi => hw i (F_E a b w Y E j hi)) h
    exact ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hwi⟩, hcx, ha, hb⟩⟩
  · rintro ⟨i, hi⟩
    unfold BD at hi
    exact s_win a b w Y _ _ (mem_filter.mp hi).2.2.1

/-- A losing round freezes the edge set from then on. -/
theorem freeze (E : Finset I) (j : ℕ) (h : winD a b w Y (FD a b w Y E j) = false) :
    ∀ k, j ≤ k → FD a b w Y E k = FD a b w Y E j := by
  have hR : RD a b w Y (FD a b w Y E j) = FD a b w Y E j := by
    unfold RD
    apply filter_true_of_mem
    intro i _
    exact ⟨nowin_s a b w Y _ h _, nowin_s a b w Y _ h _⟩
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih => rw [← add_assoc, F_succ, ih (Nat.le_add_right _ _), hR]

/-- Row 37ce982bded1: winning rounds give two distinct, never reused endpoints each. -/
theorem pairs_le (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i) (T : ℕ)
    (hT : ∀ j < T, winD a b w Y (FD a b w Y E j) = true) :
    2 * T ≤ (UD a b ((Finset.range T).biUnion (BD a b w Y E))).card := by
  have hB : ∀ j, j < T → ∃ i, i ∈ BD a b w Y E j := fun j hj => (win_iff a b w Y E hw j).mp (hT j hj)
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  have : Nonempty I := ⟨(hB 0 hTpos).choose⟩
  choose! e he using hB
  have hmem : ∀ j < T, e j ∈ FD a b w Y E j ∧
      decide (0 ≤ Y (FD a b w Y E j) (a (e j))) ≠ decide (0 ≤ Y (FD a b w Y E j) (b (e j))) ∧
      sD a b w Y (FD a b w Y E j) (a (e j)) = true ∧ sD a b w Y (FD a b w Y E j) (b (e j)) = true := by
    intro j hj
    have h := he j hj
    unfold BD PPD at h
    rw [mem_filter, mem_filter] at h
    exact ⟨h.1.1, h.2⟩
  have hne : ∀ j < T, a (e j) ≠ b (e j) := by
    intro j hj heq
    have := (hmem j hj).2.1
    rw [heq] at this; exact this rfl
  let D : ℕ → Finset V := fun j => {a (e j), b (e j)}
  have hdisj : ((range T : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro j hj k hk hjk
    simp only [coe_range, Set.mem_Iio] at hj hk
    have key : ∀ j k, j < T → k < T → j < k → Disjoint (D j) (D k) := by
      intro j k hj hk hlt
      rw [Finset.disjoint_left]
      intro v hvj hvk
      have hvU : v ∈ UD a b (FD a b w Y E k) := by
        have hp : e k ∈ FD a b w Y E k := (hmem k hk).1
        simp only [D, mem_insert, mem_singleton] at hvk
        unfold UD
        rcases hvk with rfl | rfl
        · exact mem_union_left _ (mem_image_of_mem _ hp)
        · exact mem_union_right _ (mem_image_of_mem _ hp)
      simp only [D, mem_insert, mem_singleton] at hvj
      rcases hvj with rfl | rfl
      · exact gone a b w Y E hlt _ (hmem j hj).2.2.1 hvU
      · exact gone a b w Y E hlt _ (hmem j hj).2.2.2 hvU
    rcases lt_or_gt_of_ne hjk with h | h
    · exact key j k hj hk h
    · exact (key k j hk hj h).symm
  have hsub : (range T).biUnion D ⊆ UD a b ((Finset.range T).biUnion (BD a b w Y E)) := by
    intro v hv
    rw [mem_biUnion] at hv
    obtain ⟨j, hj, hvj⟩ := hv
    have heB : e j ∈ (Finset.range T).biUnion (BD a b w Y E) :=
      mem_biUnion.mpr ⟨j, hj, he j (mem_range.mp hj)⟩
    simp only [D, mem_insert, mem_singleton] at hvj
    unfold UD
    rcases hvj with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem _ heB)
    · exact mem_union_right _ (mem_image_of_mem _ heB)
  have hcard : ((range T).biUnion D).card = 2 * T := by
    rw [card_biUnion hdisj]
    rw [sum_congr rfl (fun j hj => card_pair (hne j (mem_range.mp hj)))]
    simp [mul_comm]
  rw [← hcard]
  exact card_le_card hsub

theorem B_sub_A (E : Finset I) (T : ℕ) :
    UD a b ((Finset.range T).biUnion (BD a b w Y E)) ⊆ AD a b w Y E 0 := by
  apply U_mono
  intro i hi
  rw [mem_biUnion] at hi
  obtain ⟨j, _, hij⟩ := hi
  unfold BD at hij
  exact PP_anti a b w Y E (Nat.zero_le j) (mem_filter.mp hij).1

/-- Row 3efd7b8a60ef: no round from `p/2` on wins. -/
theorem late_lose (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i) (j : ℕ) (hj : (AD a b w Y E 0).card / 2 ≤ j) :
    winD a b w Y (FD a b w Y E j) = false := by
  by_contra hne
  have hwj : winD a b w Y (FD a b w Y E j) = true := by simpa using hne
  by_cases hall : ∀ k < j + 1, winD a b w Y (FD a b w Y E k) = true
  · have h1 := pairs_le a b w Y E hw (j+1) hall
    have h2 := card_le_card (B_sub_A a b w Y E (j+1))
    omega
  · push Not at hall
    obtain ⟨k, hk, hkw⟩ := hall
    have hkf : winD a b w Y (FD a b w Y E k) = false := by simpa using hkw
    have := freeze a b w Y E k hkf j (by omega)
    rw [this, hkf] at hwj
    exact absurd hwj (by simp)

/-- Row 0be66ec570bd: after a losing round the edge set is frozen and no edge is assigned. -/
theorem freeze_B (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i) (j : ℕ) (h : winD a b w Y (FD a b w Y E j) = false) :
    ∀ k, j ≤ k → FD a b w Y E k = FD a b w Y E j ∧ BD a b w Y E k = ∅ := by
  intro k hk
  have hF := freeze a b w Y E j h k hk
  refine ⟨hF, ?_⟩
  rw [← Finset.not_nonempty_iff_eq_empty, ← win_iff a b w Y E hw k, hF, h]
  simp

/-- Row aaf3299d65cc: the bounded union `G` already holds every round's assigned crossing set. -/
theorem B_sub_G (E : Finset I) (hw : ∀ i ∈ E, 0 ≤ w i) (j : ℕ) : BD a b w Y E j ⊆ GD a b w Y E := by
  by_cases hj : j < (AD a b w Y E 0).card / 2 + 1
  · intro i hi
    unfold GD
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, hi⟩
  · have hl := late_lose a b w Y E hw j (by omega)
    have hB : BD a b w Y E j = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, ← win_iff a b w Y E hw j, hl]
      simp
    rw [hB]; exact empty_subset _

end keys

end

end OGrun0310Trevisan

open OGrun0310Trevisan in
theorem t_722f699abbca : ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ) (E : Finset I), (∀ i ∈ E, 0 ≤ w i) → let scan := fun E : Finset I => let x := Y E; let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let win := fun H => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2)); let s := fun H (v : V) => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)); let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; let B := fun j => (P j).filter (fun i => decide (0 ≤ Y (F j) (a i)) ≠ decide (0 ≤ Y (F j) (b i)) ∧ s (F j) (a i) = true ∧ s (F j) (b i) = true); let G := (Finset.range (p/2+1)).biUnion B; ∀ c : V → ℝ, (∀ v, 0 ≤ c v) → (∀ i ∈ G, 1 ≤ c (a i) + c (b i)) → let L := min (p / 2) ⌊∑ v ∈ U G, c v⌋₊; ∀ T : ℕ, (∀ j < T, win (F j) = true) → T ≤ L := by
  intro V I _ _ a b w Y E hw _scan _win _s _R _F _U _P _A _u _r _m _n _p _B _G c hc hG L T hT
  exact rounds_le a b w Y E hw c hc hG T hT

open OGrun0310Trevisan in
theorem t_c96dc06a56e3 : ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ) (E : Finset I), (∀ i ∈ E, 0 ≤ w i) → let scan := fun E : Finset I => let x := Y E; let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let win := fun H => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2)); let s := fun H (v : V) => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)); let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; let B := fun j => (P j).filter (fun i => decide (0 ≤ Y (F j) (a i)) ≠ decide (0 ≤ Y (F j) (b i)) ∧ s (F j) (a i) = true ∧ s (F j) (b i) = true); let G := (Finset.range (p/2+1)).biUnion B; ∀ c : V → ℝ, (∀ v, 0 ≤ c v) → (∀ i ∈ G, 1 ≤ c (a i) + c (b i)) → let L := min (p / 2) ⌊∑ v ∈ U G, c v⌋₊; ∃ T : ℕ, T ≤ L ∧ (∀ j < T, win (F j) = true) ∧ win (F T) = false ∧ ∀ D : ℕ, (∑ j ∈ Finset.range (T+1), ((F j).card * (r j * (128 * r j * D^4)) + (F j).card * (3 + 2*r j + 2*((U (F j)).image (fun v => (Y (F j) v)^2)).card + 2*u j))) ≤ (L+1)*m*(128*D^4*p^2 + 3 + 2*p + 4*n) := by
  intro V I _ _ a b w Y E hw _scan _win _s _R _F _U _P _A _u _r _m _n _p _B _G c hc hG L
  exact key_c96 a b w Y E hw c hc hG

open OGrun0310Trevisan in
theorem t_c588c8b69353 : ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ) (E : Finset I), (∀ i ∈ E, 0 ≤ w i) → let scan := fun E : Finset I => let x := Y E; let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let win := fun H => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2)); let s := fun H (v : V) => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)); let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; let B := fun j => (P j).filter (fun i => decide (0 ≤ Y (F j) (a i)) ≠ decide (0 ≤ Y (F j) (b i)) ∧ s (F j) (a i) = true ∧ s (F j) (b i) = true); let G := (Finset.range (p/2+1)).biUnion B; ∀ c : V → ℝ, (∀ v, 0 ≤ c v) → (∀ i ∈ G, 1 ≤ c (a i) + c (b i)) → let L := min (p / 2) ⌊∑ v ∈ U G, c v⌋₊; ∃ T : ℕ, T ≤ L ∧ (∀ j < T, win (F j) = true) ∧ win (F T) = false ∧ ∀ j : ℕ, T ≤ j → F j = F T ∧ (∑ i ∈ F j, w i) = (∑ i ∈ E, w i) - ∑ k ∈ Finset.range T, (∑ i ∈ (F k).filter (fun i => s (F k) (a i) = true ∨ s (F k) (b i) = true), w i) := by
  intro V I _ _ a b w Y E hw _scan _win _s _R _F _U _P _A _u _r _m _n _p _B _G c hc hG L
  exact key_c588 a b w Y E hw c hc hG

open OGrun0310Trevisan in
theorem t_76689e94da52 : ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ) (E : Finset I), (∀ i ∈ E, 0 ≤ w i) → let scan := fun E : Finset I => let x := Y E; let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let win := fun H => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2)); let s := fun H (v : V) => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)); let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; let B := fun j => (P j).filter (fun i => decide (0 ≤ Y (F j) (a i)) ≠ decide (0 ≤ Y (F j) (b i)) ∧ s (F j) (a i) = true ∧ s (F j) (b i) = true); let G := (Finset.range (p/2+1)).biUnion B; ∀ j : ℕ, win (F j) = true ↔ (B j).Nonempty := by
  intro V I _ _ a b w Y E hw _scan _win _s _R _F _U _P _A _u _r _m _n _p _B _G
  exact win_iff a b w Y E hw

open OGrun0310Trevisan in
theorem t_37ce982bded1 : ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ) (E : Finset I), (∀ i ∈ E, 0 ≤ w i) → let scan := fun E : Finset I => let x := Y E; let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let win := fun H => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2)); let s := fun H (v : V) => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)); let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; let B := fun j => (P j).filter (fun i => decide (0 ≤ Y (F j) (a i)) ≠ decide (0 ≤ Y (F j) (b i)) ∧ s (F j) (a i) = true ∧ s (F j) (b i) = true); let G := (Finset.range (p/2+1)).biUnion B; ∀ T : ℕ, (∀ j < T, win (F j) = true) → 2*T ≤ (U ((Finset.range T).biUnion B)).card := by
  intro V I _ _ a b w Y E hw _scan _win _s _R _F _U _P _A _u _r _m _n _p _B _G
  exact pairs_le a b w Y E hw

open OGrun0310Trevisan in
theorem t_2f103dc006e8 : ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ) (E : Finset I), (∀ i ∈ E, 0 ≤ w i) → let scan := fun E : Finset I => let x := Y E; let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let win := fun H => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2)); let s := fun H (v : V) => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)); let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; let B := fun j => (P j).filter (fun i => decide (0 ≤ Y (F j) (a i)) ≠ decide (0 ≤ Y (F j) (b i)) ∧ s (F j) (a i) = true ∧ s (F j) (b i) = true); let G := (Finset.range (p/2+1)).biUnion B; ∀ c : V → ℝ, (∀ v, 0 ≤ c v) → (∀ i ∈ G, 1 ≤ c (a i) + c (b i)) → let L := min (p / 2) ⌊∑ v ∈ U G, c v⌋₊; ∃ T : ℕ, T ≤ L ∧ (∀ j < T, win (F j) = true) ∧ win (F T) = false := by
  intro V I _ _ a b w Y E hw _scan _win _s _R _F _U _P _A _u _r _m _n _p _B _G c hc hG _L
  exact exists_stop a b w Y E hw c hc hG

open OGrun0310Trevisan in
theorem t_3efd7b8a60ef : ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ) (E : Finset I), (∀ i ∈ E, 0 ≤ w i) → let scan := fun E : Finset I => let x := Y E; let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let win := fun H => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2)); let s := fun H (v : V) => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)); let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; let B := fun j => (P j).filter (fun i => decide (0 ≤ Y (F j) (a i)) ≠ decide (0 ≤ Y (F j) (b i)) ∧ s (F j) (a i) = true ∧ s (F j) (b i) = true); let G := (Finset.range (p/2+1)).biUnion B; ∀ j : ℕ, p / 2 ≤ j → win (F j) = false := by
  intro V I _ _ a b w Y E hw _scan _win _s _R _F _U _P _A _u _r _m _n _p _B _G
  exact late_lose a b w Y E hw

open OGrun0310Trevisan in
theorem t_aaf3299d65cc : ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ) (E : Finset I), (∀ i ∈ E, 0 ≤ w i) → let scan := fun E : Finset I => let x := Y E; let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let win := fun H => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2)); let s := fun H (v : V) => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)); let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; let B := fun j => (P j).filter (fun i => decide (0 ≤ Y (F j) (a i)) ≠ decide (0 ≤ Y (F j) (b i)) ∧ s (F j) (a i) = true ∧ s (F j) (b i) = true); let G := (Finset.range (p/2+1)).biUnion B; ∀ j : ℕ, B j ⊆ G := by
  intro V I _ _ a b w Y E hw _scan _win _s _R _F _U _P _A _u _r _m _n _p _B _G
  exact B_sub_G a b w Y E hw

open OGrun0310Trevisan in
theorem t_0be66ec570bd : ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (a b : I → V) (w : I → ℝ) (Y : Finset I → V → ℝ) (E : Finset I), (∀ i ∈ E, 0 ≤ w i) → let scan := fun E : Finset I => let x := Y E; let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let win := fun H => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2)); let s := fun H (v : V) => (match scan H with | none => false | some z => decide (z.2.1 < z.2.2 ∧ z.1 ≤ (Y H v)^2)); let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; let B := fun j => (P j).filter (fun i => decide (0 ≤ Y (F j) (a i)) ≠ decide (0 ≤ Y (F j) (b i)) ∧ s (F j) (a i) = true ∧ s (F j) (b i) = true); let G := (Finset.range (p/2+1)).biUnion B; ∀ j : ℕ, win (F j) = false → ∀ k : ℕ, j ≤ k → F k = F j ∧ B k = ∅ := by
  intro V I _ _ a b w Y E hw _scan _win _s _R _F _U _P _A _u _r _m _n _p _B _G
  exact freeze_B a b w Y E hw

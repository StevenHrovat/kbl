import Mathlib

/-!
DMP / PDL IM Frame (ee7e3613a10a — AG(2,5) Rank Check for Q 59d8aa899ec3, group 365):
- COUNT: 25 points (Fin 25), 30 lines (Fin 30) encoded by M : List ℕ; 5-subsets H avoiding 18;
  binary mask code H = ∑ i ∈ H, 2^i; group 365 = positions 1825..1829 (0-based) in sorted code order.
- Brick: AG25Rank365 (AG(2,5) affine-plane incidence characterization of 5-arcs + per-max-element prefix census).
- Quoted source: hub task ee7e3613a10a statement ("Rank check for Q 59d8aa899ec3: masks
  1099792, 1101952, 1106432, 1114154, 1114181 are exactly group 365 (zero-based; one-based
  positions 1826 to 1830) of the census sorted by binary mask, encoding of 718861bc517e.").
- WHY-LINKS:
  (1) M is the exact incidence matrix of AG(2,5) = (ZMod 5)^2 under i ↦ (i/5, i%5): verified for all 25×30 pairs.
  (2) Every point lies on 6 lines and every pair of distinct points lies on a unique line; by pigeonhole,
      any H with |H| ≤ 5 has at least 6 - 5 = 1 line through any p ∉ H avoiding H, so ok H holds automatically.
  (3) For |H| = 5 with 18 ∉ H, double counting incidences (∑ c_j = 30) and ordered pairs (∑ c_j(c_j-1) = 20)
      gives 2·|Z₀(H)| ≤ 20 with equality iff c_j ≤ 2 for all j, i.e. H is a 5-arc (no 3 collinear in (ZMod 5)^2).
  (4) Code injectivity + monotonicity by max element e: any 5-arc with e ≥ 21 has code ≥ 2^21 > 1114181,
      so its lessCount ≥ 1830 and lessCount / 5 ≥ 366. The 5-arcs with code ≤ 1114181 are enumerated
      in strictly increasing order by codesForE (e ≤ 20), giving 1650 for e ≤ 19 and 180 for e = 20
      (total 1830), whose last 5 entries are [1099792, 1101952, 1106432, 1114154, 1114181].
- TICKS: z_iff_onLine -> ok_of_card_le_five -> card_f_eq_50_iff_arc -> code_ag_inj -> prefix census -> group 365.
- BREAK: removing 18 ∉ H or changing any bit of M breaks the AG(2,5) incidence identity and/or the count 1830.
-/

namespace AG25Rank365

def M_ag : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,
   138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,
   272670800,553914433,538452098,539017476,541132296,545392688]

def z_ag (i : Fin 25) (j : Fin 30) : Prop := (M_ag.getD i.val 0).testBit j.val = false

instance (i : Fin 25) (j : Fin 30) : Decidable (z_ag i j) := by
  unfold z_ag; infer_instance

def hit_ag (S : Finset (Fin 25)) (p : Fin 25 × Fin 30) : Prop := p.1 ∈ S ∧ ∀ i ∈ S, z_ag i p.2

instance (S : Finset (Fin 25)) (p : Fin 25 × Fin 30) : Decidable (hit_ag S p) := by
  unfold hit_ag; infer_instance

def f_ag (s : Finset (Fin 25)) : Finset (Fin 25 × Fin 30) :=
  Finset.univ.filter (fun p : Fin 25 × Fin 30 => p.1 ≠ 18 ∧ hit_ag s p)

def ok_ag (s : Finset (Fin 25)) : Prop :=
  ∀ i : Fin 25, (∀ j : Fin 30, (∀ a ∈ s, z_ag a j) → z_ag i j) → i ∈ s

instance (s : Finset (Fin 25)) : Decidable (ok_ag s) := by
  unfold ok_ag; infer_instance

def start_ag (H : Finset (Fin 25)) : Prop := ok_ag H ∧ (f_ag H).card = 50 ∧ H.card ≤ 5

instance (H : Finset (Fin 25)) : Decidable (start_ag H) := by
  unfold start_ag; infer_instance

def choices_ag : Finset (Finset (Fin 25)) :=
  ((Finset.univ : Finset (Fin 25)).powersetCard 5).filter fun H => (18 : Fin 25) ∉ H ∧ start_ag H

def code_ag (H : Finset (Fin 25)) : ℕ := ∑ i ∈ H, (2 : ℕ) ^ i.val

def onLine (i : Fin 25) (j : Fin 30) : Bool :=
  let x := i.val / 5
  let y := i.val % 5
  if j.val < 25 then
    let m := j.val / 5
    let b := j.val % 5
    (m * x + b) % 5 == y
  else
    x == j.val - 25

def colZ5 (a b c : ℕ) : Bool :=
  let x1 := a / 5; let y1 := a % 5
  let x2 := b / 5; let y2 := b % 5
  let x3 := c / 5; let y3 := c % 5
  ((x2 + 5 - x1) * (y3 + 5 - y1)) % 5 == ((y2 + 5 - y1) * (x3 + 5 - x1)) % 5

def inv5 : ℕ → ℕ
  | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 0

def lineOf (a b : Fin 25) : Fin 30 :=
  let x1 := a.val / 5; let y1 := a.val % 5
  let x2 := b.val / 5; let y2 := b.val % 5
  if x1 = x2 then
    ⟨25 + x1, by omega⟩
  else
    let dx := (x2 + 5 - x1) % 5
    let dy := (y2 + 5 - y1) % 5
    let m := (dy * inv5 dx) % 5
    let ic := (y1 + 25 - m * x1) % 5
    ⟨5 * m + ic, by omega⟩

theorem z_iff_onLine : ∀ i : Fin 25, ∀ j : Fin 30, (¬ z_ag i j) ↔ onLine i j = true := by
  decide

theorem z_iff_not_onLine (i : Fin 25) (j : Fin 30) : z_ag i j ↔ onLine i j = false := by
  have h := z_iff_onLine i j
  cases hb : onLine i j <;> simp_all

theorem deg_point_onLine :
    ∀ i : Fin 25, (Finset.univ.filter fun j : Fin 30 => onLine i j = true).card = 6 := by
  decide

theorem uniq_line_onLine :
    ∀ i₁ i₂ : Fin 25, i₁ ≠ i₂ →
      (Finset.univ.filter fun j : Fin 30 => onLine i₁ j = true ∧ onLine i₂ j = true).card = 1 := by
  decide

theorem lineOf_mem :
    ∀ a b : Fin 25, a ≠ b → onLine a (lineOf a b) = true ∧ onLine b (lineOf a b) = true := by
  decide

theorem onLine_lineOf_iff_colZ5 :
    ∀ a b c : Fin 25, a < b → b < c →
      (onLine c (lineOf a b) = true ↔ colZ5 a.val b.val c.val = true) := by
  decide +kernel

theorem col_iff_onLine (a b c : Fin 25) (hab : a < b) (hbc : b < c) :
    (∃ j : Fin 30, onLine a j = true ∧ onLine b j = true ∧ onLine c j = true) ↔
      colZ5 a.val b.val c.val = true := by
  rw [← onLine_lineOf_iff_colZ5 a b c hab hbc]
  have hab' : a ≠ b := ne_of_lt hab
  have hmem := lineOf_mem a b hab'
  constructor
  · rintro ⟨j, ha, hb, hc⟩
    have hcard := uniq_line_onLine a b hab'
    have hj1 : j ∈ Finset.univ.filter fun k : Fin 30 => onLine a k = true ∧ onLine b k = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha, hb⟩
    have hj2 : lineOf a b ∈ Finset.univ.filter fun k : Fin 30 => onLine a k = true ∧ onLine b k = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, hmem.2⟩
    have heq : j = lineOf a b := Finset.card_le_one.mp (le_of_eq hcard) j hj1 (lineOf a b) hj2
    exact heq ▸ hc
  · intro hc
    exact ⟨lineOf a b, hmem.1, hmem.2, hc⟩

theorem ok_of_card_le_five (H : Finset (Fin 25)) (hH : H.card ≤ 5) : ok_ag H := by
  intro p hp
  by_contra hpH
  let Lp : Finset (Fin 30) := Finset.univ.filter fun j => onLine p j = true
  let Lhit : Finset (Fin 30) := H.biUnion fun a => Finset.univ.filter fun j => onLine p j = true ∧ onLine a j = true
  have hLp : Lp.card = 6 := deg_point_onLine p
  have hLhit : Lhit.card ≤ 5 := by
    calc Lhit.card
        ≤ ∑ a ∈ H, (Finset.univ.filter fun j : Fin 30 => onLine p j = true ∧ onLine a j = true).card :=
          Finset.card_biUnion_le
      _ = ∑ a ∈ H, 1 := by
          refine Finset.sum_congr rfl fun a ha => uniq_line_onLine p a (fun heq => hpH (heq ▸ ha))
      _ = H.card := by simp
      _ ≤ 5 := hH
  have hlt : Lhit.card < Lp.card := by omega
  obtain ⟨j, hjLp, hjNotHit⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hzp : onLine p j = true := (Finset.mem_filter.mp hjLp).2
  have hza : ∀ a ∈ H, z_ag a j := by
    intro a ha
    rw [z_iff_not_onLine]
    cases ha' : onLine a j with
    | false => rfl
    | true =>
        exfalso
        apply hjNotHit
        exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzp, ha'⟩⟩
  exact ((z_iff_onLine p j).mpr hzp) (hp j hza)

theorem double_count_arc (P : Fin 25 → Fin 30 → Bool)
    (hdeg : ∀ i : Fin 25, (Finset.univ.filter fun j : Fin 30 => P i j = true).card = 6)
    (huniq : ∀ i₁ i₂ : Fin 25, i₁ ≠ i₂ →
      (Finset.univ.filter fun j : Fin 30 => P i₁ j = true ∧ P i₂ j = true).card = 1)
    (H : Finset (Fin 25)) (h5 : H.card = 5) :
    (Finset.univ.filter fun j : Fin 30 => ∀ i ∈ H, P i j = false).card = 10 ↔
      ∀ j : Fin 30, (H.filter fun i => P i j = true).card ≤ 2 := by
  let Z0 : Finset (Fin 30) := Finset.univ.filter fun j => ∀ i ∈ H, P i j = false
  let c : Fin 30 → ℕ := fun j => (H.filter fun i => P i j = true).card
  have hsum_c : ∑ j : Fin 30, c j = 30 := by
    have h1 : ∑ j : Fin 30, c j = ∑ j : Fin 30, ∑ i ∈ H, if P i j = true then 1 else 0 :=
      Finset.sum_congr rfl fun j _ => Finset.card_filter _ _
    rw [h1, Finset.sum_comm]
    have h2 : ∑ i ∈ H, ∑ j : Fin 30, (if P i j = true then 1 else 0) = ∑ i ∈ H, 6 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]
      exact hdeg i
    rw [h2, Finset.sum_const, smul_eq_mul, h5]
  have hsum_pairs : ∑ j : Fin 30, c j * (c j - 1) = 20 := by
    have h1 : ∀ j : Fin 30, c j * (c j - 1) =
        ∑ i₁ ∈ H, ∑ i₂ ∈ H.erase i₁, if P i₁ j = true ∧ P i₂ j = true then 1 else 0 := by
      intro j
      let S := H.filter fun i => P i j = true
      have hpair : S.card * (S.card - 1) = ∑ i₁ ∈ S, (S.erase i₁).card := by
        rw [Finset.sum_congr rfl (fun i₁ hi₁ => Finset.card_erase_of_mem hi₁),
            Finset.sum_const, smul_eq_mul]
      change S.card * (S.card - 1) = _
      rw [hpair]
      have hstep1 : ∑ i₁ ∈ S, (S.erase i₁).card =
          ∑ i₁ ∈ H, if P i₁ j = true then (S.erase i₁).card else 0 := by
        simp only [S, Finset.sum_filter]
      rw [hstep1]
      refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
      cases hp1 : P i₁ j with
      | true =>
          simp only [ite_true]
          have heq : S.erase i₁ = (H.erase i₁).filter fun i₂ => P i₂ j = true :=
            (Finset.filter_erase _ _ _).symm
          rw [heq, Finset.card_filter]
          refine Finset.sum_congr rfl fun i₂ _ => by simp only [true_and]
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          symm
          refine Finset.sum_eq_zero fun i₂ _ => by simp only [false_and, ite_false]
    calc ∑ j : Fin 30, c j * (c j - 1)
        = ∑ j : Fin 30, ∑ i₁ ∈ H, ∑ i₂ ∈ H.erase i₁,
            if P i₁ j = true ∧ P i₂ j = true then 1 else 0 :=
          Finset.sum_congr rfl fun j _ => h1 j
      _ = ∑ i₁ ∈ H, ∑ i₂ ∈ H.erase i₁,
            ∑ j : Fin 30, if P i₁ j = true ∧ P i₂ j = true then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
      _ = ∑ i₁ ∈ H, ∑ i₂ ∈ H.erase i₁, 1 := by
          refine Finset.sum_congr rfl fun i₁ hi₁ => Finset.sum_congr rfl fun i₂ hi₂ => ?_
          rw [← Finset.card_filter]
          exact huniq i₁ i₂ (Finset.ne_of_mem_erase hi₂).symm
      _ = 20 := by
          have : ∀ i₁ ∈ H, (∑ i₂ ∈ H.erase i₁, (1 : ℕ)) = 4 := by
            intro i₁ hi₁; simp [Finset.card_erase_of_mem hi₁, h5]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, h5]
  have hZ0_eq : ∑ j : Fin 30, (if c j = 0 then 0 else c j - 1) = Z0.card := by
    have hpos : (Finset.univ.filter fun j : Fin 30 => c j ≠ 0).card + Z0.card = 30 := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin 30 => c j ≠ 0) Z0 := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have hne : c j ≠ 0 := (Finset.mem_filter.mp hj1).2
        have hall : ∀ i ∈ H, P i j = false := (Finset.mem_filter.mp hj2).2
        have hzero : c j = 0 := by
          dsimp only [c]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i hi; rw [hall i hi]; exact Bool.false_ne_true
        exact hne hzero
      have hunion : (Finset.univ.filter fun j : Fin 30 => c j ≠ 0) ∪ Z0 = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hcz : c j = 0
        · right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun i hi => ?_⟩
          cases hp : P i j with
          | false => rfl
          | true =>
              have : 0 < c j := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hp⟩⟩
              omega
        · left; exact hcz
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hsum_split : ∑ j : Fin 30, ((if c j = 0 then 0 else c j - 1) + (if c j = 0 then 0 else 1)) =
        ∑ j : Fin 30, c j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hcz : c j = 0 <;> simp [hcz]; omega
    rw [Finset.sum_add_distrib, hsum_c] at hsum_split
    have hcnt : ∑ j : Fin 30, (if c j = 0 then (0 : ℕ) else 1) =
        (Finset.univ.filter fun j : Fin 30 => c j ≠ 0).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => by by_cases h : c j = 0 <;> simp [h]
    rw [hcnt] at hsum_split
    linarith
  have hineq : ∀ j : Fin 30, 2 * (if c j = 0 then 0 else c j - 1) ≤ c j * (c j - 1) := by
    intro j
    rcases c j with _ | _ | _ | n <;> simp
  have heq_iff : ∀ j : Fin 30, (2 * (if c j = 0 then 0 else c j - 1) = c j * (c j - 1)) ↔ c j ≤ 2 := by
    intro j
    rcases c j with _ | _ | _ | n
    · simp
    · simp
    · simp
    · simp
  constructor
  · intro hZ10
    have hsum_eq : ∑ j : Fin 30, 2 * (if c j = 0 then 0 else c j - 1) =
        ∑ j : Fin 30, c j * (c j - 1) := by
      rw [← Finset.mul_sum, hZ0_eq, hZ10, hsum_pairs]
      norm_num
    intro j
    rw [← heq_iff j]
    by_contra hne
    have hlt : 2 * (if c j = 0 then 0 else c j - 1) < c j * (c j - 1) :=
      lt_of_le_of_ne (hineq j) hne
    have hsum_lt := Finset.sum_lt_sum (fun k _ => hineq k) ⟨j, Finset.mem_univ j, hlt⟩
    omega
  · intro hle2
    have hsum_eq : ∑ j : Fin 30, 2 * (if c j = 0 then 0 else c j - 1) =
        ∑ j : Fin 30, c j * (c j - 1) :=
      Finset.sum_congr rfl fun j _ => (heq_iff j).mpr (hle2 j)
    rw [← Finset.mul_sum, hZ0_eq, hsum_pairs] at hsum_eq
    change Z0.card = 10
    omega

theorem card_f_eq_50_iff_arc (H : Finset (Fin 25)) (h5 : H.card = 5) (h18 : (18 : Fin 25) ∉ H) :
    (f_ag H).card = 50 ↔
      ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, a < b → b < c → colZ5 a.val b.val c.val = false := by
  let Z0 : Finset (Fin 30) := Finset.univ.filter fun j => ∀ i ∈ H, onLine i j = false
  have hf_eq : f_ag H = H ×ˢ Z0 := by
    rw [Finset.ext_iff]
    rintro ⟨i, j⟩
    unfold f_ag
    rw [Finset.mem_filter, Finset.mem_product]
    simp only [hit_ag, Z0, Finset.mem_filter, Finset.mem_univ, true_and, z_iff_not_onLine]
    constructor
    · rintro ⟨_, hi, hz⟩; exact ⟨hi, hz⟩
    · rintro ⟨hi, hz⟩; exact ⟨fun h => h18 (h ▸ hi), hi, hz⟩
  have hf_card : (f_ag H).card = 5 * Z0.card := by
    rw [hf_eq, Finset.card_product, h5]
  have h50_iff_le2 : (f_ag H).card = 50 ↔ ∀ j : Fin 30, (H.filter fun i => onLine i j = true).card ≤ 2 := by
    rw [hf_card]
    have hZ : 5 * Z0.card = 50 ↔ Z0.card = 10 := by omega
    rw [hZ]
    exact double_count_arc onLine deg_point_onLine uniq_line_onLine H h5
  rw [h50_iff_le2]
  constructor
  · intro hle2 a ha b hb c' hc' hab hbc
    cases hcol : colZ5 a.val b.val c'.val with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨j, hza, hzb, hzc⟩ := (col_iff_onLine a b c' hab hbc).mpr hcol
        have hsub : ({a, b, c'} : Finset (Fin 25)) ⊆ H.filter fun i => onLine i j = true := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨ha, hza⟩
          · exact Finset.mem_filter.mpr ⟨hb, hzb⟩
          · exact Finset.mem_filter.mpr ⟨hc', hzc⟩
        have hcard3 : ({a, b, c'} : Finset (Fin 25)).card = 3 := by
          have hab' : a ≠ b := ne_of_lt hab
          have hbc' : b ≠ c' := ne_of_lt hbc
          have hac' : a ≠ c' := ne_of_lt (lt_trans hab hbc)
          simp [Finset.card_insert_of_notMem, hab', hbc', hac']
        have h3le := Finset.card_le_card hsub
        have := hle2 j
        omega
  · intro harc j
    by_contra hgt
    have hge3 : 3 ≤ (H.filter fun i => onLine i j = true).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
    let emb := S.orderEmbOfFin hScard
    have haS : emb 0 ∈ S := Finset.orderEmbOfFin_mem S hScard 0
    have hbS : emb 1 ∈ S := Finset.orderEmbOfFin_mem S hScard 1
    have hcS : emb 2 ∈ S := Finset.orderEmbOfFin_mem S hScard 2
    have ha := Finset.mem_filter.mp (hSsub haS)
    have hb := Finset.mem_filter.mp (hSsub hbS)
    have hc' := Finset.mem_filter.mp (hSsub hcS)
    have hab : emb 0 < emb 1 := emb.strictMono (by decide)
    have hbc : emb 1 < emb 2 := emb.strictMono (by decide)
    have hcolT : colZ5 (emb 0).val (emb 1).val (emb 2).val = true :=
      (col_iff_onLine _ _ _ hab hbc).mp ⟨j, ha.2, hb.2, hc'.2⟩
    have hcolF := harc _ ha.1 _ hb.1 _ hc'.1 hab hbc
    rw [hcolT] at hcolF
    exact Bool.noConfusion hcolF

theorem sum_pow2_lt (S : Finset (Fin 25)) (m : ℕ) (h : ∀ i ∈ S, i.val < m) :
    ∑ i ∈ S, (2 : ℕ) ^ i.val < 2 ^ m := by
  have hsub : S.image Fin.val ⊆ Finset.range m := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (h i hi)
  have hsum_eq : ∑ i ∈ S, (2 : ℕ) ^ i.val = ∑ x ∈ S.image Fin.val, (2 : ℕ) ^ x := by
    rw [Finset.sum_image (fun a _ b _ hab => Fin.ext hab)]
  rw [hsum_eq]
  calc ∑ x ∈ S.image Fin.val, (2 : ℕ) ^ x
      ≤ ∑ x ∈ Finset.range m, (2 : ℕ) ^ x := Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ m := by
        clear hsub hsum_eq h S
        induction m with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem code_ag_inj : Function.Injective code_ag := by
  intro A B hAB
  by_contra hne
  have hsd : (symmDiff A B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  let m : Fin 25 := (symmDiff A B).max' hsd
  have hm : m ∈ symmDiff A B := Finset.max'_mem _ hsd
  have hsplit : ∀ X Y : Finset (Fin 25), code_ag (X \ Y) + code_ag (X ∩ Y) = code_ag X := by
    intro X Y
    unfold code_ag
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
  have h1 := hsplit A B
  have h2 := hsplit B A
  rw [Finset.inter_comm] at h2
  have hABdiff : code_ag (A \ B) = code_ag (B \ A) := by omega
  rw [Finset.mem_symmDiff] at hm
  rcases hm with ⟨hmA, hmB⟩ | ⟨hmB, hmA⟩
  · have hlt : code_ag (B \ A) < 2 ^ m.val := by
      unfold code_ag
      apply sum_pow2_lt
      intro i hi
      have him : i ∈ symmDiff A B := Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hi))
      have hle : i ≤ m := Finset.le_max' _ i him
      have hine : i ≠ m := fun heq => hmB (heq ▸ (Finset.mem_sdiff.mp hi).1)
      exact lt_of_le_of_ne (Fin.le_def.mp hle) (Fin.val_ne_of_ne hine)
    have hge : 2 ^ m.val ≤ code_ag (A \ B) := by
      unfold code_ag
      exact Finset.single_le_sum (f := fun i : Fin 25 => (2 : ℕ) ^ i.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hmA, hmB⟩)
    omega
  · have hlt : code_ag (A \ B) < 2 ^ m.val := by
      unfold code_ag
      apply sum_pow2_lt
      intro i hi
      have him : i ∈ symmDiff A B := Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hi))
      have hle : i ≤ m := Finset.le_max' _ i him
      have hine : i ≠ m := fun heq => hmA (heq ▸ (Finset.mem_sdiff.mp hi).1)
      exact lt_of_le_of_ne (Fin.le_def.mp hle) (Fin.val_ne_of_ne hine)
    have hge : 2 ^ m.val ≤ code_ag (B \ A) := by
      unfold code_ag
      exact Finset.single_le_sum (f := fun i : Fin 25 => (2 : ℕ) ^ i.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hmB, hmA⟩)
    omega

def pow2 (n : ℕ) : ℕ :=
  match n with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384
  | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288
  | 20 => 1048576
  | n => 2 ^ n

theorem pow2_eq (n : ℕ) : pow2 n = 2 ^ n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
    rfl
  | n + 21 => rfl

def codesForE (e : ℕ) : List ℕ :=
  let pe := pow2 e
  ((List.range e).filter (· != 18)).flatMap fun d =>
    let pd := pe + pow2 d
    if pd > 1114181 then [] else
    ((List.range d).filter (· != 18)).flatMap fun c =>
      let pc := pd + pow2 c
      if pc > 1114181 || colZ5 c d e then [] else
      ((List.range c).filter (· != 18)).flatMap fun b =>
        let pb := pc + pow2 b
        if pb > 1114181 || colZ5 b d e || colZ5 b c e || colZ5 b c d then [] else
        ((List.range b).filter (· != 18)).filterMap fun a =>
          let pa := pb + pow2 a
          if pa ≤ 1114181 && !colZ5 a d e && !colZ5 a c e && !colZ5 a c d &&
             !colZ5 a b e && !colZ5 a b d && !colZ5 a b c
          then some pa else none

def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x < y && isStrictlyInc (y :: rest)

theorem isStrictlyInc_pairwise : ∀ L : List ℕ, isStrictlyInc L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
      simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := isStrictlyInc_pairwise (y :: rest) h.2
      refine List.Pairwise.cons ?_ ih
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact h.1
      · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hz')

def validEs : List ℕ := (List.range 21).filter (· != 18)
def prefixCodes : List ℕ := validEs.flatMap codesForE

def checkAll : Bool :=
  let lt20 := ((List.range 20).filter (· != 18)).map fun e =>
    let L := codesForE e
    (L.length, isStrictlyInc L)
  let L20 := codesForE 20
  (lt20.map Prod.fst).sum == 1650 &&
  lt20.all Prod.snd &&
  L20.length == 180 &&
  isStrictlyInc L20 &&
  L20.drop 175 == [1099792, 1101952, 1106432, 1114154, 1114181]

theorem checkAll_true : checkAll = true := by decide +kernel

theorem len_lt20 :
    (((List.range 20).filter (· != 18)).map (fun e => (codesForE e).length)).sum = 1650 := by
  have h := checkAll_true
  simp only [checkAll, Bool.and_eq_true, beq_iff_eq, List.map_map] at h
  exact h.1.1.1.1

theorem len_e20 : (codesForE 20).length = 180 := by
  have h := checkAll_true
  simp only [checkAll, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem tail_e20 : (codesForE 20).drop 175 = [1099792, 1101952, 1106432, 1114154, 1114181] := by
  have h := checkAll_true
  simp only [checkAll, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem sorted_each_e : ∀ e ∈ validEs, (codesForE e).Pairwise (· < ·) := by
  have h := checkAll_true
  simp only [checkAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map] at h
  have hlt20 : ∀ e ∈ (List.range 20).filter (· != 18), isStrictlyInc (codesForE e) = true := by
    intro e he
    exact h.1.1.1.2 ((codesForE e).length, isStrictlyInc (codesForE e)) ⟨e, he, rfl⟩
  have h20 : isStrictlyInc (codesForE 20) = true := h.1.2
  have hv : validEs = (List.range 20).filter (· != 18) ++ [20] := by decide
  intro e he
  rw [hv, List.mem_append, List.mem_singleton] at he
  rcases he with h1 | rfl
  · exact isStrictlyInc_pairwise _ (hlt20 e h1)
  · exact isStrictlyInc_pairwise _ h20

theorem prefix_len : prefixCodes.length = 1830 := by
  have hv : validEs = (List.range 20).filter (· != 18) ++ [20] := by decide
  rw [prefixCodes, hv, List.flatMap_append, List.length_append, List.flatMap_singleton,
      List.length_flatMap, len_lt20, len_e20]

theorem prefix_tail : prefixCodes.drop 1825 = [1099792, 1101952, 1106432, 1114154, 1114181] := by
  have hv : validEs = (List.range 20).filter (· != 18) ++ [20] := by decide
  rw [prefixCodes, hv, List.flatMap_append, List.flatMap_singleton]
  have hl : (((List.range 20).filter (· != 18)).flatMap codesForE).length = 1650 := by
    rw [List.length_flatMap, len_lt20]
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl]
  exact tail_e20

theorem mem_codesForE_bounds {e x : ℕ} (hx : x ∈ codesForE e) :
    2 ^ e < x ∧ x < 2 ^ (e + 1) := by
  simp only [codesForE, List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne] at hx
  obtain ⟨d, ⟨hde, _⟩, hd⟩ := hx
  split_ifs at hd with h1
  · simp at hd
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne] at hd
    obtain ⟨c, ⟨hcd, _⟩, hc⟩ := hd
    split_ifs at hc with h2
    · simp at hc
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne] at hc
      obtain ⟨b, ⟨hbc, _⟩, hb⟩ := hc
      split_ifs at hb with h3
      · simp at hb
      · simp only [List.mem_filterMap, List.mem_filter, List.mem_range, bne_iff_ne] at hb
        obtain ⟨a, ⟨hab, _⟩, ha⟩ := hb
        split_ifs at ha with h4
        simp only [Option.some.injEq] at ha
        subst ha
        simp only [pow2_eq]
        have hpow : ∀ u v : ℕ, u < v → 2 ^ u * 2 ≤ 2 ^ v := fun u v huv => by
          calc 2 ^ u * 2 = 2 ^ (u + 1) := (pow_succ 2 u).symm
            _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) huv
        have h0 : 0 < 2 ^ a := Nat.two_pow_pos a
        have h1' := hpow a b hab
        have h2' := hpow b c hbc
        have h3' := hpow c d hcd
        have h4' := hpow d e hde
        rw [pow_succ]
        omega

theorem prefix_sorted : prefixCodes.Pairwise (· < ·) := by
  rw [prefixCodes, List.pairwise_flatMap]
  refine ⟨fun e he => sorted_each_e e he, ?_⟩
  have hv_sorted : validEs.Pairwise (· < ·) := by decide
  refine hv_sorted.imp ?_
  intro e₁ e₂ hlt x hx y hy
  have hx' := mem_codesForE_bounds hx
  have hy' := mem_codesForE_bounds hy
  have hle : 2 ^ (e₁ + 1) ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by omega) hlt
  omega

theorem mem_prefixCodes_iff (x : ℕ) :
    x ∈ prefixCodes ↔ ∃ H ∈ choices_ag, code_ag H = x ∧ x ≤ 1114181 := by
  constructor
  · intro hx
    simp only [prefixCodes, validEs, List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne] at hx
    obtain ⟨e, ⟨he21, he18⟩, he⟩ := hx
    simp only [codesForE, List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne] at he
    obtain ⟨d, ⟨hde, hd18⟩, hd⟩ := he
    split_ifs at hd with h1
    · simp at hd
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne] at hd
      obtain ⟨c, ⟨hcd, hc18⟩, hc⟩ := hd
      split_ifs at hc with h2
      · simp at hc
      · simp only [List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne] at hc
        obtain ⟨b, ⟨hbc, hb18⟩, hb⟩ := hc
        split_ifs at hb with h3
        · simp at hb
        · simp only [List.mem_filterMap, List.mem_filter, List.mem_range, bne_iff_ne] at hb
          obtain ⟨a, ⟨hab, ha18⟩, ha⟩ := hb
          split_ifs at ha with h4
          simp only [Option.some.injEq] at ha
          subst ha
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                     not_or, not_lt] at h1 h2 h3 h4
          let fa : Fin 25 := ⟨a, by omega⟩
          let fb : Fin 25 := ⟨b, by omega⟩
          let fc : Fin 25 := ⟨c, by omega⟩
          let fd : Fin 25 := ⟨d, by omega⟩
          let fe : Fin 25 := ⟨e, by omega⟩
          let H : Finset (Fin 25) := {fa, fb, fc, fd, fe}
          have hna : fa ∉ ({fb, fc, fd, fe} : Finset (Fin 25)) := by
            simp [Fin.ext_iff, fa, fb, fc, fd, fe]; omega
          have hnb : fb ∉ ({fc, fd, fe} : Finset (Fin 25)) := by
            simp [Fin.ext_iff, fb, fc, fd, fe]; omega
          have hnc : fc ∉ ({fd, fe} : Finset (Fin 25)) := by
            simp [Fin.ext_iff, fc, fd, fe]; omega
          have hnd : fd ∉ ({fe} : Finset (Fin 25)) := by
            simp [Fin.ext_iff, fd, fe]; omega
          have hcard5 : H.card = 5 := by
            simp only [H, Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnb,
                       Finset.card_insert_of_notMem hnc, Finset.card_insert_of_notMem hnd,
                       Finset.card_singleton]
          have h18 : (18 : Fin 25) ∉ H := by
            simp only [H, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, fa, fb, fc, fd, fe]
            omega
          have hcode : code_ag H = pow2 e + pow2 d + pow2 c + pow2 b + pow2 a := by
            simp only [code_ag, H, Finset.sum_insert hna, Finset.sum_insert hnb,
                       Finset.sum_insert hnc, Finset.sum_insert hnd,
                       Finset.sum_singleton, pow2_eq, fa, fb, fc, fd, fe]
            omega
          have hok : ok_ag H := ok_of_card_le_five H (by omega)
          have hf50 : (f_ag H).card = 50 := by
            rw [card_f_eq_50_iff_arc H hcard5 h18]
            intro u hu v hv w hw huv hvw
            simp only [H, Finset.mem_insert, Finset.mem_singleton] at hu hv hw
            have hcde : colZ5 c d e = false := Bool.eq_false_iff.mpr h2.2
            have hbde : colZ5 b d e = false := Bool.eq_false_iff.mpr h3.1.1.2
            have hbce : colZ5 b c e = false := Bool.eq_false_iff.mpr h3.1.2
            have hbcd : colZ5 b c d = false := Bool.eq_false_iff.mpr h3.2
            have hade : colZ5 a d e = false := h4.1.1.1.1.1.2
            have hace : colZ5 a c e = false := h4.1.1.1.1.2
            have hacd : colZ5 a c d = false := h4.1.1.1.2
            have habe : colZ5 a b e = false := h4.1.1.2
            have habd : colZ5 a b d = false := h4.1.2
            have habc : colZ5 a b c = false := h4.2
            rcases hu with rfl | rfl | rfl | rfl | rfl <;>
            rcases hv with rfl | rfl | rfl | rfl | rfl <;>
            rcases hw with rfl | rfl | rfl | rfl | rfl <;>
            simp only [Fin.lt_def, fa, fb, fc, fd, fe] at huv hvw <;>
            omega
          refine ⟨H, ?_, hcode, h4.1.1.1.1.1.1⟩
          unfold choices_ag
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hcard5⟩, h18, hok, hf50, by omega⟩
  · rintro ⟨H, hH, rfl, hle⟩
    unfold choices_ag at hH
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hH
    obtain ⟨⟨_, hcard5⟩, h18, _, hf50, _⟩ := hH
    have harc := (card_f_eq_50_iff_arc H hcard5 h18).mp hf50
    let emb := H.orderEmbOfFin hcard5
    have hmem : ∀ k : Fin 5, emb k ∈ H := fun k => Finset.orderEmbOfFin_mem H hcard5 k
    let a := (emb 0).val; let b := (emb 1).val; let c := (emb 2).val
    let d := (emb 3).val; let e := (emb 4).val
    have hab : a < b := emb.strictMono (by decide)
    have hbc : b < c := emb.strictMono (by decide)
    have hcd : c < d := emb.strictMono (by decide)
    have hde : d < e := emb.strictMono (by decide)
    have hna : emb 0 ∉ ({emb 1, emb 2, emb 3, emb 4} : Finset (Fin 25)) := by simp
    have hnb : emb 1 ∉ ({emb 2, emb 3, emb 4} : Finset (Fin 25)) := by simp
    have hnc : emb 2 ∉ ({emb 3, emb 4} : Finset (Fin 25)) := by simp
    have hnd : emb 3 ∉ ({emb 4} : Finset (Fin 25)) := by simp
    have hH_eq : H = {emb 0, emb 1, emb 2, emb 3, emb 4} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        have hrange : Set.range emb = (H : Set (Fin 25)) := Finset.range_orderEmbOfFin H hcard5
        have hx' : x ∈ Set.range emb := by rw [hrange]; exact hx
        obtain ⟨k, rfl⟩ := hx'
        fin_cases k
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      · rw [hcard5, Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnb,
            Finset.card_insert_of_notMem hnc, Finset.card_insert_of_notMem hnd, Finset.card_singleton]
    have hcode : code_ag H = pow2 e + pow2 d + pow2 c + pow2 b + pow2 a := by
      conv_lhs => rw [hH_eq]
      simp only [code_ag, Finset.sum_insert hna, Finset.sum_insert hnb,
                 Finset.sum_insert hnc, Finset.sum_insert hnd,
                 Finset.sum_singleton, pow2_eq, a, b, c, d, e]
      omega
    have he21 : e < 21 := by
      by_contra hge
      have hge21 : 21 ≤ e := by omega
      have h21 : 2 ^ 21 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) hge21
      have : 2 ^ 21 = 2097152 := by decide
      rw [hcode, pow2_eq] at hle
      omega
    have hne18 : ∀ k : Fin 5, (emb k).val ≠ 18 := fun k hk =>
      h18 (by convert hmem k; exact Fin.ext hk.symm)
    have hcol : ∀ i j k : Fin 5, i < j → j < k →
        colZ5 (emb i).val (emb j).val (emb k).val = false := fun i j k hij hjk =>
      harc _ (hmem i) _ (hmem j) _ (hmem k) (emb.strictMono hij) (emb.strictMono hjk)
    have hpd : ¬ (pow2 e + pow2 d > 1114181) := by rw [hcode] at hle; omega
    have hpc : ((pow2 e + pow2 d + pow2 c > 1114181) || colZ5 c d e) = false := by
      have hcde : colZ5 c d e = false := hcol 2 3 4 (by decide) (by decide)
      have hle' : ¬ (pow2 e + pow2 d + pow2 c > 1114181) := by rw [hcode] at hle; omega
      simp only [hcde, Bool.or_false, decide_eq_false_iff_not]
      exact hle'
    have hpb : ((pow2 e + pow2 d + pow2 c + pow2 b > 1114181) ||
                colZ5 b d e || colZ5 b c e || colZ5 b c d) = false := by
      have h1 : colZ5 b d e = false := hcol 1 3 4 (by decide) (by decide)
      have h2 : colZ5 b c e = false := hcol 1 2 4 (by decide) (by decide)
      have h3 : colZ5 b c d = false := hcol 1 2 3 (by decide) (by decide)
      have hle' : ¬ (pow2 e + pow2 d + pow2 c + pow2 b > 1114181) := by rw [hcode] at hle; omega
      simp only [h1, h2, h3, Bool.or_false, decide_eq_false_iff_not]
      exact hle'
    have hpa : (pow2 e + pow2 d + pow2 c + pow2 b + pow2 a ≤ 1114181 &&
                !colZ5 a d e && !colZ5 a c e && !colZ5 a c d &&
                !colZ5 a b e && !colZ5 a b d && !colZ5 a b c) = true := by
      have h1 : colZ5 a d e = false := hcol 0 3 4 (by decide) (by decide)
      have h2 : colZ5 a c e = false := hcol 0 2 4 (by decide) (by decide)
      have h3 : colZ5 a c d = false := hcol 0 2 3 (by decide) (by decide)
      have h4 : colZ5 a b e = false := hcol 0 1 4 (by decide) (by decide)
      have h5 : colZ5 a b d = false := hcol 0 1 3 (by decide) (by decide)
      have h6 : colZ5 a b c = false := hcol 0 1 2 (by decide) (by decide)
      simp only [h1, h2, h3, h4, h5, h6, Bool.not_false, Bool.and_true, decide_eq_true_eq]
      rw [← hcode]; exact hle
    rw [prefixCodes, List.mem_flatMap]
    refine ⟨e, ?_, ?_⟩
    · simp only [validEs, List.mem_filter, List.mem_range, bne_iff_ne]; exact ⟨he21, hne18 4⟩
    · rw [codesForE, List.mem_flatMap]
      refine ⟨d, ?_, ?_⟩
      · simp only [List.mem_filter, List.mem_range, bne_iff_ne]; exact ⟨hde, hne18 3⟩
      · simp only [hpd, ite_false, List.mem_flatMap]
        refine ⟨c, ?_, ?_⟩
        · simp only [List.mem_filter, List.mem_range, bne_iff_ne]; exact ⟨hcd, hne18 2⟩
        · simp only [hpc, Bool.false_eq_true, ite_false, List.mem_flatMap]
          refine ⟨b, ?_, ?_⟩
          · simp only [List.mem_filter, List.mem_range, bne_iff_ne]; exact ⟨hbc, hne18 1⟩
          · simp only [hpb, Bool.false_eq_true, ite_false, List.mem_filterMap]
            refine ⟨a, ?_, ?_⟩
            · simp only [List.mem_filter, List.mem_range, bne_iff_ne]; exact ⟨hab, hne18 0⟩
            · simp only [hpa, ite_true, hcode]

theorem count_lt_in_sorted {L : List ℕ} (hS : L.Pairwise (· < ·)) {i : ℕ} (hi : i < L.length) :
    (L.toFinset.filter fun y => y < L[i]).card = i := by
  have hmono : ∀ j k : Fin L.length, j < k → L[j.val] < L[k.val] := fun j k hjk =>
    List.pairwise_iff_getElem.mp hS j.val k.val j.isLt k.isLt hjk
  have hinj : Function.Injective (fun j : Fin L.length => L[j.val]) := by
    intro j k hjk
    rcases lt_trichotomy j k with h | rfl | h
    · exact absurd hjk (ne_of_lt (hmono j k h))
    · rfl
    · exact absurd hjk (ne_of_gt (hmono k j h))
  have hset : L.toFinset.filter (fun y => y < L[i]) =
      ((Finset.univ : Finset (Fin L.length)).filter fun j => j.val < i).image (fun j => L[j.val]) := by
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hyL, hylt⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyL
      refine ⟨⟨j, hj⟩, ?_, rfl⟩
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · exact lt_irrefl _ hylt
      · exact absurd (hmono ⟨i, hi⟩ ⟨j, hj⟩ hlt) (not_lt.mpr (le_of_lt hylt))
    · rintro ⟨j, hji, rfl⟩
      exact ⟨List.getElem_mem j.isLt, hmono j ⟨i, hi⟩ hji⟩
  rw [hset, Finset.card_image_of_injective _ hinj]
  have hbij : ((Finset.univ : Finset (Fin L.length)).filter fun j => j.val < i).card =
      (Finset.range i).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk
      have hki : k < i := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_trans hki hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, rfl⟩
  rw [hbij, Finset.card_range]

theorem mem_drop_of_getElem {L : List ℕ} {k i : ℕ} (hi : i < L.length) (hki : k ≤ i) :
    L[i] ∈ L.drop k := by
  have hidx : i - k < (L.drop k).length := by rw [List.length_drop]; omega
  have heq : (L.drop k)[i - k] = L[i] := by rw [List.getElem_drop]; congr 1; omega
  rw [← heq]
  exact List.getElem_mem hidx

theorem getElem_drop_eq {L : List ℕ} {k j : ℕ} (hj : j < (L.drop k).length)
    (hjk : k + j < L.length) : (L.drop k)[j] = L[k + j] := List.getElem_drop

theorem main_ag25_of_list (L : List ℕ)
    (hL_len : L.length = 1830)
    (hL_tail : L.drop 1825 = [1099792, 1101952, 1106432, 1114154, 1114181])
    (hL_sorted : L.Pairwise (· < ·))
    (hL_iff : ∀ x, x ∈ L ↔ ∃ H ∈ choices_ag, code_ag H = x ∧ x ≤ 1114181) :
    let lessCount := fun H : Finset (Fin 25) => (choices_ag.filter fun G => code_ag G < code_ag H).card
    let pack365 := choices_ag.filter fun H => lessCount H / 5 = 365
    pack365.card = 5 ∧ pack365.image code_ag = {1099792,1101952,1106432,1114154,1114181} := by
  intro lessCount pack365
  let C_le := choices_ag.filter fun H => code_ag H ≤ 1114181
  have hImg_le : C_le.image code_ag = L.toFinset := by
    ext x
    simp only [C_le, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, hL_iff]
    constructor
    · rintro ⟨H, ⟨hH, hle⟩, rfl⟩; exact ⟨H, hH, rfl, hle⟩
    · rintro ⟨H, hH, rfl, hle⟩; exact ⟨H, ⟨hH, hle⟩, rfl⟩
  have hCard_le : C_le.card = 1830 := by
    rw [← Finset.card_image_of_injective C_le code_ag_inj, hImg_le,
        List.toFinset_card_of_nodup (hL_sorted.imp fun h => ne_of_lt h), hL_len]
  have hImg365 : pack365.image code_ag = {1099792,1101952,1106432,1114154,1114181} := by
    have htarget : ({1099792,1101952,1106432,1114154,1114181} : Finset ℕ) =
        (L.drop 1825).toFinset := by
      rw [hL_tail]; ext x; simp
    rw [htarget]
    ext x
    simp only [pack365, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨H, ⟨hH, hdiv⟩, rfl⟩
      have hle : code_ag H ≤ 1114181 := by
        by_contra hgt
        have hsub : C_le ⊆ choices_ag.filter fun G => code_ag G < code_ag H := by
          intro G hG
          obtain ⟨hGc, hGle⟩ := Finset.mem_filter.mp hG
          exact Finset.mem_filter.mpr ⟨hGc, by omega⟩
        have hge : 1830 ≤ lessCount H := by
          calc 1830 = C_le.card := hCard_le.symm
            _ ≤ lessCount H := Finset.card_le_card hsub
        omega
      have hxP : code_ag H ∈ L := (hL_iff _).mpr ⟨H, hH, rfl, hle⟩
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hxP
      have hlc : lessCount H = i := by
        have hlt_eq : (choices_ag.filter fun G => code_ag G < code_ag H).image code_ag =
            L.toFinset.filter fun y => y < L[i] := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, hL_iff, hget]
          constructor
          · rintro ⟨G, ⟨hGc, hGlt⟩, rfl⟩; exact ⟨⟨G, hGc, rfl, by omega⟩, hGlt⟩
          · rintro ⟨⟨G, hGc, rfl, _⟩, hGlt⟩; exact ⟨G, ⟨hGc, hGlt⟩, rfl⟩
        calc lessCount H
            = ((choices_ag.filter fun G => code_ag G < code_ag H).image code_ag).card :=
              (Finset.card_image_of_injective _ code_ag_inj).symm
          _ = (L.toFinset.filter fun y => y < L[i]).card := by rw [hlt_eq]
          _ = i := count_lt_in_sorted hL_sorted hi
      rw [hlc] at hdiv
      have hi1825 : 1825 ≤ i := by omega
      rw [← hget]
      exact mem_drop_of_getElem hi hi1825
    · intro hxDrop
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxDrop
      have hj5 : j < 5 := by rw [List.length_drop, hL_len] at hj; omega
      have hi : 1825 + j < L.length := by omega
      have hget : (L.drop 1825)[j] = L[1825 + j] := List.getElem_drop
      rw [hget]
      have hxP : L[1825 + j] ∈ L := List.getElem_mem hi
      obtain ⟨H, hH, hcode, hle⟩ := (hL_iff _).mp hxP
      refine ⟨H, ⟨hH, ?_⟩, hcode⟩
      have hlc : lessCount H = 1825 + j := by
        have hlt_eq : (choices_ag.filter fun G => code_ag G < code_ag H).image code_ag =
            L.toFinset.filter fun y => y < L[1825 + j] := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, hL_iff, hcode]
          constructor
          · rintro ⟨G, ⟨hGc, hGlt⟩, rfl⟩; exact ⟨⟨G, hGc, rfl, by omega⟩, hGlt⟩
          · rintro ⟨⟨G, hGc, rfl, _⟩, hGlt⟩; exact ⟨G, ⟨hGc, hGlt⟩, rfl⟩
        calc lessCount H
            = ((choices_ag.filter fun G => code_ag G < code_ag H).image code_ag).card :=
              (Finset.card_image_of_injective _ code_ag_inj).symm
          _ = (L.toFinset.filter fun y => y < L[1825 + j]).card := by rw [hlt_eq]
          _ = 1825 + j := count_lt_in_sorted hL_sorted hi
      rw [hlc]; omega
  refine ⟨?_, hImg365⟩
  rw [← Finset.card_image_of_injective pack365 code_ag_inj, hImg365]
  decide

theorem main_ag25 :
    let lessCount := fun H : Finset (Fin 25) => (choices_ag.filter fun G => code_ag G < code_ag H).card
    let pack365 := choices_ag.filter fun H => lessCount H / 5 = 365
    pack365.card = 5 ∧ pack365.image code_ag = {1099792,1101952,1106432,1114154,1114181} :=
  main_ag25_of_list prefixCodes prefix_len prefix_tail prefix_sorted mem_prefixCodes_iff

end AG25Rank365

open AG25Rank365 in
theorem t_ee7e3613a10a :
  let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let z := fun (i : Fin 25) (j : Fin 30) ↦ (M.getD i.val 0).testBit j.val = false; let hit := fun (S : Finset (Fin 25)) (p : Fin 25 × Fin 30) ↦ p.1 ∈ S ∧ ∀ i ∈ S, z i p.2; let f := fun s : Finset (Fin 25) ↦ Finset.univ.filter (fun p : Fin 25 × Fin 30 ↦ p.1 ≠ 18 ∧ hit s p); let ok := fun s : Finset (Fin 25) ↦ ∀ i : Fin 25, (∀ j : Fin 30, (∀ a ∈ s, z a j) → z i j) → i ∈ s; let start := fun H : Finset (Fin 25) ↦ ok H ∧ (f H).card = 50 ∧ H.card ≤ 5; let choices := ((Finset.univ : Finset (Fin 25)).powersetCard 5).filter fun H ↦ 18 ∉ H ∧ start H; let code := fun H : Finset (Fin 25) ↦ ∑ i ∈ H, (2:ℕ)^i.val; let lessCount := fun H : Finset (Fin 25) ↦ (choices.filter fun G ↦ LT.lt (code G) (code H)).card; let packOf := fun k : ℕ ↦ choices.filter fun H ↦ lessCount H / 5 = k; (packOf 365).card = 5 ∧ (packOf 365).image code = {1099792,1101952,1106432,1114154,1114181} := by
  intro M z hit f ok start choices code lessCount packOf
  have hf : ∀ s, f s = f_ag s := by
    intro s
    rw [Finset.ext_iff]
    rintro ⟨i, j⟩
    dsimp only [f]
    unfold f_ag
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  have hchoices : choices = choices_ag := by
    rw [Finset.ext_iff]
    intro H
    dsimp only [choices]
    unfold choices_ag
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [start, start_ag, ok, ok_ag, z, z_ag, M, M_ag, hf]
  have hcode : code = code_ag := rfl
  have hpack : packOf 365 = choices_ag.filter fun H =>
      (choices_ag.filter fun G => code_ag G < code_ag H).card / 5 = 365 := by
    rw [Finset.ext_iff]
    intro H
    conv_lhs => dsimp only [packOf, lessCount]; rw [Finset.mem_filter]
    conv_rhs => rw [Finset.mem_filter]
    rw [hchoices, hcode]
  rw [hpack, hcode]
  exact main_ag25

#print axioms t_ee7e3613a10a

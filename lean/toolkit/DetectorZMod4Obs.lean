import Mathlib

/-!
# KBL Toolkit Brick 2ni: Affine Edge-Linear Detector Invariants & ZMod 4 Obstructions

**DMP / PDL IM Frame**
- **COUNT:** 10 edges `Edge5 := {p : Fin 5 × Fin 5 // p.1 < p.2}`, 5 vertices `Fin 5`,
  3 colours `Fin 3`, 5 four-clique subgraphs `K4(v)`, 1 complete graph `K5`,
  general matrix size `d : ℕ` over any `CommRing R` and specifically `d = 4` over `ZMod 4`.
- **WHY-LINKS:**
  - Directly targets pnp row `cb3ee2822fa5` (180p L3 t2, open, parent `cfc35b123259`,
    owner `lead-equal`): existence of a 4×4 `ZMod 4` affine edge-linear determinant detector
    of `3COL_5`, and supports the `3COL_5` detector family (`74a954afc86a`, `dc64d85a5c52`,
    `554a62713500`, `9a62dbde9bd4`).
  - Extends bricks `2ne` (`Fin5DetectorNec.lean`) and `2ng` (`Fin5K4FreeEquiv.lean`) with:
    1. `GL_d(R)` two-sided unit-matrix invariance and transpose invariance over any `CommRing R`
       (valid even with zero divisors such as `ZMod 4`).
    2. Vertex-permutation (`Equiv.Perm (Fin 5)`) symmetry on `Edge5`.
    3. Exact `3COL_5 ↔ K4-free` bridge on `cb3ee2822fa5`'s `Edge5` type, plus `M0.det ≠ 0`,
       `K4(v)`-vanishing, and `K5`-vanishing.
    4. `ZMod 4 → ZMod 2` ring-homomorphism descent (`det ≠ 0` mod 2 implies `IsUnit det` and
       `det ≠ 0` mod 4; `K4`-vanishing descends to `ZMod 2`).
    5. Unit-normalized `M0 = 1` reduction when `IsUnit M0.det`, plus integer-lift bridge
       matching `cb3ee2822fa5`'s ASK hint ("scale and pad the Q witness ... and reduce mod 4").
- **TICKS:** Algebraic reductions over `CommRing R` and finite `Fin 5`/`ZMod 4` checks; zero `sorry`,
  no `native_decide`, standard axioms only.
- **BREAK:**
  1. `break_zmod4_nonunit_det`: explicit 4×4 matrix over `ZMod 4` with `det = 2 ≠ 0` that is
     NOT a unit (`¬ IsUnit M.det`) and whose `ZMod 2` reduction has `det = 0`, proving that
     over `ZMod 4` (unlike fields) `det ≠ 0` strictly weakens `IsUnit det` and does not
     automatically normalize `M0` to `1`.
  2. `break_zmod4_nonunit_scaling`: multiplying `1 : Matrix (Fin 4) (Fin 4) (ZMod 4)` by the
     nonzero scalar `2 : ZMod 4` kills `det ≠ 0` (`det (2 • I_4) = 16 = 0`), showing why
     `IsUnit P.det` cannot be weakened to `P ≠ 0` in `GL`-invariance over `ZMod 4`.
-/

namespace KBL.DetectorZMod4Obs

open Matrix Finset

/-- The 10 unordered edges on `Fin 5`, matching `cb3ee2822fa5`'s exact edge type. -/
abbrev Edge5 := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- 3-colourability predicate on `Edge5 → Bool`, matching `cb3ee2822fa5` verbatim. -/
def ThreeCol5 (x : Edge5 → Bool) : Prop :=
  ∃ c : Fin 5 → Fin 3, ∀ e : Edge5, x e = true → c e.1.1 ≠ c e.1.2

/-- Affine edge-linear matrix family evaluated at a 5-vertex graph `x : Edge5 → Bool`. -/
def evalMat {R : Type*} [CommRing R] {d : ℕ}
    (M0 : Matrix (Fin d) (Fin d) R) (Me : Edge5 → Matrix (Fin d) (Fin d) R)
    (x : Edge5 → Bool) : Matrix (Fin d) (Fin d) R :=
  M0 + ∑ e : Edge5, if x e = true then Me e else 0

/-- An affine `d × d` determinant detector of `3COL_5` over a `CommRing R`. -/
def IsDetector {R : Type*} [CommRing R] {d : ℕ}
    (M0 : Matrix (Fin d) (Fin d) R) (Me : Edge5 → Matrix (Fin d) (Fin d) R) : Prop :=
  ∀ x : Edge5 → Bool, (evalMat M0 Me x).det ≠ 0 ↔ ThreeCol5 x

/-- Exact formal statement of pnp row `cb3ee2822fa5` (180p L3 t2, open). -/
def Hub_cb3ee2822fa5 : Prop :=
  ∃ (M0 : Matrix (Fin 4) (Fin 4) (ZMod 4))
    (Me : Edge5 → Matrix (Fin 4) (Fin 4) (ZMod 4)),
    ∀ x : Edge5 → Bool,
      (M0 + ∑ e, if x e = true then Me e else 0).det ≠ 0 ↔
        ∃ c : Fin 5 → Fin 3, ∀ e : Edge5, x e = true → c e.1.1 ≠ c e.1.2

theorem hub_cb3ee2822fa5_iff :
    Hub_cb3ee2822fa5 ↔
      ∃ (M0 : Matrix (Fin 4) (Fin 4) (ZMod 4))
        (Me : Edge5 → Matrix (Fin 4) (Fin 4) (ZMod 4)),
        IsDetector M0 Me :=
  Iff.rfl

/-! ### Section 1: Graph-theoretic primitives on `Edge5` -/

/-- The empty graph on `Fin 5`. -/
def emptyGraph : Edge5 → Bool := fun _ => false

/-- The complete graph `K_5` on `Fin 5`. -/
def k5Graph : Edge5 → Bool := fun _ => true

/-- The 4-clique omitting vertex `v : Fin 5`. -/
def k4Graph (v : Fin 5) : Edge5 → Bool :=
  fun e => decide (e.1.1 ≠ v ∧ e.1.2 ≠ v)

theorem threeCol5_empty : ThreeCol5 emptyGraph :=
  ⟨fun _ => 0, fun _ h => by simp [emptyGraph] at h⟩

/-- Every `K_4` subgraph on `Fin 5` fails to be 3-colourable (pigeonhole on 4 vertices → 3 colours). -/
theorem not_threeCol5_k4 (v : Fin 5) : ¬ ThreeCol5 (k4Graph v) := by
  rintro ⟨c, hc⟩
  have hcard : Fintype.card {u : Fin 5 // u ≠ v} = 4 := by
    fin_cases v <;> decide
  have hlt : Fintype.card (Fin 3) < Fintype.card {u : Fin 5 // u ≠ v} := by
    rw [hcard, Fintype.card_fin]; omega
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, hcab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun u : {u : Fin 5 // u ≠ v} => c u.1) hlt
  have hne : a ≠ b := fun h => hab (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with hlt_ab | hgt_ab
  · exact hc ⟨(a, b), hlt_ab⟩ (by simp [k4Graph, ha, hb]) hcab
  · exact hc ⟨(b, a), hgt_ab⟩ (by simp [k4Graph, hb, ha]) hcab.symm

theorem not_threeCol5_k5 : ¬ ThreeCol5 k5Graph := by
  intro ⟨c, hc⟩
  exact not_threeCol5_k4 0 ⟨c, fun e _ => hc e rfl⟩

/-- Helper: two edges with the same unordered endpoints are equal. -/
private theorem edge5_eq_of_ends {e e' : Edge5} {p q : Fin 5}
    (h1 : (e'.1.1 = p ∧ e'.1.2 = q) ∨ (e'.1.1 = q ∧ e'.1.2 = p))
    (h2 : (e.1.1 = p ∧ e.1.2 = q) ∨ (e.1.1 = q ∧ e.1.2 = p)) : e = e' := by
  rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases h2 with ⟨ep, eq⟩ | ⟨ep, eq⟩
  · exact Subtype.ext (Prod.ext (ep.trans hp.symm) (eq.trans hq.symm))
  · exfalso; have hlt1 := e.2; rw [ep, eq] at hlt1; have hlt2 := e'.2; rw [hp, hq] at hlt2
    exact lt_asymm hlt1 hlt2
  · exfalso; have hlt1 := e.2; rw [ep, eq] at hlt1; have hlt2 := e'.2; rw [hp, hq] at hlt2
    exact lt_asymm hlt1 hlt2
  · exact Subtype.ext (Prod.ext (ep.trans hp.symm) (eq.trans hq.symm))

/-- Exact `3COL_5 ↔ K4-free` equivalence on `Edge5 → Bool`. -/
theorem threeCol5_iff_k4Free (x : Edge5 → Bool) :
    ThreeCol5 x ↔ ∀ v : Fin 5, ∃ e : Edge5, e.1.1 ≠ v ∧ e.1.2 ≠ v ∧ x e = false := by
  constructor
  · intro h v
    by_contra hno
    push Not at hno
    apply not_threeCol5_k4 v
    rcases h with ⟨c, hc⟩
    refine ⟨c, fun e he => hc e ?_⟩
    simp only [k4Graph, decide_eq_true_eq] at he
    have hne : x e ≠ false := hno e he.1 he.2
    cases hxe : x e with
    | true => rfl
    | false => exact absurd hxe hne
  · intro hfree
    classical
    obtain ⟨e0, _, _, he0⟩ := hfree 0
    let S : Finset (Fin 5) := (Finset.univ.erase e0.1.1).erase e0.1.2
    have hScard : S.card = 3 := by
      have hne : e0.1.1 ≠ e0.1.2 := ne_of_lt e0.2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    by_cases hpair : ∃ e1 : Edge5, e1.1.1 ∈ S ∧ e1.1.2 ∈ S ∧ x e1 = false
    · rcases hpair with ⟨e1, h1, h2, he1⟩
      refine ⟨fun u =>
        if u = e0.1.1 ∨ u = e0.1.2 then 0
        else if u = e1.1.1 ∨ u = e1.1.2 then 1
        else 2, ?_⟩
      intro e hxe
      dsimp only
      have he0_ne : e ≠ e0 := fun h => by rw [h, he0] at hxe; exact Bool.false_ne_true hxe
      have he1_ne : e ≠ e1 := fun h => by rw [h, he1] at hxe; exact Bool.false_ne_true hxe
      have hne_e : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      by_cases hA : e.1.1 = e0.1.1 ∨ e.1.1 = e0.1.2 <;>
      by_cases hB : e.1.2 = e0.1.1 ∨ e.1.2 = e0.1.2
      · exfalso
        rcases hA with ha | ha <;> rcases hB with hb | hb
        · exact hne_e (ha.trans hb.symm)
        · exact he0_ne (Subtype.ext (Prod.ext ha hb))
        · have := e.2; rw [ha, hb] at this; exact lt_asymm e0.2 this
        · exact hne_e (ha.trans hb.symm)
      · simp only [hA, hB, ite_true, ite_false]; split_ifs <;> decide
      · simp only [hA, hB, ite_true, ite_false]; split_ifs <;> decide
      · simp only [hA, hB, ite_false]
        by_cases hC : e.1.1 = e1.1.1 ∨ e.1.1 = e1.1.2 <;>
        by_cases hD : e.1.2 = e1.1.1 ∨ e.1.2 = e1.1.2
        · exfalso
          rcases hC with hc | hc <;> rcases hD with hd | hd
          · exact hne_e (hc.trans hd.symm)
          · exact he1_ne (Subtype.ext (Prod.ext hc hd))
          · have := e.2; rw [hc, hd] at this; exact lt_asymm e1.2 this
          · exact hne_e (hc.trans hd.symm)
        · simp only [hC, hD, ite_true, ite_false]; decide
        · simp only [hC, hD, ite_true, ite_false]; decide
        · exfalso
          push Not at hA hB hC hD
          have hS1 : e.1.1 ∈ S := by simp [S, Finset.mem_erase, hA.1, hA.2]
          have hS2 : e.1.2 ∈ S := by simp [S, Finset.mem_erase, hB.1, hB.2]
          have hrem : ((S.erase e1.1.1).erase e1.1.2).card = 1 := by
            have hne1 : e1.1.1 ≠ e1.1.2 := ne_of_lt e1.2
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne1.symm, h2⟩),
                Finset.card_erase_of_mem h1, hScard]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem
          have h1z : e.1.1 ∈ (S.erase e1.1.1).erase e1.1.2 := by
            simp [Finset.mem_erase, hC.2, hC.1, hS1]
          have h2z : e.1.2 ∈ (S.erase e1.1.1).erase e1.1.2 := by
            simp [Finset.mem_erase, hD.2, hD.1, hS2]
          rw [hz, Finset.mem_singleton] at h1z h2z
          exact hne_e (h1z.trans h2z.symm)
    · push Not at hpair
      obtain ⟨ea, ha1, ha2, hea⟩ := hfree e0.1.2
      obtain ⟨eb, hb1, hb2, heb⟩ := hfree e0.1.1
      have ha_inc : ea.1.1 = e0.1.1 ∨ ea.1.2 = e0.1.1 := by
        by_contra hnot; push Not at hnot
        have h1 : ea.1.1 ∈ S := by simp [S, Finset.mem_erase, ha1, hnot.1]
        have h2 : ea.1.2 ∈ S := by simp [S, Finset.mem_erase, ha2, hnot.2]
        exact absurd (hpair ea h1 h2) (by rw [hea]; decide)
      have hb_inc : eb.1.1 = e0.1.2 ∨ eb.1.2 = e0.1.2 := by
        by_contra hnot; push Not at hnot
        have h1 : eb.1.1 ∈ S := by simp [S, Finset.mem_erase, hb1, hnot.1]
        have h2 : eb.1.2 ∈ S := by simp [S, Finset.mem_erase, hb2, hnot.2]
        exact absurd (hpair eb h1 h2) (by rw [heb]; decide)
      let u : Fin 5 := if ea.1.1 = e0.1.1 then ea.1.2 else ea.1.1
      let w : Fin 5 := if eb.1.1 = e0.1.2 then eb.1.2 else eb.1.1
      have huS : u ∈ S := by
        dsimp [u]
        split_ifs with h
        · have hne : ea.1.2 ≠ e0.1.1 := by rw [← h]; exact ne_of_gt ea.2
          simp [S, Finset.mem_erase, ha2, hne]
        · simp [S, Finset.mem_erase, ha1, h]
      have hwS : w ∈ S := by
        dsimp [w]
        split_ifs with h
        · have hne : eb.1.2 ≠ e0.1.2 := by rw [← h]; exact ne_of_gt eb.2
          simp [S, Finset.mem_erase, hne, hb2]
        · simp [S, Finset.mem_erase, h, hb1]
      have hea_ends : (ea.1.1 = e0.1.1 ∧ ea.1.2 = u) ∨ (ea.1.1 = u ∧ ea.1.2 = e0.1.1) := by
        dsimp [u]; rcases ha_inc with h | h
        · left; exact ⟨h, by simp [h]⟩
        · right; have hne : ea.1.1 ≠ e0.1.1 := by rw [← h]; exact ne_of_lt ea.2
          exact ⟨by simp [hne], h⟩
      have heb_ends : (eb.1.1 = e0.1.2 ∧ eb.1.2 = w) ∨ (eb.1.1 = w ∧ eb.1.2 = e0.1.2) := by
        dsimp [w]; rcases hb_inc with h | h
        · left; exact ⟨h, by simp [h]⟩
        · right; have hne : eb.1.1 ≠ e0.1.2 := by rw [← h]; exact ne_of_lt eb.2
          exact ⟨by simp [hne], h⟩
      by_cases huw : u = w
      · have hrem : (S.erase u).card = 2 := by rw [Finset.card_erase_of_mem huS, hScard]
        obtain ⟨z1, z2, hz12, hSu⟩ := Finset.card_eq_two.mp hrem
        refine ⟨fun t =>
          if t = e0.1.1 ∨ t = e0.1.2 ∨ t = u then 0
          else if t = z1 then 1
          else 2, ?_⟩
        intro e hxe
        dsimp only
        have he0_ne : e ≠ e0 := fun h => by rw [h, he0] at hxe; exact Bool.false_ne_true hxe
        have hea_ne : e ≠ ea := fun h => by rw [h, hea] at hxe; exact Bool.false_ne_true hxe
        have heb_ne : e ≠ eb := fun h => by rw [h, heb] at hxe; exact Bool.false_ne_true hxe
        have hne_e : e.1.1 ≠ e.1.2 := ne_of_lt e.2
        have heb_ends' : (eb.1.1 = e0.1.2 ∧ eb.1.2 = u) ∨ (eb.1.1 = u ∧ eb.1.2 = e0.1.2) := by
          rwa [huw]
        by_cases hA : e.1.1 = e0.1.1 ∨ e.1.1 = e0.1.2 ∨ e.1.1 = u <;>
        by_cases hB : e.1.2 = e0.1.1 ∨ e.1.2 = e0.1.2 ∨ e.1.2 = u
        · exfalso
          rcases hA with ha | ha | ha <;> rcases hB with hb | hb | hb
          · exact hne_e (ha.trans hb.symm)
          · exact he0_ne (Subtype.ext (Prod.ext ha hb))
          · exact hea_ne (edge5_eq_of_ends hea_ends (Or.inl ⟨ha, hb⟩))
          · have := e.2; rw [ha, hb] at this; exact lt_asymm e0.2 this
          · exact hne_e (ha.trans hb.symm)
          · exact heb_ne (edge5_eq_of_ends heb_ends' (Or.inl ⟨ha, hb⟩))
          · exact hea_ne (edge5_eq_of_ends hea_ends (Or.inr ⟨ha, hb⟩))
          · exact heb_ne (edge5_eq_of_ends heb_ends' (Or.inr ⟨ha, hb⟩))
          · exact hne_e (ha.trans hb.symm)
        · simp only [hA, hB, ite_true, ite_false]; split_ifs <;> decide
        · simp only [hA, hB, ite_true, ite_false]; split_ifs <;> decide
        · simp only [hA, hB, ite_false]
          push Not at hA hB
          have h1m : e.1.1 ∈ S.erase u := by simp [S, Finset.mem_erase, hA.1, hA.2.1, hA.2.2]
          have h2m : e.1.2 ∈ S.erase u := by simp [S, Finset.mem_erase, hB.1, hB.2.1, hB.2.2]
          rw [hSu, Finset.mem_insert, Finset.mem_singleton] at h1m h2m
          rcases h1m with h1z | h1z <;> rcases h2m with h2z | h2z
          · exact absurd (h1z.trans h2z.symm) hne_e
          · simp only [h1z, show e.1.2 ≠ z1 by rw [h2z]; exact hz12.symm, ite_true, ite_false]; decide
          · simp only [h2z, show e.1.1 ≠ z1 by rw [h1z]; exact hz12.symm, ite_true, ite_false]; decide
          · exact absurd (h1z.trans h2z.symm) hne_e
      · have hrem : ((S.erase u).erase w).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huw, hwS⟩),
              Finset.card_erase_of_mem huS, hScard]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem
        refine ⟨fun t =>
          if t = e0.1.1 ∨ t = u then 0
          else if t = e0.1.2 ∨ t = w then 1
          else 2, ?_⟩
        intro e hxe
        dsimp only
        have hea_ne : e ≠ ea := fun h => by rw [h, hea] at hxe; exact Bool.false_ne_true hxe
        have heb_ne : e ≠ eb := fun h => by rw [h, heb] at hxe; exact Bool.false_ne_true hxe
        have hne_e : e.1.1 ≠ e.1.2 := ne_of_lt e.2
        by_cases hA : e.1.1 = e0.1.1 ∨ e.1.1 = u <;>
        by_cases hB : e.1.2 = e0.1.1 ∨ e.1.2 = u
        · exfalso
          rcases hA with ha | ha <;> rcases hB with hb | hb
          · exact hne_e (ha.trans hb.symm)
          · exact hea_ne (edge5_eq_of_ends hea_ends (Or.inl ⟨ha, hb⟩))
          · exact hea_ne (edge5_eq_of_ends hea_ends (Or.inr ⟨ha, hb⟩))
          · exact hne_e (ha.trans hb.symm)
        · simp only [hA, hB, ite_true, ite_false]; split_ifs <;> decide
        · simp only [hA, hB, ite_true, ite_false]; split_ifs <;> decide
        · simp only [hA, hB, ite_false]
          by_cases hC : e.1.1 = e0.1.2 ∨ e.1.1 = w <;>
          by_cases hD : e.1.2 = e0.1.2 ∨ e.1.2 = w
          · exfalso
            rcases hC with hc | hc <;> rcases hD with hd | hd
            · exact hne_e (hc.trans hd.symm)
            · exact heb_ne (edge5_eq_of_ends heb_ends (Or.inl ⟨hc, hd⟩))
            · exact heb_ne (edge5_eq_of_ends heb_ends (Or.inr ⟨hc, hd⟩))
            · exact hne_e (hc.trans hd.symm)
          · simp only [hC, hD, ite_true, ite_false]; decide
          · simp only [hC, hD, ite_true, ite_false]; decide
          · exfalso
            push Not at hA hB hC hD
            have h1z : e.1.1 ∈ (S.erase u).erase w := by
              simp [S, Finset.mem_erase, hA.1, hA.2, hC.1, hC.2]
            have h2z : e.1.2 ∈ (S.erase u).erase w := by
              simp [S, Finset.mem_erase, hB.1, hB.2, hD.1, hD.2]
            rw [hz, Finset.mem_singleton] at h1z h2z
            exact hne_e (h1z.trans h2z.symm)

/-! ### Section 2: General `CommRing R` detector invariants -/

theorem detector_M0_det_ne_zero {R : Type*} [CommRing R] {d : ℕ}
    {M0 : Matrix (Fin d) (Fin d) R} {Me : Edge5 → Matrix (Fin d) (Fin d) R}
    (h : IsDetector M0 Me) : M0.det ≠ 0 := by
  have := (h emptyGraph).mpr threeCol5_empty
  simpa [evalMat, emptyGraph] using this

theorem detector_k4_det_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    {M0 : Matrix (Fin d) (Fin d) R} {Me : Edge5 → Matrix (Fin d) (Fin d) R}
    (h : IsDetector M0 Me) (v : Fin 5) : (evalMat M0 Me (k4Graph v)).det = 0 := by
  by_contra hne
  exact not_threeCol5_k4 v ((h (k4Graph v)).mp hne)

theorem detector_k5_det_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    {M0 : Matrix (Fin d) (Fin d) R} {Me : Edge5 → Matrix (Fin d) (Fin d) R}
    (h : IsDetector M0 Me) : (evalMat M0 Me k5Graph).det = 0 := by
  by_contra hne
  exact not_threeCol5_k5 ((h k5Graph).mp hne)

/-- Two-sided `GL_d(R)` invariance: multiplying on the left and right by matrices with unit
determinants preserves `IsDetector` over ANY `CommRing R` (including rings with zero divisors). -/
theorem detector_gl_equiv {R : Type*} [CommRing R] {d : ℕ}
    {M0 : Matrix (Fin d) (Fin d) R} {Me : Edge5 → Matrix (Fin d) (Fin d) R}
    (P Q : Matrix (Fin d) (Fin d) R) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : IsDetector M0 Me) :
    IsDetector (P * M0 * Q) (fun e => P * Me e * Q) := by
  intro x
  have hmat : evalMat (P * M0 * Q) (fun e => P * Me e * Q) x = P * evalMat M0 Me x * Q := by
    simp only [evalMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [hmat, Matrix.det_mul, Matrix.det_mul]
  have hunit : (P.det * (evalMat M0 Me x).det * Q.det ≠ 0) ↔ ((evalMat M0 Me x).det ≠ 0) := by
    constructor
    · intro hne hz; rw [hz, mul_zero, zero_mul] at hne; exact hne rfl
    · intro hne hz
      rcases hP with ⟨uP, huP⟩
      rcases hQ with ⟨uQ, huQ⟩
      have hz' : (uP : R) * (evalMat M0 Me x).det * (uQ : R) = 0 := by rwa [huP, huQ]
      have h1 : (evalMat M0 Me x).det = 0 := by
        calc (evalMat M0 Me x).det
            = (uP⁻¹ : Rˣ) * ((uP : R) * (evalMat M0 Me x).det * (uQ : R)) * (uQ⁻¹ : Rˣ) := by
              simp [mul_assoc]
          _ = (uP⁻¹ : Rˣ) * 0 * (uQ⁻¹ : Rˣ) := by rw [hz']
          _ = 0 := by simp
      exact hne h1
  exact hunit.trans (h x)

/-- Transpose invariance of `IsDetector` over any `CommRing R`. -/
theorem detector_transpose {R : Type*} [CommRing R] {d : ℕ}
    {M0 : Matrix (Fin d) (Fin d) R} {Me : Edge5 → Matrix (Fin d) (Fin d) R}
    (h : IsDetector M0 Me) :
    IsDetector M0ᵀ (fun e => (Me e)ᵀ) := by
  intro x
  have hmat : evalMat M0ᵀ (fun e => (Me e)ᵀ) x = (evalMat M0 Me x)ᵀ := by
    simp only [evalMat, Matrix.transpose_add, Matrix.transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [hmat, Matrix.det_transpose]
  exact h x

/-- Normalization to `M0 = 1` whenever `M0.det` is a unit in `R` (via the adjugate inverse). -/
theorem detector_normalize_one {R : Type*} [CommRing R] {d : ℕ}
    {M0 : Matrix (Fin d) (Fin d) R} {Me : Edge5 → Matrix (Fin d) (Fin d) R}
    (h : IsDetector M0 Me) (hunit : IsUnit M0.det) :
    ∃ Me' : Edge5 → Matrix (Fin d) (Fin d) R, IsDetector 1 Me' := by
  rcases hunit with ⟨u, hu⟩
  let P : Matrix (Fin d) (Fin d) R := ((u⁻¹ : Rˣ) : R) • M0.adjugate
  have hPM0 : P * M0 = 1 := by
    dsimp [P]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, ← hu, smul_smul, Units.inv_mul, one_smul]
  have hPdet : IsUnit P.det := by
    rw [isUnit_iff_exists_inv]
    refine ⟨M0.det, ?_⟩
    rw [← Matrix.det_mul, hPM0, Matrix.det_one]
  have h1 := detector_gl_equiv P 1 hPdet (by simp) h
  refine ⟨fun e => P * Me e * 1, ?_⟩
  simpa [hPM0] using h1

/-- Induced action of a vertex permutation `σ : Equiv.Perm (Fin 5)` on `Edge5`. -/
def permEdge (σ : Equiv.Perm (Fin 5)) (e : Edge5) : Edge5 :=
  if h : σ e.1.1 < σ e.1.2 then ⟨(σ e.1.1, σ e.1.2), h⟩
  else ⟨(σ e.1.2, σ e.1.1), lt_of_le_of_ne (not_lt.mp h) (fun heq => ne_of_lt e.2 (σ.injective heq.symm))⟩

theorem permEdge_inv_left (σ : Equiv.Perm (Fin 5)) (e : Edge5) :
    permEdge σ⁻¹ (permEdge σ e) = e := by
  dsimp [permEdge]
  split_ifs with h1 h2 h3
  · exact Subtype.ext (by simp)
  · exfalso; simp [e.2] at h2
  · exfalso; simp [lt_asymm e.2] at h3
  · exact Subtype.ext (by simp)

/-- Vertex-permutation invariance of `3COL_5`. -/
theorem threeCol5_perm (σ : Equiv.Perm (Fin 5)) (x : Edge5 → Bool) :
    ThreeCol5 (fun e => x (permEdge σ e)) ↔ ThreeCol5 x := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c (σ⁻¹ u), fun e hxe => ?_⟩
    have hpe : permEdge σ (permEdge σ⁻¹ e) = e := by
      simpa using permEdge_inv_left σ⁻¹ e
    have := hc (permEdge σ⁻¹ e) (by dsimp only; rwa [hpe])
    dsimp [permEdge] at this
    split_ifs at this with hlt
    · exact this
    · exact Ne.symm this
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c (σ u), fun e hxe => ?_⟩
    have := hc (permEdge σ e) hxe
    dsimp [permEdge] at this
    split_ifs at this with hlt
    · exact this
    · exact Ne.symm this

/-- Vertex-permutation invariance of `IsDetector` over any `CommRing R`. -/
theorem detector_perm_vertices {R : Type*} [CommRing R] {d : ℕ}
    {M0 : Matrix (Fin d) (Fin d) R} {Me : Edge5 → Matrix (Fin d) (Fin d) R}
    (σ : Equiv.Perm (Fin 5)) (h : IsDetector M0 Me) :
    IsDetector M0 (fun e => Me (permEdge σ e)) := by
  intro x
  let eEquiv : Edge5 ≃ Edge5 :=
    { toFun := permEdge σ
      invFun := permEdge σ⁻¹
      left_inv := permEdge_inv_left σ
      right_inv := fun e => by simpa using permEdge_inv_left σ⁻¹ e }
  have hmat : evalMat M0 (fun e => Me (permEdge σ e)) x =
      evalMat M0 Me (fun e => x (permEdge σ⁻¹ e)) := by
    simp only [evalMat]
    congr 1
    refine Fintype.sum_equiv eEquiv _ _ (fun e => ?_)
    have : permEdge σ⁻¹ (permEdge σ e) = e := permEdge_inv_left σ e
    simp [eEquiv, this]
  rw [hmat, h (fun e => x (permEdge σ⁻¹ e)), threeCol5_perm σ⁻¹ x]

/-! ### Section 3: `ZMod 4`-specific descent, integer lift, and break tests -/

/-- Ring homomorphism `ZMod 4 →+* ZMod 2`. -/
def mod2Hom : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- If the `ZMod 2` reduction of a `ZMod 4` matrix has nonzero determinant, then the
`ZMod 4` determinant is a unit (and in particular nonzero). -/
theorem isUnit_det_of_mod2_det_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 4))
    (h2 : (mod2Hom.mapMatrix M).det ≠ 0) : IsUnit M.det := by
  have hne : mod2Hom M.det ≠ 0 := by rwa [← RingHom.map_det mod2Hom M] at h2
  have hz : M.det = 1 ∨ M.det = 3 := by
    revert hne
    generalize M.det = a
    intro hne
    fin_cases a
    · exfalso; exact hne (by decide)
    · left; rfl
    · exfalso; exact hne (by decide)
    · right; rfl
  rcases hz with h1 | h3
  · rw [h1]; exact isUnit_one
  · rw [h3]; exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩

/-- `K_4`-vanishing of a `ZMod 4` detector descends to `ZMod 2`. -/
theorem zmod4_detector_mod2_k4_zero {d : ℕ}
    {M0 : Matrix (Fin d) (Fin d) (ZMod 4)} {Me : Edge5 → Matrix (Fin d) (Fin d) (ZMod 4)}
    (h : IsDetector M0 Me) (v : Fin 5) :
    (mod2Hom.mapMatrix (evalMat M0 Me (k4Graph v))).det = 0 := by
  rw [← RingHom.map_det mod2Hom, detector_k4_det_eq_zero h v, map_zero]

/-- Integer-lift sufficient condition for `cb3ee2822fa5`: an integer 4×4 affine family whose
determinant is nonzero mod 4 iff `x` is 3-colourable directly witnesses `Hub_cb3ee2822fa5`. -/
theorem hub_cb3ee2822fa5_of_int_lift
    (M0 : Matrix (Fin 4) (Fin 4) ℤ) (Me : Edge5 → Matrix (Fin 4) (Fin 4) ℤ)
    (h : ∀ x : Edge5 → Bool, ((evalMat M0 Me x).det : ZMod 4) ≠ 0 ↔ ThreeCol5 x) :
    Hub_cb3ee2822fa5 := by
  let f : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  refine ⟨f.mapMatrix M0, fun e => f.mapMatrix (Me e), ?_⟩
  intro x
  have hmat :
      f.mapMatrix M0 + (∑ e : Edge5, if x e = true then f.mapMatrix (Me e) else 0) =
      f.mapMatrix (evalMat M0 Me x) := by
    simp only [evalMat, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [hmat, ← RingHom.map_det f]
  exact h x

/-- **BREAK 1 (`ZMod 4` non-unit nonzero determinant):**
An explicit 4×4 matrix over `ZMod 4` with `det = 2 ≠ 0`, yet `¬ IsUnit det` and
`det (mod2Hom.mapMatrix breakMat4) = 0`. Shows why `detector_normalize_one` genuinely requires
`IsUnit M0.det` over `ZMod 4` (unlike over fields `ℚ`, `𝔽_5`, `𝔽_7`, `𝔽_11`). -/
def breakMat4 : Matrix (Fin 4) (Fin 4) (ZMod 4) :=
  Matrix.diagonal ![2, 1, 1, 1]

theorem break_zmod4_nonunit_det :
    breakMat4.det ≠ 0 ∧ ¬ IsUnit breakMat4.det ∧ (mod2Hom.mapMatrix breakMat4).det = 0 := by
  have hdet : breakMat4.det = 2 := by
    simp [breakMat4, Matrix.det_diagonal, Fin.prod_univ_four]
  refine ⟨by rw [hdet]; decide, ?_, ?_⟩
  · rw [hdet]
    rintro ⟨u, hu⟩
    have hmul : (2 : ZMod 4) * (u⁻¹ : (ZMod 4)ˣ) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    revert hmul
    generalize (u⁻¹ : (ZMod 4)ˣ).val = b
    fin_cases b <;> decide
  · rw [← RingHom.map_det mod2Hom, hdet]; decide

/-- **BREAK 2 (Non-unit scaling fails over `ZMod 4`):**
Multiplying `1 : Matrix (Fin 4) (Fin 4) (ZMod 4)` by the nonzero scalar `2 : ZMod 4`
gives determinant `0`, showing `IsUnit P.det` in `detector_gl_equiv` cannot be weakened
to `P ≠ 0`. -/
theorem break_zmod4_nonunit_scaling :
    ((2 : ZMod 4) • (1 : Matrix (Fin 4) (Fin 4) (ZMod 4))).det = 0 := by
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
  decide

end KBL.DetectorZMod4Obs

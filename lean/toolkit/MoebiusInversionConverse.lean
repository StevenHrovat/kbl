import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# KBL Toolkit Brick 2mb: Converse Möbius Inversion for `lim d G`

Closes the converse inversion open step named in brick 2lu (`MoebiusLimit.lean`,
`hunt/2026-12-21-0152`) for the hub `pnp` subset-table family (`6bf6621de2cb`,
`e287166fbe8a`, `c9bc1bc82f68`):

  `lim d G ↔ ∃! c, (∀ u, d < u.card → c u = 0) ∧ ∀ t, G t = ∑ u ∈ t.powerset, c u`

together with both finite-Boolean-lattice Möbius inversion identities (`zeta_moebius`,
`moebius_zeta`), uniqueness (`zetaSum_injective`), and a tight break test on `Fin 2`.

Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.MoebiusInversionConverse

open Finset

section General

variable {α : Type*} [DecidableEq α]

/-- Exact `lim d G` predicate from hub rows `6bf6621de2cb` / `e287166fbe8a` and brick 2lu. -/
def lim (d : ℕ) (G : Finset α → ℤ) : Prop :=
  ∀ s : Finset α, d < s.card → (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * G t) = 0

/-- Signed Möbius coefficient of `G` at `u`. -/
def moebiusCoeff (G : Finset α → ℤ) (u : Finset α) : ℤ :=
  ∑ v ∈ u.powerset, (-1 : ℤ) ^ (u.card - v.card) * G v

/-- Zeta transform (subset sum) of `c` at `t`. -/
def zetaSum (c : Finset α → ℤ) (t : Finset α) : ℤ :=
  ∑ u ∈ t.powerset, c u

/-- Parity sign identity on `ℤ`: for `a ≤ b`, `(-1)^(b - a) = (-1)^b * (-1)^a`. -/
theorem neg_one_pow_sub_eq_mul {a b : ℕ} (h : a ≤ b) :
    (-1 : ℤ) ^ (b - a) = (-1 : ℤ) ^ b * (-1 : ℤ) ^ a := by
  have hb : b = (b - a) + a := (Nat.sub_add_cancel h).symm
  conv_rhs => rw [hb, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Alternating sum over a proper Boolean interval `[u, s]` vanishes. -/
theorem sum_between (u s : Finset α) (hu : u ⊆ s) (hne : u ≠ s) :
    (∑ t ∈ s.powerset.filter (fun t => u ⊆ t), (-1 : ℤ) ^ t.card) = 0 := by
  have himg : s.powerset.filter (fun t => u ⊆ t) = (s \ u).powerset.image (fun w => u ∪ w) := by
    ext t
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hts, hut⟩
      refine ⟨t \ u, sdiff_subset_sdiff hts Subset.rfl, union_sdiff_of_subset hut⟩
    · rintro ⟨w, hwu, rfl⟩
      exact ⟨union_subset hu (hwu.trans sdiff_subset), subset_union_left⟩
  have hinj : Set.InjOn (fun w => u ∪ w) ((s \ u).powerset : Set (Finset α)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have d₁ : Disjoint u w₁ := disjoint_of_subset_right (mem_powerset.mp hw₁) disjoint_sdiff
    have d₂ : Disjoint u w₂ := disjoint_of_subset_right (mem_powerset.mp hw₂) disjoint_sdiff
    have := congrArg (fun x => x \ u) heq
    simpa [union_sdiff_left, sdiff_eq_self_of_disjoint d₁.symm,
      sdiff_eq_self_of_disjoint d₂.symm] using this
  rw [himg, sum_image hinj]
  have hcard : ∀ w ∈ (s \ u).powerset, (-1 : ℤ) ^ (u ∪ w).card = (-1) ^ u.card * (-1) ^ w.card := by
    intro w hw
    have dj : Disjoint u w := disjoint_of_subset_right (mem_powerset.mp hw) disjoint_sdiff
    rw [card_union_of_disjoint dj, pow_add]
  rw [sum_congr rfl hcard, ← mul_sum, sum_powerset_neg_one_pow_card]
  have hne' : s \ u ≠ ∅ := by
    intro h
    exact hne (le_antisymm hu (sdiff_eq_empty_iff_subset.mp h))
  simp [hne']

/-- Möbius inversion (zeta after Möbius): `zetaSum (moebiusCoeff G) t = G t`. -/
theorem zeta_moebius (G : Finset α → ℤ) (t : Finset α) :
    zetaSum (moebiusCoeff G) t = G t := by
  unfold zetaSum moebiusCoeff
  have hrew : ∀ u ∈ t.powerset,
      (∑ v ∈ u.powerset, (-1 : ℤ) ^ (u.card - v.card) * G v) =
      ∑ v ∈ u.powerset, ((-1 : ℤ) ^ u.card * ((-1 : ℤ) ^ v.card * G v)) := by
    intro u _
    refine sum_congr rfl fun v hv => ?_
    rw [neg_one_pow_sub_eq_mul (card_le_card (mem_powerset.mp hv)), mul_assoc]
  rw [sum_congr rfl hrew]
  rw [sum_comm' (t' := t.powerset) (s' := fun v => t.powerset.filter (fun u => v ⊆ u))]
  · have hpull : ∀ v ∈ t.powerset,
        (∑ u ∈ t.powerset.filter (fun u => v ⊆ u),
          (-1 : ℤ) ^ u.card * ((-1 : ℤ) ^ v.card * G v)) =
        (∑ u ∈ t.powerset.filter (fun u => v ⊆ u), (-1 : ℤ) ^ u.card) *
          ((-1 : ℤ) ^ v.card * G v) := fun v _ => (sum_mul ..).symm
    rw [sum_congr rfl hpull, sum_eq_single t]
    · have hflt : t.powerset.filter (fun u => t ⊆ u) = {t} := by
        ext u
        simp only [mem_filter, mem_powerset, mem_singleton]
        exact ⟨fun ⟨h₁, h₂⟩ => Subset.antisymm h₁ h₂, fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
      rw [hflt, sum_singleton, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro v hv hne
      rw [sum_between v t (mem_powerset.mp hv) hne, zero_mul]
    · intro hnt
      exact absurd (mem_powerset.mpr Subset.rfl) hnt
  · intro u v
    simp only [mem_powerset, mem_filter]
    exact ⟨fun ⟨hut, hvu⟩ => ⟨⟨hut, hvu⟩, hvu.trans hut⟩, fun ⟨⟨hut, hvu⟩, _⟩ => ⟨hut, hvu⟩⟩

/-- Möbius inversion (Möbius after zeta): `moebiusCoeff (zetaSum c) u = c u`. -/
theorem moebius_zeta (c : Finset α → ℤ) (u : Finset α) :
    moebiusCoeff (zetaSum c) u = c u := by
  unfold moebiusCoeff zetaSum
  have hrew : ∀ v ∈ u.powerset,
      (-1 : ℤ) ^ (u.card - v.card) * (∑ w ∈ v.powerset, c w) =
      ∑ w ∈ v.powerset, ((-1 : ℤ) ^ u.card * ((-1 : ℤ) ^ v.card * c w)) := by
    intro v hv
    rw [neg_one_pow_sub_eq_mul (card_le_card (mem_powerset.mp hv)), mul_sum]
    refine sum_congr rfl fun w _ => by ring
  rw [sum_congr rfl hrew]
  rw [sum_comm' (t' := u.powerset) (s' := fun w => u.powerset.filter (fun v => w ⊆ v))]
  · have hpull : ∀ w ∈ u.powerset,
        (∑ v ∈ u.powerset.filter (fun v => w ⊆ v),
          (-1 : ℤ) ^ u.card * ((-1 : ℤ) ^ v.card * c w)) =
        (-1 : ℤ) ^ u.card * c w *
          (∑ v ∈ u.powerset.filter (fun v => w ⊆ v), (-1 : ℤ) ^ v.card) := by
      intro w _
      rw [mul_sum]
      refine sum_congr rfl fun v _ => by ring
    rw [sum_congr rfl hpull, sum_eq_single u]
    · have hflt : u.powerset.filter (fun v => u ⊆ v) = {u} := by
        ext v
        simp only [mem_filter, mem_powerset, mem_singleton]
        exact ⟨fun ⟨h₁, h₂⟩ => Subset.antisymm h₁ h₂, fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
      rw [hflt, sum_singleton]
      have hsq : (-1 : ℤ) ^ u.card * (-1 : ℤ) ^ u.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℤ) ^ u.card * c u * (-1 : ℤ) ^ u.card
          = ((-1 : ℤ) ^ u.card * (-1 : ℤ) ^ u.card) * c u := by ring
        _ = 1 * c u := by rw [hsq]
        _ = c u := one_mul _
    · intro w hw hne
      rw [sum_between w u (mem_powerset.mp hw) hne, mul_zero]
    · intro hnu
      exact absurd (mem_powerset.mpr Subset.rfl) hnu
  · intro v w
    simp only [mem_powerset, mem_filter]
    exact ⟨fun ⟨hvu, hwv⟩ => ⟨⟨hvu, hwv⟩, hwv.trans hvu⟩, fun ⟨⟨hvu, hwv⟩, _⟩ => ⟨hvu, hwv⟩⟩

/-- Uniqueness of zeta representation. -/
theorem zetaSum_injective {c₁ c₂ : Finset α → ℤ} (h : ∀ t, zetaSum c₁ t = zetaSum c₂ t) :
    c₁ = c₂ := by
  funext u
  have hfun : zetaSum c₁ = zetaSum c₂ := funext h
  rw [← moebius_zeta c₁ u, ← moebius_zeta c₂ u, hfun]

omit [DecidableEq α] in
/-- Direct link: `moebiusCoeff G u = (-1)^|u| * ∑_{v ⊆ u} (-1)^|v| * G v`. -/
theorem moebiusCoeff_eq_sign_mul_altSum (G : Finset α → ℤ) (u : Finset α) :
    moebiusCoeff G u = (-1 : ℤ) ^ u.card * ∑ v ∈ u.powerset, (-1 : ℤ) ^ v.card * G v := by
  unfold moebiusCoeff
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [neg_one_pow_sub_eq_mul (card_le_card (mem_powerset.mp hv)), mul_assoc]

omit [DecidableEq α] in
/-- Forward direction from `lim d G`: Möbius coefficients vanish above degree `d`. -/
theorem moebiusCoeff_eq_zero_of_lim {d : ℕ} {G : Finset α → ℤ} (hG : lim d G) :
    ∀ u : Finset α, d < u.card → moebiusCoeff G u = 0 := by
  intro u hu
  rw [moebiusCoeff_eq_sign_mul_altSum, hG u hu, mul_zero]

/-- Reverse direction: a zeta sum of coefficients vanishing above `d` satisfies `lim d`. -/
theorem lim_of_zetaSum {d : ℕ} (c : Finset α → ℤ) (hc : ∀ u : Finset α, d < u.card → c u = 0) :
    lim d (zetaSum c) := by
  intro s hs
  have hzero : moebiusCoeff (zetaSum c) s = 0 := by
    rw [moebius_zeta]; exact hc s hs
  rw [moebiusCoeff_eq_sign_mul_altSum] at hzero
  have hsign : (-1 : ℤ) ^ s.card ≠ 0 := pow_ne_zero _ (by decide)
  exact (mul_eq_zero.mp hzero).resolve_left hsign

/-- Full converse equivalence: `lim d G` iff `G` is a zeta sum of degree `≤ d`. -/
theorem lim_iff_exists_zetaSum (d : ℕ) (G : Finset α → ℤ) :
    lim d G ↔ ∃ c : Finset α → ℤ, (∀ u, d < u.card → c u = 0) ∧ ∀ t, G t = zetaSum c t := by
  constructor
  · intro hG
    exact ⟨moebiusCoeff G, moebiusCoeff_eq_zero_of_lim hG, fun t => (zeta_moebius G t).symm⟩
  · rintro ⟨c, hc, hG⟩
    have hfun : G = zetaSum c := funext hG
    rw [hfun]
    exact lim_of_zetaSum c hc

/-- Unique-representation strengthening of `lim_iff_exists_zetaSum`. -/
theorem lim_iff_unique_zetaSum (d : ℕ) (G : Finset α → ℤ) :
    lim d G ↔ ∃! c : Finset α → ℤ, (∀ u, d < u.card → c u = 0) ∧ ∀ t, G t = zetaSum c t := by
  constructor
  · intro hG
    refine ⟨moebiusCoeff G, ⟨moebiusCoeff_eq_zero_of_lim hG, fun t => (zeta_moebius G t).symm⟩, ?_⟩
    rintro c ⟨_, hcG⟩
    exact zetaSum_injective fun t => (hcG t).symm.trans (zeta_moebius G t).symm
  · rintro ⟨c, hc, _⟩
    exact (lim_iff_exists_zetaSum d G).mpr ⟨c, hc⟩

end General

/-- Tightness break test on `Fin 2`: the top indicator `[t = univ]` fails `lim 1`. -/
theorem break_top_indicator_not_lim_one :
    ¬ lim 1 (fun t : Finset (Fin 2) => if t = Finset.univ then (1 : ℤ) else 0) := by
  intro h
  have h2 : (1 : ℕ) < (Finset.univ : Finset (Fin 2)).card := by decide
  have hz := h Finset.univ h2
  have hne : (∑ t ∈ (Finset.univ : Finset (Fin 2)).powerset,
      (-1 : ℤ) ^ t.card * (if t = Finset.univ then (1 : ℤ) else 0)) = 1 := by decide
  rw [hne] at hz
  norm_num at hz

#print axioms lim_iff_exists_zetaSum
#print axioms lim_iff_unique_zetaSum
#print axioms zeta_moebius
#print axioms moebius_zeta
#print axioms break_top_indicator_not_lim_one

end KBL.MoebiusInversionConverse

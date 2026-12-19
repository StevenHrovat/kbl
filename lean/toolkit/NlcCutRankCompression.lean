import Mathlib
/-!
# Direct NLC-Width k-Expression Factor-Graph TN Cut-Rank Compression (Wanke 1994)

Proves the exact statement of OpenGoat pnp tier-2 row 2621581503d1 (feeds og-15605bcb2eb4):
over any CommRing F, a direct NLC k-expression (join-union and relabeling) spin
factor-graph tensor network across any subtree cut c_cut has bivariate rank at most
M_ord ^ (k * D) for M_ord-th root-of-unity symmetric edge weights, and at most
(n + 1) ^ (k * D) for arbitrary symmetric edge weights.

## DMP / PDL IM frame
- COUNT: n vertices, mT tree nodes (0 < mT), k NLC labels, D spin states (1 <= D),
  order M_ord (1 <= M_ord), cut node c_cut : Fin mT, subtree vertex set U subseteq Fin n.
- WHY-LINKS:
  1. parent strictly decreases .val on nonzero nodes and fixes 0, so Anc a b
     (exists d : Fin (mT + 1), parent^[d.val] a = b) is transitive and forms a chain on ancestors.
  2. For any cross-edge between v in U and w not in U, the join child c1 above xbag v
     must satisfy Anc c_cut c1 (otherwise u = parent c1 satisfies Anc u c_cut, forcing w in U).
  3. Along the path from c_cut to c1 (with c1.val != 0), lab c1 v is a pure function
     relabelIter d c_cut (lab c_cut v) of lab c_cut v alone; hence nlcAdj v w depends
     on v in U only through lab c_cut v : Fin k.
  4. Partitioning edges into E_L union E_R union E_X and grouping cross-edges by (lab c_cut v, sigma v)
     makes the cross factor depend on sigma|_U only through the k * D count vector in
     Fin (n + 1) (or mod M_ord in Fin M_ord when (psi a b) ^ M_ord = 1).
- TICKS: single fiberwise sum-factorization over (Fin k x Fin D -> Fin B) equiv Fin (B ^ (k * D)).
- BREAK: handles k = 0, n = 0, D = 1, M_ord = 1 uniformly via Fintype.equivFinOfCardEq;
  relies on c1.val != 0 in hnlcAdj so every step from c_cut to c1 is at a nonzero node.

Created with AI assistance.
-/

open scoped BigOperators

namespace NlcCutRankCompression

section TreeHelpers

variable {mT : ℕ} (hmT : 0 < mT) (parent : Fin mT → Fin mT)

private lemma iter_zero
    (h0 : parent ⟨0, hmT⟩ = ⟨0, hmT⟩) :
    ∀ d : ℕ, Nat.iterate parent d ⟨0, hmT⟩ = ⟨0, hmT⟩
  | 0 => rfl
  | d + 1 => by
      rw [Function.iterate_succ_apply, h0]
      exact iter_zero h0 d

private lemma iter_val_le_sub
    (h0 : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val) :
    ∀ (d : ℕ) (u : Fin mT), (Nat.iterate parent d u).val ≤ u.val - d
  | 0, u => by simp
  | d + 1, u => by
      rw [Function.iterate_succ_apply']
      set w := Nat.iterate parent d u
      have hw : w.val ≤ u.val - d := iter_val_le_sub h0 hdec d u
      by_cases hzw : w.val = 0
      · have hweq : w = ⟨0, hmT⟩ := Fin.ext hzw
        rw [hweq, h0]
        simp
      · have hstep := hdec w hzw
        omega

private lemma iter_ge_mT_eq_zero
    (h0 : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    {d : ℕ} (hd : mT ≤ d) (u : Fin mT) :
    Nat.iterate parent d u = ⟨0, hmT⟩ := by
  have hle := iter_val_le_sub hmT parent h0 hdec d u
  have hu : u.val < mT := u.isLt
  have hz : (Nat.iterate parent d u).val = 0 := by omega
  exact Fin.ext hz

private lemma exists_fin_iter_of_nat
    (h0 : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    {a b : Fin mT} {d : ℕ} (h : Nat.iterate parent d a = b) :
    ∃ d' : Fin (mT + 1), Nat.iterate parent d'.val a = b := by
  by_cases hlt : d < mT + 1
  · exact ⟨⟨d, hlt⟩, h⟩
  · have hge : mT ≤ d := by omega
    have hb : b = ⟨0, hmT⟩ := by
      rw [← h]
      exact iter_ge_mT_eq_zero hmT parent h0 hdec hge a
    refine ⟨⟨mT, Nat.lt_succ_self mT⟩, ?_⟩
    rw [hb]
    exact iter_ge_mT_eq_zero hmT parent h0 hdec (le_refl mT) a

private lemma anc_trans
    (h0 : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    {a b c : Fin mT}
    (h1 : ∃ d : Fin (mT + 1), Nat.iterate parent d.val a = b)
    (h2 : ∃ d : Fin (mT + 1), Nat.iterate parent d.val b = c) :
    ∃ d : Fin (mT + 1), Nat.iterate parent d.val a = c := by
  rcases h1 with ⟨d1, hd1⟩
  rcases h2 with ⟨d2, hd2⟩
  apply exists_fin_iter_of_nat hmT parent h0 hdec (d := d2.val + d1.val)
  rw [Function.iterate_add_apply, hd1, hd2]

private lemma anc_chain
    (h0 : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    {a b c : Fin mT}
    (h1 : ∃ d : Fin (mT + 1), Nat.iterate parent d.val a = b)
    (h2 : ∃ d : Fin (mT + 1), Nat.iterate parent d.val a = c) :
    (∃ d : Fin (mT + 1), Nat.iterate parent d.val b = c) ∨
    (∃ d : Fin (mT + 1), Nat.iterate parent d.val c = b) := by
  rcases h1 with ⟨d1, hd1⟩
  rcases h2 with ⟨d2, hd2⟩
  by_cases hle : d1.val ≤ d2.val
  · left
    apply exists_fin_iter_of_nat hmT parent h0 hdec (d := d2.val - d1.val)
    rw [← hd1, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hd2]
  · right
    have hle' : d2.val ≤ d1.val := by omega
    apply exists_fin_iter_of_nat hmT parent h0 hdec (d := d1.val - d2.val)
    rw [← hd2, ← Function.iterate_add_apply, Nat.sub_add_cancel hle', hd1]

private lemma anc_parent_of_ne
    (h0 : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    {a b : Fin mT}
    (h : ∃ d : Fin (mT + 1), Nat.iterate parent d.val a = b)
    (hne : a ≠ b) :
    ∃ d : Fin (mT + 1), Nat.iterate parent d.val (parent a) = b := by
  rcases h with ⟨d, hd⟩
  cases hdval : d.val with
  | zero =>
      rw [hdval] at hd
      simp at hd
      exact False.elim (hne hd)
  | succ k =>
      rw [hdval, Function.iterate_succ_apply] at hd
      exact exists_fin_iter_of_nat hmT parent h0 hdec hd

private def relabelIter {k : ℕ}
    (op : Fin mT → Fin 3) (relMap : Fin mT → Fin k → Fin k) :
    ℕ → Fin mT → Fin k → Fin k
  | 0, _, a => a
  | d + 1, u, a =>
      relabelIter op relMap d (parent u)
        (if op (parent u) = 1 then relMap (parent u) a else a)

private lemma lab_iter_eq {n k : ℕ}
    (h0 : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    (xbag : Fin n → Fin mT) (op : Fin mT → Fin 3)
    (relMap : Fin mT → Fin k → Fin k) (lab : Fin mT → Fin n → Fin k)
    (hlab_step : ∀ (u : Fin mT) (v : Fin n),
      u.val ≠ 0 →
      (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = u) →
      lab (parent u) v = if op (parent u) = 1 then relMap (parent u) (lab u v) else lab u v) :
    ∀ (d : ℕ) (u : Fin mT) (v : Fin n),
      (∃ d0 : Fin (mT + 1), Nat.iterate parent d0.val (xbag v) = u) →
      (Nat.iterate parent d u).val ≠ 0 →
      lab (Nat.iterate parent d u) v = relabelIter parent op relMap d u (lab u v)
  | 0, u, v, _, _ => rfl
  | d + 1, u, v, hanc, hnz => by
      have hunz : u.val ≠ 0 := by
        intro huz
        have hu0 : u = ⟨0, hmT⟩ := Fin.ext huz
        rw [hu0, iter_zero hmT parent h0] at hnz
        exact hnz rfl
      have hanc_p : ∃ d0 : Fin (mT + 1), Nat.iterate parent d0.val (xbag v) = parent u :=
        anc_trans hmT parent h0 hdec hanc
          (exists_fin_iter_of_nat hmT parent h0 hdec (d := 1) rfl)
      have hnz' : (Nat.iterate parent d (parent u)).val ≠ 0 := by
        simpa [Function.iterate_succ_apply] using hnz
      rw [Function.iterate_succ_apply, relabelIter]
      rw [lab_iter_eq h0 hdec xbag op relMap lab hlab_step d (parent u) v hanc_p hnz']
      rw [hlab_step u v hunz hanc]

end TreeHelpers

section PowMod

private lemma pow_mod_of_pow_eq_one {F : Type} [CommRing F]
    {x : F} {M : ℕ} (hx : x ^ M = 1) (m : ℕ) :
    x ^ m = x ^ (m % M) := by
  have hdiv : m = M * (m / M) + m % M := (Nat.div_add_mod m M).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

private lemma prod_pow_eq_one {α F : Type} [CommRing F]
    (s : Finset α) (f : α → F) (M : ℕ) (h : ∀ i ∈ s, (f i) ^ M = 1) :
    (∏ i ∈ s, f i) ^ M = 1 := by
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one h

end PowMod

section MainCompression

private lemma nlc_compress_general
    (F : Type) [CommRing F]
    (n mT k D B : ℕ) (hmT : 0 < mT) (_hB : 0 < B)
    (parent : Fin mT → Fin mT)
    (h0 : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    (xbag : Fin n → Fin mT) (op : Fin mT → Fin 3)
    (relMap : Fin mT → Fin k → Fin k) (joinRel : Fin mT → Fin k → Fin k → Bool)
    (lab : Fin mT → Fin n → Fin k) (nlcAdj : Fin n → Fin n → Bool)
    (hjoin_sym : ∀ u a b, joinRel u a b = joinRel u b a)
    (hlab_step : ∀ (u : Fin mT) (v : Fin n),
      u.val ≠ 0 →
      (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = u) →
      lab (parent u) v = if op (parent u) = 1 then relMap (parent u) (lab u v) else lab u v)
    (hnlcAdj : ∀ v w : Fin n,
      nlcAdj v w = true ↔
        v ≠ w ∧
        ∃ u c₁ c₂ : Fin mT,
          op u = 2 ∧ c₁ ≠ c₂ ∧ c₁.val ≠ 0 ∧ c₂.val ≠ 0 ∧
          parent c₁ = u ∧ parent c₂ = u ∧
          (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c₁) ∧
          (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag w) = c₂) ∧
          joinRel u (lab c₁ v) (lab c₂ w) = true)
    (c_cut : Fin mT)
    (φ : Fin n → Bool → Fin D → F) (ψ : Fin D → Fin D → F)
    (hψ_sym : ∀ a b, ψ a b = ψ b a)
    (compress : ({v : Fin n // v ∈ Finset.univ.filter (fun v : Fin n ↦ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut)} → Fin D) → Fin k × Fin D → Fin B)
    (hcompress : ∀ (σL : {v : Fin n // v ∈ Finset.univ.filter (fun v : Fin n ↦ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut)} → Fin D)
      (σR : {v : Fin n // v ∉ Finset.univ.filter (fun v : Fin n ↦ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut)} → Fin D)
      (p : Fin k × Fin D) (base : F),
      (∃ s : Finset {v : Fin n // v ∉ Finset.univ.filter (fun v : Fin n ↦ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut)},
        base = ∏ w ∈ s, ψ p.2 (σR w)) →
      base ^ (Finset.univ.filter (fun v : {v : Fin n // v ∈ Finset.univ.filter (fun v : Fin n ↦ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut)} ↦
        lab c_cut v.1 = p.1 ∧ σL v = p.2)).card =
      base ^ (compress σL p).val) :
    let U : Finset (Fin n) :=
      Finset.univ.filter (fun v : Fin n ↦ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut)
    ∃ (gL gR : Fin (B ^ (k * D)) → (Fin n → Bool) → F),
      (∀ t x₁ x₂, (∀ v ∈ U, x₁ v = x₂ v) → gL t x₁ = gL t x₂) ∧
      (∀ t x₁ x₂, (∀ v ∉ U, x₁ v = x₂ v) → gR t x₁ = gR t x₂) ∧
      (∀ x : Fin n → Bool,
        (∑ σ : Fin n → Fin D,
          (∏ v : Fin n, φ v (x v) (σ v)) *
          (∏ e ∈ Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1.val + 1 ≤ e.2.val ∧ nlcAdj e.1 e.2 = true),
            ψ (σ e.1) (σ e.2))) =
        ∑ t : Fin (B ^ (k * D)), gL t x * gR t x) := by
  classical
  intro U
  have hU_mem : ∀ v : Fin n, v ∈ U ↔ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut := by
    intro v; simp [U]
  have hnlc_sym : ∀ v w : Fin n, nlcAdj v w = true ↔ nlcAdj w v = true := by
    intro v w
    rw [hnlcAdj v w, hnlcAdj w v]
    constructor
    · rintro ⟨hne, u, c1, c2, hop, hcne, hc1nz, hc2nz, hp1, hp2, ha1, ha2, hjoin⟩
      exact ⟨hne.symm, u, c2, c1, hop, hcne.symm, hc2nz, hc1nz, hp2, hp1, ha2, ha1, by rw [hjoin_sym]; exact hjoin⟩
    · rintro ⟨hne, u, c1, c2, hop, hcne, hc1nz, hc2nz, hp1, hp2, ha1, ha2, hjoin⟩
      exact ⟨hne.symm, u, c2, c1, hop, hcne.symm, hc2nz, hc1nz, hp2, hp1, ha2, ha1, by rw [hjoin_sym]; exact hjoin⟩
  let crossAdj : Fin k → Fin n → Prop := fun a w ↦
    ∃ (d : Fin (mT + 1)) (u c1 c2 : Fin mT),
      op u = 2 ∧ c1 ≠ c2 ∧ c1.val ≠ 0 ∧ c2.val ≠ 0 ∧
      parent c1 = u ∧ parent c2 = u ∧
      Nat.iterate parent d.val c_cut = c1 ∧
      (∃ d2 : Fin (mT + 1), Nat.iterate parent d2.val (xbag w) = c2) ∧
      joinRel u (relabelIter parent op relMap d.val c_cut a) (lab c2 w) = true
  have hcross_iff : ∀ v w : Fin n, v ∈ U → w ∉ U → (nlcAdj v w = true ↔ crossAdj (lab c_cut v) w) := by
    intro v w hv hw
    rw [hU_mem] at hv hw
    rw [hnlcAdj]
    constructor
    · rintro ⟨_, u, c1, c2, hop, hcne, hc1nz, hc2nz, hp1, hp2, ha1, ha2, hjoin⟩
      have hcut_c1 : ∃ d : Fin (mT + 1), Nat.iterate parent d.val c_cut = c1 := by
        rcases anc_chain hmT parent h0 hdec hv ha1 with h | h
        · exact h
        · by_cases heq : c1 = c_cut
          · exact ⟨⟨0, Nat.zero_lt_succ mT⟩, heq.symm⟩
          · have hpu : ∃ d : Fin (mT + 1), Nat.iterate parent d.val u = c_cut := by
              rw [← hp1]
              exact anc_parent_of_ne hmT parent h0 hdec h heq
            have hwc2u : ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag w) = u :=
              anc_trans hmT parent h0 hdec ha2
                (exists_fin_iter_of_nat hmT parent h0 hdec (d := 1) hp2)
            exact False.elim (hw (anc_trans hmT parent h0 hdec hwc2u hpu))
      rcases hcut_c1 with ⟨d, hd⟩
      have hlab_eq : lab c1 v = relabelIter parent op relMap d.val c_cut (lab c_cut v) := by
        have hnz : (Nat.iterate parent d.val c_cut).val ≠ 0 := by rw [hd]; exact hc1nz
        have := lab_iter_eq hmT parent h0 hdec xbag op relMap lab hlab_step d.val c_cut v hv hnz
        rwa [hd] at this
      rw [hlab_eq] at hjoin
      exact ⟨d, u, c1, c2, hop, hcne, hc1nz, hc2nz, hp1, hp2, hd, ha2, hjoin⟩
    · rintro ⟨d, u, c1, c2, hop, hcne, hc1nz, hc2nz, hp1, hp2, hd, ha2, hjoin⟩
      have hne : v ≠ w := by
        intro hvw; subst hvw; exact hw hv
      have ha1 : ∃ d1 : Fin (mT + 1), Nat.iterate parent d1.val (xbag v) = c1 :=
        anc_trans hmT parent h0 hdec hv ⟨d, hd⟩
      have hlab_eq : lab c1 v = relabelIter parent op relMap d.val c_cut (lab c_cut v) := by
        have hnz : (Nat.iterate parent d.val c_cut).val ≠ 0 := by rw [hd]; exact hc1nz
        have := lab_iter_eq hmT parent h0 hdec xbag op relMap lab hlab_step d.val c_cut v hv hnz
        rwa [hd] at this
      rw [← hlab_eq] at hjoin
      exact ⟨hne, u, c1, c2, hop, hcne, hc1nz, hc2nz, hp1, hp2, ha1, ha2, hjoin⟩
  let σEquiv : ({v : Fin n // v ∈ U} → Fin D) × ({v : Fin n // v ∉ U} → Fin D) ≃ (Fin n → Fin D) :=
    { toFun := fun p v ↦ if h : v ∈ U then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
      invFun := fun σ ↦ (fun v ↦ σ v.1, fun v ↦ σ v.1)
      left_inv := by
        rintro ⟨σL, σR⟩
        ext ⟨v, hv⟩ <;> simp [hv]
      right_inv := by
        intro σ
        ext v
        by_cases hv : v ∈ U <;> simp [hv] }
  have hcard_idx : Fintype.card (Fin k × Fin D → Fin B) = B ^ (k * D) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  let idxEquiv : (Fin k × Fin D → Fin B) ≃ Fin (B ^ (k * D)) :=
    Fintype.equivFinOfCardEq hcard_idx
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1.val + 1 ≤ e.2.val ∧ nlcAdj e.1 e.2 = true)
  let E_L : Finset (Fin n × Fin n) := E.filter (fun e ↦ e.1 ∈ U ∧ e.2 ∈ U)
  let E_R : Finset (Fin n × Fin n) := E.filter (fun e ↦ e.1 ∉ U ∧ e.2 ∉ U)
  let E_X : Finset (Fin n × Fin n) := E.filter (fun e ↦ (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.1 ∉ U ∧ e.2 ∈ U))
  let WL : (Fin n → Bool) → ({v : Fin n // v ∈ U} → Fin D) → F := fun x σL ↦
    (∏ v : {v : Fin n // v ∈ U}, φ v.1 (x v.1) (σL v)) *
    (∏ e ∈ E_L,
      if h1 : e.1 ∈ U then (if h2 : e.2 ∈ U then ψ (σL ⟨e.1, h1⟩) (σL ⟨e.2, h2⟩) else 1) else 1)
  let WR : (Fin n → Bool) → ({v : Fin n // v ∉ U} → Fin D) → F := fun x σR ↦
    (∏ v : {v : Fin n // v ∉ U}, φ v.1 (x v.1) (σR v)) *
    (∏ e ∈ E_R,
      if h1 : e.1 ∉ U then (if h2 : e.2 ∉ U then ψ (σR ⟨e.1, h1⟩) (σR ⟨e.2, h2⟩) else 1) else 1)
  let baseR : ({v : Fin n // v ∉ U} → Fin D) → Fin k × Fin D → F := fun σR p ↦
    ∏ w ∈ Finset.univ.filter (fun w : {v : Fin n // v ∉ U} ↦ crossAdj p.1 w.1), ψ p.2 (σR w)
  let Cross : (Fin k × Fin D → Fin B) → ({v : Fin n // v ∉ U} → Fin D) → F := fun c σR ↦
    ∏ p : Fin k × Fin D, (baseR σR p) ^ (c p).val
  let gL : Fin (B ^ (k * D)) → (Fin n → Bool) → F := fun t x ↦
    ∑ σL ∈ Finset.univ.filter (fun σL ↦ idxEquiv (compress σL) = t), WL x σL
  let gR : Fin (B ^ (k * D)) → (Fin n → Bool) → F := fun t x ↦
    ∑ σR : {v : Fin n // v ∉ U} → Fin D, WR x σR * Cross (idxEquiv.symm t) σR
  refine ⟨gL, gR, ?_, ?_, ?_⟩
  · intro t x1 x2 hx
    simp only [gL]
    apply Finset.sum_congr rfl
    intro σL _
    simp only [WL]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [hx v.1 v.2]
  · intro t x1 x2 hx
    simp only [gR]
    apply Finset.sum_congr rfl
    intro σR _
    congr 1
    simp only [WR]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [hx v.1 v.2]
  · intro x
    have hterm : ∀ (σL : {v : Fin n // v ∈ U} → Fin D) (σR : {v : Fin n // v ∉ U} → Fin D),
        let σ := σEquiv (σL, σR)
        (∏ v : Fin n, φ v (x v) (σ v)) * (∏ e ∈ E, ψ (σ e.1) (σ e.2)) =
        WL x σL * (WR x σR * Cross (compress σL) σR) := by
      intro σL σR
      dsimp only
      set σ := σEquiv (σL, σR)
      have hV : (∏ v : Fin n, φ v (x v) (σ v)) =
          (∏ v : {v : Fin n // v ∈ U}, φ v.1 (x v.1) (σL v)) *
          (∏ v : {v : Fin n // v ∉ U}, φ v.1 (x v.1) (σR v)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin n ↦ v ∈ U)]
        congr 1
        · refine Finset.prod_bij (fun v hv ↦ ⟨v, by simpa using hv⟩) ?_ ?_ ?_ ?_
          · intro v _; exact Finset.mem_univ _
          · intro v1 _ v2 _ heq
            exact congrArg Subtype.val heq
          · intro ⟨v, hv⟩ _
            exact ⟨v, by simp [hv], rfl⟩
          · intro v hv
            have hvU : v ∈ U := by simpa using hv
            simp [σ, σEquiv, hvU]
        · refine Finset.prod_bij (fun v hv ↦ ⟨v, by simpa using hv⟩) ?_ ?_ ?_ ?_
          · intro v _; exact Finset.mem_univ _
          · intro v1 _ v2 _ heq
            exact congrArg Subtype.val heq
          · intro ⟨v, hv⟩ _
            exact ⟨v, by simp [hv], rfl⟩
          · intro v hv
            have hvU : v ∉ U := by simpa using hv
            simp [σ, σEquiv, hvU]
      have hE_split : (∏ e ∈ E, ψ (σ e.1) (σ e.2)) =
          (∏ e ∈ E_L, ψ (σ e.1) (σ e.2)) *
          (∏ e ∈ E_R, ψ (σ e.1) (σ e.2)) *
          (∏ e ∈ E_X, ψ (σ e.1) (σ e.2)) := by
        have hdisj1 : Disjoint E_L E_R := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [E_L, E_R, Finset.mem_filter] at he1 he2
          exact he2.2.1 he1.2.1
        have hdisj2 : Disjoint (E_L ∪ E_R) E_X := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_union, E_L, E_R, E_X, Finset.mem_filter] at he1 he2
          rcases he1 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rcases he2.2 with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · exact hx2 h2
          · exact hx1 h1
          · exact h1 hx1
          · exact h2 hx2
        have hunion : E = (E_L ∪ E_R) ∪ E_X := by
          ext e
          simp only [Finset.mem_union, E_L, E_R, E_X, Finset.mem_filter]
          constructor
          · intro he
            by_cases h1 : e.1 ∈ U <;> by_cases h2 : e.2 ∈ U
            · exact Or.inl (Or.inl ⟨he, h1, h2⟩)
            · exact Or.inr ⟨he, Or.inl ⟨h1, h2⟩⟩
            · exact Or.inr ⟨he, Or.inr ⟨h1, h2⟩⟩
            · exact Or.inl (Or.inr ⟨he, h1, h2⟩)
          · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
        conv_lhs => rw [hunion]
        rw [Finset.prod_union hdisj2, Finset.prod_union hdisj1]
      have hEL_eq : (∏ e ∈ E_L, ψ (σ e.1) (σ e.2)) =
          ∏ e ∈ E_L, if h1 : e.1 ∈ U then (if h2 : e.2 ∈ U then ψ (σL ⟨e.1, h1⟩) (σL ⟨e.2, h2⟩) else 1) else 1 := by
        apply Finset.prod_congr rfl
        intro e he
        simp only [E_L, Finset.mem_filter] at he
        simp [σ, σEquiv, he.2.1, he.2.2]
      have hER_eq : (∏ e ∈ E_R, ψ (σ e.1) (σ e.2)) =
          ∏ e ∈ E_R, if h1 : e.1 ∉ U then (if h2 : e.2 ∉ U then ψ (σR ⟨e.1, h1⟩) (σR ⟨e.2, h2⟩) else 1) else 1 := by
        apply Finset.prod_congr rfl
        intro e he
        simp only [E_R, Finset.mem_filter] at he
        simp [σ, σEquiv, he.2.1, he.2.2]
      let SX : Finset ({v : Fin n // v ∈ U} × {v : Fin n // v ∉ U}) :=
        Finset.univ.filter (fun p ↦ crossAdj (lab c_cut p.1.1) p.2.1)
      have hEX_eq_SX : (∏ e ∈ E_X, ψ (σ e.1) (σ e.2)) =
          ∏ p ∈ SX, ψ (σL p.1) (σR p.2) := by
        symm
        refine Finset.prod_bij
          (fun p _ ↦ if p.1.1.val < p.2.1.val then (p.1.1, p.2.1) else (p.2.1, p.1.1))
          ?_ ?_ ?_ ?_
        · intro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ hp
          simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hvw : nlcAdj v w = true := (hcross_iff v w hv hw).2 hp
          have hne : v ≠ w := fun h ↦ hw (h ▸ hv)
          by_cases hlt : v.val < w.val
          · simp only [hlt, ↓reduceIte, E_X, E, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨by omega, hvw⟩, Or.inl ⟨hv, hw⟩⟩
          · have hgt : w.val < v.val := by
              have : v.val ≠ w.val := fun h ↦ hne (Fin.ext h)
              omega
            simp only [hlt, ↓reduceIte, E_X, E, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨by omega, (hnlc_sym v w).1 hvw⟩, Or.inr ⟨hw, hv⟩⟩
        · intro ⟨⟨v1, hv1⟩, ⟨w1, hw1⟩⟩ _ ⟨⟨v2, hv2⟩, ⟨w2, hw2⟩⟩ _ heq
          by_cases h1 : v1.val < w1.val <;> by_cases h2 : v2.val < w2.val
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩; rfl
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            exact False.elim (hw2 (heq.1 ▸ hv1))
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            exact False.elim (hw1 (heq.1.symm ▸ hv2))
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩; rfl
        · intro ⟨e1, e2⟩ he
          simp only [E_X, E, Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases he with ⟨⟨hle, hadj⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · refine ⟨(⟨e1, h1⟩, ⟨e2, h2⟩), ?_, ?_⟩
            · simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (hcross_iff e1 e2 h1 h2).1 hadj
            · have hlt : e1.val < e2.val := by omega
              simp [hlt]
          · refine ⟨(⟨e2, h2⟩, ⟨e1, h1⟩), ?_, ?_⟩
            · simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (hcross_iff e2 e1 h2 h1).1 ((hnlc_sym e1 e2).1 hadj)
            · have hnotlt : ¬ (e2.val < e1.val) := by omega
              simp [hnotlt]
        · intro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ _
          by_cases hlt : v.val < w.val
          · simp [hlt, σ, σEquiv, hv, hw]
          · simp only [hlt, ↓reduceIte, σ, σEquiv, Equiv.coe_fn_mk, hv, hw, ↓reduceDIte]
            exact hψ_sym _ _
      have hSX_eq_Cross : (∏ p ∈ SX, ψ (σL p.1) (σR p.2)) = Cross (compress σL) σR := by
        have hnest : (∏ p ∈ SX, ψ (σL p.1) (σR p.2)) =
            ∏ v : {v : Fin n // v ∈ U}, baseR σR (lab c_cut v.1, σL v) := by
          have hSX_eq : SX = (Finset.univ : Finset {v : Fin n // v ∈ U}).biUnion
              (fun v ↦ (Finset.univ.filter (fun w : {v : Fin n // v ∉ U} ↦ crossAdj (lab c_cut v.1) w.1)).map
                ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
            ext ⟨v, w⟩
            simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
            constructor
            · intro h; exact ⟨v, w, h, rfl⟩
            · rintro ⟨v', w', h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h
          rw [hSX_eq, Finset.prod_biUnion]
          · apply Finset.prod_congr rfl
            intro v _
            rw [Finset.prod_map]
            rfl
          · intro v1 _ v2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_map] at hp1 hp2
            rcases hp1 with ⟨w1, _, rfl⟩
            rcases hp2 with ⟨w2, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
        rw [hnest]
        rw [← Finset.prod_fiberwise_of_maps_to
          (s := (Finset.univ : Finset {v : Fin n // v ∈ U}))
          (t := (Finset.univ : Finset (Fin k × Fin D)))
          (g := fun v ↦ (lab c_cut v.1, σL v))
          (fun _ _ ↦ Finset.mem_univ _)]
        simp only [Cross]
        apply Finset.prod_congr rfl
        intro p _
        have hfib : (∏ v ∈ Finset.univ.filter (fun v : {v : Fin n // v ∈ U} ↦ (lab c_cut v.1, σL v) = p),
            baseR σR (lab c_cut v.1, σL v)) =
            (baseR σR p) ^ (Finset.univ.filter (fun v : {v : Fin n // v ∈ U} ↦ lab c_cut v.1 = p.1 ∧ σL v = p.2)).card := by
          have hfilter_eq : Finset.univ.filter (fun v : {v : Fin n // v ∈ U} ↦ (lab c_cut v.1, σL v) = p) =
              Finset.univ.filter (fun v : {v : Fin n // v ∈ U} ↦ lab c_cut v.1 = p.1 ∧ σL v = p.2) := by
            ext v
            simp [Prod.ext_iff]
          rw [hfilter_eq]
          have hconst : ∀ v ∈ Finset.univ.filter (fun v : {v : Fin n // v ∈ U} ↦ lab c_cut v.1 = p.1 ∧ σL v = p.2),
              baseR σR (lab c_cut v.1, σL v) = baseR σR p := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            rw [hv.1, hv.2]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        rw [hfib]
        exact hcompress σL σR p (baseR σR p)
          ⟨Finset.univ.filter (fun w : {v : Fin n // v ∉ U} ↦ crossAdj p.1 w.1), rfl⟩
      rw [hV, hE_split, hEL_eq, hER_eq, hEX_eq_SX, hSX_eq_Cross]
      simp only [WL, WR]
      ring
    rw [Fintype.sum_equiv σEquiv.symm _
      (fun p ↦ WL x p.1 * (WR x p.2 * Cross (compress p.1) p.2))]
    · rw [Fintype.sum_prod_type]
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ({v : Fin n // v ∈ U} → Fin D)))
        (t := (Finset.univ : Finset (Fin (B ^ (k * D)))))
        (g := fun σL ↦ idxEquiv (compress σL))
        (fun _ _ ↦ Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro t _
      simp only [gL, gR, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σL hσL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσL
      have hc : compress σL = idxEquiv.symm t := by
        rw [← hσL, Equiv.symm_apply_apply]
      rw [hc, Finset.mul_sum]
    · intro σ
      have h := hterm (σEquiv.symm σ).1 (σEquiv.symm σ).2
      change (∏ v, φ v (x v) (σEquiv (σEquiv.symm σ) v)) * (∏ e ∈ E, ψ (σEquiv (σEquiv.symm σ) e.1) (σEquiv (σEquiv.symm σ) e.2)) = _ at h
      rw [Equiv.apply_symm_apply] at h
      exact h

end MainCompression

end NlcCutRankCompression

/-- Exact statement of OpenGoat pnp tier-2 row 2621581503d1 (feeds og-15605bcb2eb4, Wanke 1994). -/
theorem t_2621581503d1 :
  ∀ (F : Type) [CommRing F],
    ∀ (n mT k D M_ord : Nat) (hmT : Nat.lt 0 mT),
      1 ≤ D → 1 ≤ M_ord →
      ∀ (parent : Fin mT → Fin mT),
        parent ⟨0, hmT⟩ = ⟨0, hmT⟩ →
        (∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val) →
        ∀ (xbag : Fin n → Fin mT) (op : Fin mT → Fin 3) (initLab : Fin mT → Fin k)
          (relMap : Fin mT → Fin k → Fin k) (joinRel : Fin mT → Fin k → Fin k → Bool)
          (lab : Fin mT → Fin n → Fin k) (nlcAdj : Fin n → Fin n → Bool),
          (∀ u a b, joinRel u a b = joinRel u b a) →
          (∀ v : Fin n, lab (xbag v) v = initLab (xbag v)) →
          (∀ (u : Fin mT) (v : Fin n),
            u.val ≠ 0 →
            (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = u) →
            lab (parent u) v = if op (parent u) = 1 then relMap (parent u) (lab u v) else lab u v) →
          (∀ v w : Fin n,
            nlcAdj v w = true ↔
              v ≠ w ∧
              ∃ u c₁ c₂ : Fin mT,
                op u = 2 ∧ c₁ ≠ c₂ ∧ c₁.val ≠ 0 ∧ c₂.val ≠ 0 ∧
                parent c₁ = u ∧ parent c₂ = u ∧
                (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c₁) ∧
                (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag w) = c₂) ∧
                joinRel u (lab c₁ v) (lab c₂ w) = true) →
          ∀ (c_cut : Fin mT),
            let U : Finset (Fin n) :=
              Finset.univ.filter (fun v : Fin n ↦ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut);
            ∀ (φ : Fin n → Bool → Fin D → F) (ψ : Fin D → Fin D → F),
              (∀ a b, ψ a b = ψ b a) →
              ((∀ a b, (ψ a b) ^ M_ord = 1) →
                ∃ (gL gR : Fin (M_ord ^ (k * D)) → (Fin n → Bool) → F),
                  (∀ t x₁ x₂, (∀ v ∈ U, x₁ v = x₂ v) → gL t x₁ = gL t x₂) ∧
                  (∀ t x₁ x₂, (∀ v ∉ U, x₁ v = x₂ v) → gR t x₁ = gR t x₂) ∧
                  (∀ x : Fin n → Bool,
                    Finset.sum (Finset.univ : Finset (Fin n → Fin D)) (fun σ ↦
                      (Finset.prod (Finset.univ : Finset (Fin n)) (fun v ↦ φ v (x v) (σ v))) *
                      (Finset.prod (Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1.val + 1 ≤ e.2.val ∧ nlcAdj e.1 e.2 = true)) (fun e ↦ ψ (σ e.1) (σ e.2)))) =
                    Finset.sum (Finset.univ : Finset (Fin (M_ord ^ (k * D)))) (fun t ↦ gL t x * gR t x))) ∧
              (∃ (gL gR : Fin ((n + 1) ^ (k * D)) → (Fin n → Bool) → F),
                (∀ t x₁ x₂, (∀ v ∈ U, x₁ v = x₂ v) → gL t x₁ = gL t x₂) ∧
                (∀ t x₁ x₂, (∀ v ∉ U, x₁ v = x₂ v) → gR t x₁ = gR t x₂) ∧
                (∀ x : Fin n → Bool,
                  Finset.sum (Finset.univ : Finset (Fin n → Fin D)) (fun σ ↦
                    (Finset.prod (Finset.univ : Finset (Fin n)) (fun v ↦ φ v (x v) (σ v))) *
                    (Finset.prod (Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1.val + 1 ≤ e.2.val ∧ nlcAdj e.1 e.2 = true)) (fun e ↦ ψ (σ e.1) (σ e.2)))) =
                  Finset.sum (Finset.univ : Finset (Fin ((n + 1) ^ (k * D)))) (fun t ↦ gL t x * gR t x))) := by
  intro F _ n mT k D M_ord hmT _ hM parent h0 hdec xbag op _ relMap joinRel lab nlcAdj
    hjoin_sym _ hlab_step hnlcAdj c_cut U φ ψ hψ_sym
  constructor
  · intro hroot
    have hMpos : 0 < M_ord := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
    exact NlcCutRankCompression.nlc_compress_general F n mT k D M_ord hmT hMpos
      parent h0 hdec xbag op relMap joinRel lab nlcAdj hjoin_sym hlab_step hnlcAdj
      c_cut φ ψ hψ_sym
      (fun σL p ↦ ⟨(Finset.univ.filter (fun v ↦ lab c_cut v.1 = p.1 ∧ σL v = p.2)).card % M_ord,
        Nat.mod_lt _ hMpos⟩)
      (fun σL σR p base ⟨s, hs⟩ ↦ by
        have hbase_pow : base ^ M_ord = 1 := by
          rw [hs]
          exact NlcCutRankCompression.prod_pow_eq_one s (fun w ↦ ψ p.2 (σR w)) M_ord
            (fun w _ ↦ hroot p.2 (σR w))
        exact NlcCutRankCompression.pow_mod_of_pow_eq_one hbase_pow _)
  · exact NlcCutRankCompression.nlc_compress_general F n mT k D (n + 1) hmT (Nat.succ_pos n)
      parent h0 hdec xbag op relMap joinRel lab nlcAdj hjoin_sym hlab_step hnlcAdj
      c_cut φ ψ hψ_sym
      (fun σL p ↦ ⟨(Finset.univ.filter (fun v ↦ lab c_cut v.1 = p.1 ∧ σL v = p.2)).card, by
        exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by
          rw [Finset.card_univ, Fintype.card_coe]
          exact le_trans (Finset.card_le_univ _) (by simp)))⟩)
      (fun _ _ _ _ _ ↦ rfl)

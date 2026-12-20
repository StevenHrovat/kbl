import Mathlib

/-!
DMP / PDL IM Frame (8031992369be — Coupled-Entry Loop-Hafnian Bivariate Rank Bound):
- COUNT: CommRing R, types U V, N mc ρ : ℕ, matrices A : U → Matrix (Fin N) (Fin N) R,
  B : V → Matrix (Fin N) (Fin N) R, mc coupled single-entry perturbations at (pIdx t, qIdx t)
  of bivariate rank ρ (∑ rx, f t rx u * g t rx v).
- WHY-LINKS:
  (1) Generalize to the subset-restricted Loop-Hafnian lhOn S M summing over involutions
      σ ∈ Perm (Fin N) fixing (Fin N) \ S pointwise, with product over i ∈ S, i ≤ σ i.
  (2) Base case (mc = 0): lhOn S (X + Y) = ∑ T ⊆ S, lhOn T X * lhOn (S \ T) Y by expanding
      ∏ (X + Y) over subsets U of edges and partitioning vertices into T = ⋃_{i ∈ U} {i, σ i}
      and S \ T, yielding bivariate rank ≤ |Finset (Fin N)| = 2^N.
  (3) Inductive step (mc → mc + 1): adding a single-entry perturbation Δ at (p, q) either
      leaves lhOn S unchanged (when ¬(p ∈ S ∧ q ∈ S ∧ p ≤ q)) or splits involutions by σ p = q:
      lhOn S M' = lhOn S M + Δ * lhOn (S \ {p, q}) M via the involution bijection τ = swap p q * σ.
      Expanding Δ = ∑ rx, f rx u * g rx v multiplies the bivariate rank bound by (ρ + 1).
- TICKS: finite involution bijection + Finset.prod_add + induction on mc.
- BREAK: Checked p = q (fixed point; {p, q} = {p}, swap p p = 1, E(σ).erase p = (S \ {p}).filter (i ≤ σ i)),
  p < q (2-cycle; q ∉ E(σ) since q > p = σ q), p > q (never appears in E(σ)), repeated (pIdx t, qIdx t)
  (still linear in the new perturbation since i ≠ p forces (i, σ i) ≠ (p, q)), ρ = 0, mc = 0, N = 0.
-/

namespace LoopHafRank

section Rank

variable {R : Type} [CommRing R] {U V : Type}

def HasBivarRank (k : Nat) (h : U → V → R) : Prop :=
  ∃ (F : Fin k → U → R) (G : Fin k → V → R),
    ∀ u v, h u v = Finset.sum Finset.univ (fun t : Fin k ↦ F t u * G t v)

lemma HasBivarRank.mono {k₁ k₂ : Nat} {h : U → V → R}
    (hle : k₁ ≤ k₂) (hh : HasBivarRank k₁ h) : HasBivarRank k₂ h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨F, G, hFG⟩ := hh
  refine ⟨Fin.addCases F (fun _ _ ↦ 0), Fin.addCases G (fun _ _ ↦ 0), fun u v ↦ ?_⟩
  rw [hFG u v, Fin.sum_univ_add]
  simp

lemma HasBivarRank.add {k₁ k₂ : Nat} {h₁ h₂ : U → V → R}
    (hh₁ : HasBivarRank k₁ h₁) (hh₂ : HasBivarRank k₂ h₂) :
    HasBivarRank (k₁ + k₂) (fun u v ↦ h₁ u v + h₂ u v) := by
  obtain ⟨F₁, G₁, hFG₁⟩ := hh₁
  obtain ⟨F₂, G₂, hFG₂⟩ := hh₂
  refine ⟨Fin.addCases F₁ F₂, Fin.addCases G₁ G₂, fun u v ↦ ?_⟩
  dsimp only
  rw [hFG₁ u v, hFG₂ u v, Fin.sum_univ_add]
  simp

lemma HasBivarRank.mul_rank1 {k : Nat} {h : U → V → R}
    (a : U → R) (b : V → R) (hh : HasBivarRank k h) :
    HasBivarRank k (fun u v ↦ a u * b v * h u v) := by
  obtain ⟨F, G, hFG⟩ := hh
  refine ⟨fun t u ↦ a u * F t u, fun t v ↦ b v * G t v, fun u v ↦ ?_⟩
  dsimp only
  rw [hFG u v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

lemma HasBivarRank.fin_sum {m k : Nat} {h : Fin m → U → V → R}
    (hh : ∀ i, HasBivarRank k (h i)) :
    HasBivarRank (m * k) (fun u v ↦ Finset.sum Finset.univ (fun i : Fin m ↦ h i u v)) := by
  classical
  choose F G hFG using hh
  refine ⟨fun t u ↦ F (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 u,
    fun t v ↦ G (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 v, fun u v ↦ ?_⟩
  dsimp only
  have hsum :
      Finset.sum Finset.univ
        (fun t : Fin (m * k) ↦
          F (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 u *
          G (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 v) =
      Finset.sum Finset.univ
        (fun p : Fin m × Fin k ↦ F p.1 p.2 u * G p.1 p.2 v) :=
    Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin m × Fin k ↦ F p.1 p.2 u * G p.1 p.2 v)
  rw [hsum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ hFG i u v

lemma HasBivarRank.add_fin_sum {ρ k : Nat} {h0 : U → V → R} {h1 : Fin ρ → U → V → R}
    (h0r : HasBivarRank k h0) (h1r : ∀ rx, HasBivarRank k (h1 rx)) :
    HasBivarRank ((ρ + 1) * k)
      (fun u v ↦ h0 u v + Finset.sum Finset.univ (fun rx : Fin ρ ↦ h1 rx u v)) := by
  have h := HasBivarRank.add (HasBivarRank.fin_sum h1r) h0r
  have hmul : ρ * k + k = (ρ + 1) * k := by ring
  rw [hmul] at h
  obtain ⟨F, G, hFG⟩ := h
  refine ⟨F, G, fun u v ↦ ?_⟩
  dsimp only
  rw [add_comm]
  exact hFG u v

end Rank

section LoopHaf

variable {R : Type} [CommRing R] {N : Nat}

def invOn (S : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
  Finset.filter (fun σ : Equiv.Perm (Fin N) ↦ σ * σ = 1 ∧ ∀ i : Fin N, i ∉ S → σ i = i)
    Finset.univ

def edgesOn (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  S.filter (fun i : Fin N ↦ i ≤ σ i)

def lhOn (S : Finset (Fin N)) (M : Matrix (Fin N) (Fin N) R) : R :=
  Finset.sum (invOn S) (fun σ ↦
    Finset.prod (edgesOn S σ) (fun i ↦ M i (σ i)))

lemma inv_apply_apply {σ : Equiv.Perm (Fin N)} (h : σ * σ = 1) (i : Fin N) :
    σ (σ i) = i := by
  have h1 := Equiv.Perm.ext_iff.mp h i
  simpa using h1

lemma invOn_maps_mem {S : Finset (Fin N)} {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ invOn S) {i : Fin N} (hi : i ∈ S) : σ i ∈ S := by
  rw [invOn, Finset.mem_filter] at hσ
  obtain ⟨_, hinv, hfix⟩ := hσ
  by_contra hni
  have h1 : σ (σ i) = σ i := hfix (σ i) hni
  rw [inv_apply_apply hinv i] at h1
  exact hni (h1 ▸ hi)

def restrictInv (T : Finset (Fin N)) (σ : Equiv.Perm (Fin N))
    (hinv : σ * σ = 1) (hT : ∀ j, j ∈ T → σ j ∈ T) : Equiv.Perm (Fin N) where
  toFun j := if j ∈ T then σ j else j
  invFun j := if j ∈ T then σ j else j
  left_inv j := by
    by_cases hj : j ∈ T
    · simp [hj, hT j hj, inv_apply_apply hinv j]
    · simp [hj]
  right_inv j := by
    by_cases hj : j ∈ T
    · simp [hj, hT j hj, inv_apply_apply hinv j]
    · simp [hj]

lemma restrictInv_mul_self (T : Finset (Fin N)) (σ : Equiv.Perm (Fin N))
    (hinv : σ * σ = 1) (hT : ∀ j, j ∈ T → σ j ∈ T) :
    restrictInv T σ hinv hT * restrictInv T σ hinv hT = 1 := by
  apply Equiv.Perm.ext
  intro j
  change restrictInv T σ hinv hT (restrictInv T σ hinv hT j) = j
  exact (restrictInv T σ hinv hT).left_inv j

lemma restrictInv_mem_invOn (T : Finset (Fin N)) (σ : Equiv.Perm (Fin N))
    (hinv : σ * σ = 1) (hT : ∀ j, j ∈ T → σ j ∈ T) :
    restrictInv T σ hinv hT ∈ invOn T := by
  rw [invOn, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, restrictInv_mul_self T σ hinv hT, fun i hi ↦ ?_⟩
  simp [restrictInv, hi]

lemma lhOn_add (S : Finset (Fin N)) (X Y : Matrix (Fin N) (Fin N) R) :
    lhOn S (X + Y) =
      Finset.sum S.powerset (fun T ↦ lhOn T X * lhOn (S \ T) Y) := by
  classical
  have hlhs :
      lhOn S (X + Y) =
        Finset.sum ((invOn S).sigma (fun σ ↦ (edgesOn S σ).powerset))
          (fun p ↦
            (Finset.prod p.2 (fun i ↦ X i (p.1 i))) *
            (Finset.prod (edgesOn S p.1 \ p.2) (fun i ↦ Y i (p.1 i)))) := by
    rw [lhOn, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simpa [Matrix.add_apply] using
      (Finset.prod_add (fun i ↦ X i (σ i)) (fun i ↦ Y i (σ i)) (edgesOn S σ))
  have hrhs :
      Finset.sum S.powerset (fun T ↦ lhOn T X * lhOn (S \ T) Y) =
        Finset.sum (S.powerset.sigma (fun T ↦ invOn T ×ˢ invOn (S \ T)))
          (fun q ↦
            (Finset.prod (edgesOn q.1 q.2.1) (fun i ↦ X i (q.2.1 i))) *
            (Finset.prod (edgesOn (S \ q.1) q.2.2) (fun i ↦ Y i (q.2.2 i)))) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [lhOn, lhOn, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hlhs, hrhs]
  let toT : (Σ σ : Equiv.Perm (Fin N), Finset (Fin N)) → Finset (Fin N) :=
    fun p ↦ p.2.biUnion (fun i ↦ ({i, p.1 i} : Finset (Fin N)))
  let fwd : (Σ σ : Equiv.Perm (Fin N), Finset (Fin N)) →
      (Σ T : Finset (Fin N), Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) :=
    fun p ↦
      if h : p.1 * p.1 = 1 ∧ (∀ j, j ∈ toT p → p.1 j ∈ toT p) ∧
          (∀ j, j ∈ S \ toT p → p.1 j ∈ S \ toT p) then
        ⟨toT p, (restrictInv (toT p) p.1 h.1 h.2.1, restrictInv (S \ toT p) p.1 h.1 h.2.2)⟩
      else ⟨∅, (1, 1)⟩
  let bwd : (Σ T : Finset (Fin N), Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) →
      (Σ σ : Equiv.Perm (Fin N), Finset (Fin N)) :=
    fun q ↦ ⟨q.2.1 * q.2.2, edgesOn q.1 q.2.1⟩
  have hT_inv : ∀ (p : Σ σ : Equiv.Perm (Fin N), Finset (Fin N)),
      p ∈ (invOn S).sigma (fun σ ↦ (edgesOn S σ).powerset) →
      p.1 * p.1 = 1 ∧ (∀ j, j ∈ toT p → p.1 j ∈ toT p) ∧
        (∀ j, j ∈ S \ toT p → p.1 j ∈ S \ toT p) ∧ toT p ⊆ S := by
    intro p hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨hσ, hU⟩ := hp
    rw [Finset.mem_powerset] at hU
    have hinv : p.1 * p.1 = 1 := (Finset.mem_filter.mp hσ).2.1
    have hTin : ∀ j, j ∈ toT p → p.1 j ∈ toT p := by
      intro j hj
      rw [Finset.mem_biUnion] at hj ⊢
      obtain ⟨i, hi, hji⟩ := hj
      refine ⟨i, hi, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hji ⊢
      rcases hji with rfl | rfl
      · right; rfl
      · left; exact inv_apply_apply hinv i
    have hsub : toT p ⊆ S := by
      intro j hj
      rw [Finset.mem_biUnion] at hj
      obtain ⟨i, hi, hji⟩ := hj
      have hiS : i ∈ S := (Finset.mem_filter.mp (hU hi)).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hji
      rcases hji with rfl | rfl
      · exact hiS
      · exact invOn_maps_mem hσ hiS
    have hSTin : ∀ j, j ∈ S \ toT p → p.1 j ∈ S \ toT p := by
      intro j hj
      rw [Finset.mem_sdiff] at hj ⊢
      refine ⟨invOn_maps_mem hσ hj.1, fun hmem ↦ hj.2 ?_⟩
      have := hTin (p.1 j) hmem
      rwa [inv_apply_apply hinv j] at this
    exact ⟨hinv, hTin, hSTin, hsub⟩
  have hfwd_eq : ∀ (p : Σ σ : Equiv.Perm (Fin N), Finset (Fin N))
      (hp : p ∈ (invOn S).sigma (fun σ ↦ (edgesOn S σ).powerset)),
      fwd p = ⟨toT p,
        (restrictInv (toT p) p.1 (hT_inv p hp).1 (hT_inv p hp).2.1,
         restrictInv (S \ toT p) p.1 (hT_inv p hp).1 (hT_inv p hp).2.2.1)⟩ := by
    intro p hp
    have hinfo := hT_inv p hp
    have hcond : p.1 * p.1 = 1 ∧ (∀ j, j ∈ toT p → p.1 j ∈ toT p) ∧
        (∀ j, j ∈ S \ toT p → p.1 j ∈ S \ toT p) := ⟨hinfo.1, hinfo.2.1, hinfo.2.2.1⟩
    dsimp only [fwd]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hmem_toT_iff : ∀ (p : Σ σ : Equiv.Perm (Fin N), Finset (Fin N)),
      p ∈ (invOn S).sigma (fun σ ↦ (edgesOn S σ).powerset) →
      ∀ i ∈ edgesOn S p.1, i ∈ toT p ↔ i ∈ p.2 := by
    intro p hp i hiE
    have hσ : p.1 ∈ invOn S := (Finset.mem_sigma.mp hp).1
    have hU : p.2 ⊆ edgesOn S p.1 := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
    have hinv : p.1 * p.1 = 1 := (Finset.mem_filter.mp hσ).2.1
    have hi_le : i ≤ p.1 i := (Finset.mem_filter.mp hiE).2
    constructor
    · intro hiT
      rw [Finset.mem_biUnion] at hiT
      obtain ⟨k, hk, hik⟩ := hiT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hik
      rcases hik with rfl | rfl
      · exact hk
      · have hk_le : k ≤ p.1 k := (Finset.mem_filter.mp (hU hk)).2
        have hpk_le : p.1 k ≤ k := by simpa [inv_apply_apply hinv k] using hi_le
        have heq : p.1 k = k := le_antisymm hpk_le hk_le
        rwa [heq]
    · intro hiU
      rw [Finset.mem_biUnion]
      exact ⟨i, hiU, by simp⟩
  refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hinfo := hT_inv p hp
    rw [hfwd_eq p hp]
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product]
    exact ⟨hinfo.2.2.2,
      restrictInv_mem_invOn (toT p) p.1 hinfo.1 hinfo.2.1,
      restrictInv_mem_invOn (S \ toT p) p.1 hinfo.1 hinfo.2.2.1⟩
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product] at hq
    obtain ⟨hTS, hσ₁, hσ₂⟩ := hq
    rw [invOn, Finset.mem_filter] at hσ₁ hσ₂
    have hdisj : ∀ j, j ∈ q.1 → j ∉ S \ q.1 := fun j hj h ↦ (Finset.mem_sdiff.mp h).2 hj
    have hcomm_apply : ∀ j, (q.2.1 * q.2.2) j = if j ∈ q.1 then q.2.1 j else q.2.2 j := by
      intro j
      change q.2.1 (q.2.2 j) = _
      by_cases hj : j ∈ q.1
      · have hfix2 : q.2.2 j = j := hσ₂.2.2 j (hdisj j hj)
        simp [hj, hfix2]
      · by_cases hjS : j ∈ S
        · have hjST : j ∈ S \ q.1 := Finset.mem_sdiff.mpr ⟨hjS, hj⟩
          have hmem2 : q.2.2 j ∈ S \ q.1 :=
            invOn_maps_mem (Finset.mem_filter.mpr hσ₂) hjST
          have hnot1 : q.2.2 j ∉ q.1 := (Finset.mem_sdiff.mp hmem2).2
          simp [hj, hσ₁.2.2 (q.2.2 j) hnot1]
        · have hfix2 : q.2.2 j = j := hσ₂.2.2 j (fun h ↦ hjS (Finset.mem_sdiff.mp h).1)
          have hfix1 : q.2.1 j = j := hσ₁.2.2 j hj
          simp [hj, hfix2, hfix1]
    have hinv_prod : (q.2.1 * q.2.2) * (q.2.1 * q.2.2) = 1 := by
      apply Equiv.Perm.ext
      intro j
      change (q.2.1 * q.2.2) ((q.2.1 * q.2.2) j) = j
      rw [hcomm_apply j]
      by_cases hj : j ∈ q.1
      · simp only [hj, ↓reduceIte]
        have hmem1 : q.2.1 j ∈ q.1 := invOn_maps_mem (Finset.mem_filter.mpr hσ₁) hj
        simp [hcomm_apply (q.2.1 j), hmem1, inv_apply_apply hσ₁.2.1 j]
      · simp only [hj, ↓reduceIte]
        by_cases hjS : j ∈ S
        · have hjST : j ∈ S \ q.1 := Finset.mem_sdiff.mpr ⟨hjS, hj⟩
          have hmem2 : q.2.2 j ∈ S \ q.1 :=
            invOn_maps_mem (Finset.mem_filter.mpr hσ₂) hjST
          have hnot1 : q.2.2 j ∉ q.1 := (Finset.mem_sdiff.mp hmem2).2
          simp [hcomm_apply (q.2.2 j), hnot1, inv_apply_apply hσ₂.2.1 j]
        · have hfix2 : q.2.2 j = j := hσ₂.2.2 j (fun h ↦ hjS (Finset.mem_sdiff.mp h).1)
          simp [hfix2, hcomm_apply j, hj]
    have hmem_inv : q.2.1 * q.2.2 ∈ invOn S := by
      rw [invOn, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hinv_prod, fun i hi ↦ ?_⟩
      have hi1 : i ∉ q.1 := fun h ↦ hi (hTS h)
      have hi2 : i ∉ S \ q.1 := fun h ↦ hi (Finset.mem_sdiff.mp h).1
      simp [hcomm_apply i, hi1, hσ₂.2.2 i hi2]
    rw [Finset.mem_sigma, Finset.mem_powerset]
    refine ⟨hmem_inv, fun i hi ↦ ?_⟩
    simp only [bwd, edgesOn, Finset.mem_filter] at hi ⊢
    exact ⟨hTS hi.1, by rw [hcomm_apply i]; simp [hi.1, hi.2]⟩
  · intro p hp
    have hinfo := hT_inv p hp
    rw [hfwd_eq p hp]
    dsimp only [bwd]
    have hσ : p.1 ∈ invOn S := (Finset.mem_sigma.mp hp).1
    have hU : p.2 ⊆ edgesOn S p.1 := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
    have hperm :
        restrictInv (toT p) p.1 hinfo.1 hinfo.2.1 *
          restrictInv (S \ toT p) p.1 hinfo.1 hinfo.2.2.1 = p.1 := by
      apply Equiv.Perm.ext
      intro j
      change restrictInv (toT p) p.1 hinfo.1 hinfo.2.1
        (restrictInv (S \ toT p) p.1 hinfo.1 hinfo.2.2.1 j) = p.1 j
      by_cases hjT : j ∈ toT p
      · have hjnot : j ∉ S \ toT p := fun h ↦ (Finset.mem_sdiff.mp h).2 hjT
        simp [restrictInv, hjT]
      · by_cases hjS : j ∈ S
        · have hjST : j ∈ S \ toT p := Finset.mem_sdiff.mpr ⟨hjS, hjT⟩
          have hpj : p.1 j ∈ S \ toT p := hinfo.2.2.1 j hjST
          have hpjnot : p.1 j ∉ toT p := (Finset.mem_sdiff.mp hpj).2
          simp [restrictInv, hjS, hjT, hpjnot]
        · have hjnot : j ∉ S \ toT p := fun h ↦ hjS (Finset.mem_sdiff.mp h).1
          have hfix : p.1 j = j := (Finset.mem_filter.mp hσ).2.2 j hjS
          simp [restrictInv, hjS, hjT, hfix]
    have hedges : edgesOn (toT p) (restrictInv (toT p) p.1 hinfo.1 hinfo.2.1) = p.2 := by
      ext i
      rw [edgesOn, Finset.mem_filter]
      constructor
      · rintro ⟨hiT, hle⟩
        simp only [restrictInv, Equiv.coe_fn_mk, hiT, ↓reduceIte] at hle
        exact (hmem_toT_iff p hp i (Finset.mem_filter.mpr ⟨hinfo.2.2.2 hiT, hle⟩)).mp hiT
      · intro hiU
        have hiE := hU hiU
        have hiT : i ∈ toT p := (hmem_toT_iff p hp i hiE).mpr hiU
        refine ⟨hiT, ?_⟩
        simp only [restrictInv, Equiv.coe_fn_mk, hiT, ↓reduceIte]
        exact (Finset.mem_filter.mp hiE).2
    cases p with
    | mk σ U =>
      dsimp at hperm hedges ⊢
      exact Sigma.ext hperm (heq_of_eq hedges)
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product] at hq
    obtain ⟨hTS, hσ₁, hσ₂⟩ := hq
    have hσ₁f := Finset.mem_filter.mp hσ₁
    have hσ₂f := Finset.mem_filter.mp hσ₂
    have hcomm_apply : ∀ j, (q.2.1 * q.2.2) j = if j ∈ q.1 then q.2.1 j else q.2.2 j := by
      intro j
      change q.2.1 (q.2.2 j) = _
      by_cases hj : j ∈ q.1
      · have hfix2 : q.2.2 j = j := hσ₂f.2.2 j (fun h ↦ (Finset.mem_sdiff.mp h).2 hj)
        simp [hj, hfix2]
      · by_cases hjS : j ∈ S
        · have hjST : j ∈ S \ q.1 := Finset.mem_sdiff.mpr ⟨hjS, hj⟩
          have hmem2 : q.2.2 j ∈ S \ q.1 := invOn_maps_mem hσ₂ hjST
          simp [hj, hσ₁f.2.2 (q.2.2 j) (Finset.mem_sdiff.mp hmem2).2]
        · have hfix2 : q.2.2 j = j := hσ₂f.2.2 j (fun h ↦ hjS (Finset.mem_sdiff.mp h).1)
          have hfix1 : q.2.1 j = j := hσ₁f.2.2 j hj
          simp [hj, hfix2, hfix1]
    have htoT_eq : toT (bwd q) = q.1 := by
      ext j
      simp only [toT, bwd, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl | rfl⟩
        · exact (Finset.mem_filter.mp hi).1
        · have hi1 : i ∈ q.1 := (Finset.mem_filter.mp hi).1
          simp only [hcomm_apply i, hi1, ↓reduceIte]
          exact invOn_maps_mem hσ₁ hi1
      · intro hj
        by_cases hle : j ≤ q.2.1 j
        · exact ⟨j, Finset.mem_filter.mpr ⟨hj, hle⟩, Or.inl rfl⟩
        · have hlt : q.2.1 j ≤ j := le_of_not_ge hle
          have hmem : q.2.1 j ∈ q.1 := invOn_maps_mem hσ₁ hj
          refine ⟨q.2.1 j, Finset.mem_filter.mpr ⟨hmem, ?_⟩, Or.inr ?_⟩
          · rwa [inv_apply_apply hσ₁f.2.1 j]
          · simp [hcomm_apply (q.2.1 j), hmem, inv_apply_apply hσ₁f.2.1 j]
    have hbwd_mem : bwd q ∈ (invOn S).sigma (fun σ ↦ (edgesOn S σ).powerset) := by
      have hinv_prod : (q.2.1 * q.2.2) * (q.2.1 * q.2.2) = 1 := by
        apply Equiv.Perm.ext
        intro j
        change (q.2.1 * q.2.2) ((q.2.1 * q.2.2) j) = j
        rw [hcomm_apply j]
        by_cases hj : j ∈ q.1
        · simp only [hj, ↓reduceIte]
          have hmem1 : q.2.1 j ∈ q.1 := invOn_maps_mem hσ₁ hj
          simp [hcomm_apply (q.2.1 j), hmem1, inv_apply_apply hσ₁f.2.1 j]
        · simp only [hj, ↓reduceIte]
          by_cases hjS : j ∈ S
          · have hjST : j ∈ S \ q.1 := Finset.mem_sdiff.mpr ⟨hjS, hj⟩
            have hmem2 : q.2.2 j ∈ S \ q.1 := invOn_maps_mem hσ₂ hjST
            have hnot1 : q.2.2 j ∉ q.1 := (Finset.mem_sdiff.mp hmem2).2
            simp [hcomm_apply (q.2.2 j), hnot1, inv_apply_apply hσ₂f.2.1 j]
          · have hfix2 : q.2.2 j = j := hσ₂f.2.2 j (fun h ↦ hjS (Finset.mem_sdiff.mp h).1)
            simp [hfix2, hcomm_apply j, hj]
      rw [Finset.mem_sigma, Finset.mem_powerset]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_prod, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
      · have hi1 : i ∉ q.1 := fun h ↦ hi (hTS h)
        have hi2 : i ∉ S \ q.1 := fun h ↦ hi (Finset.mem_sdiff.mp h).1
        dsimp only [bwd]
        simp [hcomm_apply i, hi1, hσ₂f.2.2 i hi2]
      · dsimp only [bwd] at hi ⊢
        rw [edgesOn, Finset.mem_filter] at hi ⊢
        exact ⟨hTS hi.1, by rw [hcomm_apply i]; simp [hi.1, hi.2]⟩
    rw [hfwd_eq (bwd q) hbwd_mem]
    have hinfo := hT_inv (bwd q) hbwd_mem
    cases q with
    | mk T pair =>
      cases pair with
      | mk σ₁ σ₂ =>
        dsimp at htoT_eq hcomm_apply hσ₁f hσ₂f ⊢
        have h1 : restrictInv (toT (bwd ⟨T, (σ₁, σ₂)⟩)) (bwd ⟨T, (σ₁, σ₂)⟩).1 hinfo.1 hinfo.2.1 = σ₁ := by
          apply Equiv.Perm.ext
          intro j
          change (if j ∈ toT (bwd ⟨T, (σ₁, σ₂)⟩) then (σ₁ * σ₂) j else j) = σ₁ j
          rw [htoT_eq]
          by_cases hj : j ∈ T
          · simp [hj, hcomm_apply j]
          · simp [hj, hσ₁f.2.2 j hj]
        have h2 : restrictInv (S \ toT (bwd ⟨T, (σ₁, σ₂)⟩)) (bwd ⟨T, (σ₁, σ₂)⟩).1 hinfo.1 hinfo.2.2.1 = σ₂ := by
          apply Equiv.Perm.ext
          intro j
          change (if j ∈ S \ toT (bwd ⟨T, (σ₁, σ₂)⟩) then (σ₁ * σ₂) j else j) = σ₂ j
          rw [htoT_eq]
          by_cases hjST : j ∈ S \ T
          · have hjT : j ∉ T := (Finset.mem_sdiff.mp hjST).2
            simp [hjST, hcomm_apply j, hjT]
          · simp [hjST, hσ₂f.2.2 j hjST]
        exact Sigma.ext htoT_eq (heq_of_eq (Prod.ext h1 h2))
  · intro p hp
    have hinfo := hT_inv p hp
    rw [hfwd_eq p hp]
    dsimp only
    have hU : p.2 ⊆ edgesOn S p.1 := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
    have hE1 : edgesOn (toT p) (restrictInv (toT p) p.1 hinfo.1 hinfo.2.1) = p.2 := by
      ext i
      rw [edgesOn, Finset.mem_filter]
      constructor
      · rintro ⟨hiT, hle⟩
        simp only [restrictInv, Equiv.coe_fn_mk, hiT, ↓reduceIte] at hle
        exact (hmem_toT_iff p hp i (Finset.mem_filter.mpr ⟨hinfo.2.2.2 hiT, hle⟩)).mp hiT
      · intro hiU
        have hiE := hU hiU
        have hiT : i ∈ toT p := (hmem_toT_iff p hp i hiE).mpr hiU
        refine ⟨hiT, ?_⟩
        simp only [restrictInv, Equiv.coe_fn_mk, hiT, ↓reduceIte]
        exact (Finset.mem_filter.mp hiE).2
    have hE2 : edgesOn (S \ toT p) (restrictInv (S \ toT p) p.1 hinfo.1 hinfo.2.2.1) =
        edgesOn S p.1 \ p.2 := by
      ext i
      rw [edgesOn, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sdiff, edgesOn, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hiS, hiT⟩, hle⟩
        have hiST : i ∈ S \ toT p := Finset.mem_sdiff.mpr ⟨hiS, hiT⟩
        simp only [restrictInv, Equiv.coe_fn_mk, hiST, ↓reduceIte] at hle
        have hiE : i ∈ edgesOn S p.1 := Finset.mem_filter.mpr ⟨hiS, hle⟩
        exact ⟨⟨hiS, hle⟩, fun hiU ↦ hiT ((hmem_toT_iff p hp i hiE).mpr hiU)⟩
      · rintro ⟨⟨hiS, hle⟩, hiU⟩
        have hiE : i ∈ edgesOn S p.1 := Finset.mem_filter.mpr ⟨hiS, hle⟩
        have hiT : i ∉ toT p := fun h ↦ hiU ((hmem_toT_iff p hp i hiE).mp h)
        have hiST : i ∈ S \ toT p := Finset.mem_sdiff.mpr ⟨hiS, hiT⟩
        refine ⟨⟨hiS, hiT⟩, ?_⟩
        simp only [restrictInv, Equiv.coe_fn_mk, hiST, ↓reduceIte]
        exact hle
    congr 1
    · rw [hE1]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiT : i ∈ toT p := (hmem_toT_iff p hp i (hU hi)).mpr hi
      simp [restrictInv, hiT]
    · rw [hE2]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_sdiff] at hi
      have hiT : i ∉ toT p := fun h ↦ hi.2 ((hmem_toT_iff p hp i hi.1).mp h)
      have hiS : i ∈ S := (Finset.mem_filter.mp hi.1).1
      simp [restrictInv, hiS, hiT]

lemma lhOn_rank_add {U V : Type} (S : Finset (Fin N))
    (A : U → Matrix (Fin N) (Fin N) R) (B : V → Matrix (Fin N) (Fin N) R) :
    HasBivarRank (2 ^ N) (fun u v ↦ lhOn S (A u + B v)) := by
  classical
  let e : Finset (Fin N) ≃ Fin (2 ^ N) :=
    (Fintype.equivFin (Finset (Fin N))).trans
      (finCongr (by simp))
  refine ⟨fun t u ↦ if e.symm t ⊆ S then lhOn (e.symm t) (A u) else 0,
    fun t v ↦ if e.symm t ⊆ S then lhOn (S \ e.symm t) (B v) else 0, fun u v ↦ ?_⟩
  dsimp only
  rw [lhOn_add S (A u) (B v)]
  have hsum :
      Finset.sum Finset.univ
        (fun t : Fin (2 ^ N) ↦
          (if e.symm t ⊆ S then lhOn (e.symm t) (A u) else 0) *
          (if e.symm t ⊆ S then lhOn (S \ e.symm t) (B v) else 0)) =
      Finset.sum Finset.univ
        (fun T : Finset (Fin N) ↦
          if T ⊆ S then lhOn T (A u) * lhOn (S \ T) (B v) else 0) := by
    rw [Equiv.sum_comp e.symm
      (fun T : Finset (Fin N) ↦
        (if T ⊆ S then lhOn T (A u) else 0) *
        (if T ⊆ S then lhOn (S \ T) (B v) else 0))]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hT : T ⊆ S <;> simp [hT]
  rw [hsum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext T
  simp

lemma lhOn_single_entry_inert (S : Finset (Fin N)) (M : Matrix (Fin N) (Fin N) R)
    (p q : Fin N) (Δ : R) (h : ¬ (p ∈ S ∧ q ∈ S ∧ p ≤ q)) :
    lhOn S (M + Matrix.of (fun r c ↦ if r = p ∧ c = q then Δ else 0)) = lhOn S M := by
  rw [lhOn, lhOn]
  refine Finset.sum_congr rfl fun σ hσ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
  rw [edgesOn, Finset.mem_filter] at hi
  have hne : ¬ (i = p ∧ σ i = q) := by
    rintro ⟨rfl, hq⟩
    exact h ⟨hi.1, hq ▸ invOn_maps_mem hσ hi.1, hq ▸ hi.2⟩
  simp [hne]

lemma lhOn_single_entry_active (S : Finset (Fin N)) (M : Matrix (Fin N) (Fin N) R)
    (p q : Fin N) (Δ : R) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≤ q) :
    lhOn S (M + Matrix.of (fun r c ↦ if r = p ∧ c = q then Δ else 0)) =
      lhOn S M + Δ * lhOn (S \ ({p, q} : Finset (Fin N))) M := by
  classical
  let M' : Matrix (Fin N) (Fin N) R :=
    M + Matrix.of (fun r c ↦ if r = p ∧ c = q then Δ else 0)
  have hM'_ne : ∀ (i j : Fin N), i ≠ p → M' i j = M i j := by
    intro i j hi
    simp [M', hi]
  have hsplit : ∀ (X : Matrix (Fin N) (Fin N) R),
      lhOn S X =
        Finset.sum ((invOn S).filter (fun σ ↦ σ p = q))
          (fun σ ↦ Finset.prod (edgesOn S σ) (fun i ↦ X i (σ i))) +
        Finset.sum ((invOn S).filter (fun σ ↦ σ p ≠ q))
          (fun σ ↦ Finset.prod (edgesOn S σ) (fun i ↦ X i (σ i))) := by
    intro X
    rw [lhOn, ← Finset.sum_filter_add_sum_filter_not (invOn S) (fun σ ↦ σ p = q)]
  rw [hsplit M', hsplit M]
  have hneq_sum :
      Finset.sum ((invOn S).filter (fun σ ↦ σ p ≠ q))
        (fun σ ↦ Finset.prod (edgesOn S σ) (fun i ↦ M' i (σ i))) =
      Finset.sum ((invOn S).filter (fun σ ↦ σ p ≠ q))
        (fun σ ↦ Finset.prod (edgesOn S σ) (fun i ↦ M i (σ i))) := by
    refine Finset.sum_congr rfl fun σ hσ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have hsp : σ p ≠ q := (Finset.mem_filter.mp hσ).2
    have hne : ¬ (i = p ∧ σ i = q) := by
      rintro ⟨rfl, h1⟩
      exact hsp h1
    simp [M', hne]
  have heq_sum :
      Finset.sum ((invOn S).filter (fun σ ↦ σ p = q))
        (fun σ ↦ Finset.prod (edgesOn S σ) (fun i ↦ M' i (σ i))) =
      Finset.sum ((invOn S).filter (fun σ ↦ σ p = q))
        (fun σ ↦ Finset.prod (edgesOn S σ) (fun i ↦ M i (σ i))) +
      Δ * Finset.sum ((invOn S).filter (fun σ ↦ σ p = q))
        (fun σ ↦ Finset.prod ((edgesOn S σ).erase p) (fun i ↦ M i (σ i))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hsp : σ p = q := (Finset.mem_filter.mp hσ).2
    have hpE : p ∈ edgesOn S σ := Finset.mem_filter.mpr ⟨hp, hsp.symm ▸ hpq⟩
    rw [← Finset.mul_prod_erase (edgesOn S σ) (fun i ↦ M' i (σ i)) hpE,
      ← Finset.mul_prod_erase (edgesOn S σ) (fun i ↦ M i (σ i)) hpE]
    have hrest :
        Finset.prod ((edgesOn S σ).erase p) (fun i ↦ M' i (σ i)) =
        Finset.prod ((edgesOn S σ).erase p) (fun i ↦ M i (σ i)) :=
      Finset.prod_congr rfl fun i hi ↦ hM'_ne i (σ i) (Finset.ne_of_mem_erase hi)
    rw [hrest]
    have hMp : M' p (σ p) = M p (σ p) + Δ := by simp [M', hsp]
    rw [hMp, add_mul]
  have hbij :
      Finset.sum ((invOn S).filter (fun σ ↦ σ p = q))
        (fun σ ↦ Finset.prod ((edgesOn S σ).erase p) (fun i ↦ M i (σ i))) =
      lhOn (S \ ({p, q} : Finset (Fin N))) M := by
    rw [lhOn]
    let sw : Equiv.Perm (Fin N) := Equiv.swap p q
    have hsw_sq : sw * sw = 1 := Equiv.swap_mul_self p q
    have hsw_p : sw p = q := Equiv.swap_apply_left p q
    have hsw_q : sw q = p := Equiv.swap_apply_right p q
    have hsw_other : ∀ j, j ≠ p → j ≠ q → sw j = j := fun j h1 h2 ↦
      Equiv.swap_apply_of_ne_of_ne h1 h2
    refine Finset.sum_nbij' (fun σ ↦ sw * σ) (fun τ ↦ sw * τ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨hσS, hsp⟩ := hσ
      have hσf := Finset.mem_filter.mp hσS
      have hsq : σ q = p := by rw [← hsp, inv_apply_apply hσf.2.1 p]
      have hcomm : ∀ j, (sw * σ) j = if j = p ∨ j = q then j else σ j := by
        intro j
        change sw (σ j) = _
        by_cases hj : j = p ∨ j = q
        · rcases hj with rfl | rfl
          · simp [hsp, hsw_q]
          · simp [hsq, hsw_p]
        · push Not at hj
          have h1 : σ j ≠ p := fun h ↦ hj.2 (σ.injective (h.trans hsq.symm))
          have h2 : σ j ≠ q := fun h ↦ hj.1 (σ.injective (h.trans hsp.symm))
          simp [hj.1, hj.2, hsw_other (σ j) h1 h2]
      rw [invOn, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, fun i hi ↦ ?_⟩
      · apply Equiv.Perm.ext
        intro j
        change (sw * σ) ((sw * σ) j) = j
        rw [hcomm j]
        by_cases hj : j = p ∨ j = q
        · simp [hj, hcomm j]
        · push Not at hj
          have h1 : σ j ≠ p := fun h ↦ hj.2 (σ.injective (h.trans hsq.symm))
          have h2 : σ j ≠ q := fun h ↦ hj.1 (σ.injective (h.trans hsp.symm))
          simp only [hj.1, hj.2, or_self, ↓reduceIte, hcomm (σ j), h1, h2]
          exact inv_apply_apply hσf.2.1 j
      · rw [hcomm i]
        by_cases hiPQ : i = p ∨ i = q
        · simp [hiPQ]
        · simp only [hiPQ, ↓reduceIte]
          have hiS : i ∉ S := fun h ↦ hi (Finset.mem_sdiff.mpr ⟨h, by simp [hiPQ]⟩)
          exact hσf.2.2 i hiS
    · intro τ hτ
      have hτf := Finset.mem_filter.mp hτ
      have hτp : τ p = p := hτf.2.2 p (by simp)
      have hτq : τ q = q := hτf.2.2 q (by simp)
      have hcomm : ∀ j, (sw * τ) j = if j = p then q else if j = q then p else τ j := by
        intro j
        change sw (τ j) = _
        by_cases hjp : j = p
        · subst hjp; simp [hτp, hsw_p]
        · by_cases hjq : j = q
          · subst hjq; simp [hjp, hτq, hsw_q]
          · have h1 : τ j ≠ p := fun h ↦ hjp (τ.injective (h.trans hτp.symm))
            have h2 : τ j ≠ q := fun h ↦ hjq (τ.injective (h.trans hτq.symm))
            simp [hjp, hjq, hsw_other (τ j) h1 h2]
      rw [Finset.mem_filter, invOn, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, fun i hi ↦ ?_⟩, ?_⟩
      · apply Equiv.Perm.ext
        intro j
        change (sw * τ) ((sw * τ) j) = j
        rw [hcomm j]
        by_cases hjp : j = p
        · subst hjp
          rcases eq_or_ne j q with rfl | heq
          · simp [hcomm j]
          · simp [Ne.symm heq, hcomm q]
        · by_cases hjq : j = q
          · subst hjq; simp [hjp, hcomm p]
          · have h1 : τ j ≠ p := fun h ↦ hjp (τ.injective (h.trans hτp.symm))
            have h2 : τ j ≠ q := fun h ↦ hjq (τ.injective (h.trans hτq.symm))
            simp only [hjp, hjq, ↓reduceIte, hcomm (τ j), h1, h2]
            exact inv_apply_apply hτf.2.1 j
      · have hip : i ≠ p := fun h ↦ hi (h ▸ hp)
        have hiq : i ≠ q := fun h ↦ hi (h ▸ hq)
        simp [hcomm i, hip, hiq, hτf.2.2 i (fun h ↦ hi (Finset.mem_sdiff.mp h).1)]
      · simp [hcomm p]
    · intro σ _
      rw [← mul_assoc, hsw_sq, one_mul]
    · intro τ _
      rw [← mul_assoc, hsw_sq, one_mul]
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨hσS, hsp⟩ := hσ
      have hσf := Finset.mem_filter.mp hσS
      have hsq : σ q = p := by rw [← hsp, inv_apply_apply hσf.2.1 p]
      have happly : ∀ i, i ≠ p → i ≠ q → (sw * σ) i = σ i := by
        intro i h1 h2
        change sw (σ i) = σ i
        exact hsw_other (σ i)
          (fun h ↦ h2 (σ.injective (h.trans hsq.symm)))
          (fun h ↦ h1 (σ.injective (h.trans hsp.symm)))
      have hedges : (edgesOn S σ).erase p = edgesOn (S \ ({p, q} : Finset (Fin N))) (sw * σ) := by
        ext i
        rw [Finset.mem_erase, edgesOn, Finset.mem_filter, edgesOn, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hip, hiS, hle⟩
          have hiq : i ≠ q := by
            rintro rfl
            rw [hsq] at hle
            exact hip (le_antisymm hpq hle).symm
          refine ⟨⟨hiS, by push Not; exact ⟨hip, hiq⟩⟩, ?_⟩
          rwa [happly i hip hiq]
        · rintro ⟨⟨hiS, hnot⟩, hle⟩
          push Not at hnot
          refine ⟨hnot.1, hiS, ?_⟩
          rwa [happly i hnot.1 hnot.2] at hle
      rw [hedges]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [edgesOn, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at hi
      push Not at hi
      rw [happly i hi.1.2.1 hi.1.2.2]
  rw [hneq_sum, heq_sum, hbij]
  ring

lemma lhOn_coupled_rank {U V : Type} (N mc ρ : Nat)
    (A : U → Matrix (Fin N) (Fin N) R)
    (B : V → Matrix (Fin N) (Fin N) R)
    (pIdx qIdx : Fin mc → Fin N)
    (f : Fin mc → Fin ρ → U → R)
    (g : Fin mc → Fin ρ → V → R)
    (S : Finset (Fin N)) :
    HasBivarRank ((ρ + 1) ^ mc * 2 ^ N) (fun u v ↦
      lhOn S (A u + B v + Matrix.of (fun r c : Fin N ↦
        Finset.sum (Finset.univ : Finset (Fin mc)) (fun t ↦
          if r = pIdx t ∧ c = qIdx t then
            Finset.sum (Finset.univ : Finset (Fin ρ)) (fun rx ↦ f t rx u * g t rx v)
          else (0 : R))))) := by
  induction mc generalizing S with
  | zero =>
    have hzero : ∀ u v,
        (A u + B v + Matrix.of (fun r c : Fin N ↦
          Finset.sum (Finset.univ : Finset (Fin 0)) (fun t ↦
            if r = pIdx t ∧ c = qIdx t then
              Finset.sum (Finset.univ : Finset (Fin ρ)) (fun rx ↦ f t rx u * g t rx v)
            else (0 : R)))) = A u + B v := by
      intro u v
      ext r c
      simp
    simp only [pow_zero, one_mul, hzero]
    exact lhOn_rank_add S A B
  | succ mc ih =>
    let pIdx' : Fin mc → Fin N := fun t ↦ pIdx t.castSucc
    let qIdx' : Fin mc → Fin N := fun t ↦ qIdx t.castSucc
    let f' : Fin mc → Fin ρ → U → R := fun t ↦ f t.castSucc
    let g' : Fin mc → Fin ρ → V → R := fun t ↦ g t.castSucc
    let p : Fin N := pIdx (Fin.last mc)
    let q : Fin N := qIdx (Fin.last mc)
    let M : U → V → Matrix (Fin N) (Fin N) R := fun u v ↦
      A u + B v + Matrix.of (fun r c : Fin N ↦
        Finset.sum (Finset.univ : Finset (Fin mc)) (fun t ↦
          if r = pIdx' t ∧ c = qIdx' t then
            Finset.sum (Finset.univ : Finset (Fin ρ)) (fun rx ↦ f' t rx u * g' t rx v)
          else (0 : R)))
    let Δ : U → V → R := fun u v ↦
      Finset.sum (Finset.univ : Finset (Fin ρ))
        (fun rx ↦ f (Fin.last mc) rx u * g (Fin.last mc) rx v)
    have hmat : ∀ u v,
        A u + B v + Matrix.of (fun r c : Fin N ↦
          Finset.sum (Finset.univ : Finset (Fin (mc + 1))) (fun t ↦
            if r = pIdx t ∧ c = qIdx t then
              Finset.sum (Finset.univ : Finset (Fin ρ)) (fun rx ↦ f t rx u * g t rx v)
            else (0 : R))) =
        M u v + Matrix.of (fun r c : Fin N ↦ if r = p ∧ c = q then Δ u v else 0) := by
      intro u v
      ext r c
      simp only [M, Δ, pIdx', qIdx', f', g', p, q, Matrix.add_apply, Matrix.of_apply,
        Fin.sum_univ_castSucc, add_assoc]
    have hpow : (ρ + 1) ^ (mc + 1) * 2 ^ N = (ρ + 1) * ((ρ + 1) ^ mc * 2 ^ N) := by ring
    by_cases hact : p ∈ S ∧ q ∈ S ∧ p ≤ q
    · obtain ⟨hp, hq, hpq⟩ := hact
      have h0 := ih pIdx' qIdx' f' g' S
      have h1 := ih pIdx' qIdx' f' g' (S \ ({p, q} : Finset (Fin N)))
      have hstep := HasBivarRank.add_fin_sum h0 (fun rx ↦
        HasBivarRank.mul_rank1 (fun u ↦ f (Fin.last mc) rx u) (fun v ↦ g (Fin.last mc) rx v) h1)
      rw [← hpow] at hstep
      obtain ⟨F, G, hFG⟩ := hstep
      refine ⟨F, G, fun u v ↦ ?_⟩
      dsimp only
      rw [hmat u v, lhOn_single_entry_active S (M u v) p q (Δ u v) hp hq hpq]
      have hΔmul : Δ u v * lhOn (S \ ({p, q} : Finset (Fin N))) (M u v) =
          Finset.sum (Finset.univ : Finset (Fin ρ))
            (fun rx ↦ f (Fin.last mc) rx u * g (Fin.last mc) rx v *
              lhOn (S \ ({p, q} : Finset (Fin N))) (M u v)) := by
        simp only [Δ, Finset.sum_mul]
      rw [hΔmul]
      exact hFG u v
    · have h0 := ih pIdx' qIdx' f' g' S
      have hle : (ρ + 1) ^ mc * 2 ^ N ≤ (ρ + 1) ^ (mc + 1) * 2 ^ N := by
        rw [hpow]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos ρ)
      have hmono := HasBivarRank.mono hle h0
      obtain ⟨F, G, hFG⟩ := hmono
      refine ⟨F, G, fun u v ↦ ?_⟩
      dsimp only
      rw [hmat u v, lhOn_single_entry_inert S (M u v) p q (Δ u v) hact]
      exact hFG u v

end LoopHaf

end LoopHafRank

theorem t_8031992369be :
  ∀ (R : Type) [CommRing R] (U V : Type) (N mc ρ : Nat) (A : U → Matrix (Fin N) (Fin N) R) (B : V → Matrix (Fin N) (Fin N) R) (pIdx qIdx : Fin mc → Fin N) (f : Fin mc → Fin ρ → U → R) (g : Fin mc → Fin ρ → V → R), ∃ (F : Fin ((ρ + 1) ^ mc * 2 ^ N) → U → R) (G : Fin ((ρ + 1) ^ mc * 2 ^ N) → V → R), ∀ (u : U) (v : V), Finset.sum (Finset.filter (fun σ : Equiv.Perm (Fin N) ↦ σ * σ = 1) (Finset.univ : Finset (Equiv.Perm (Fin N)))) (fun σ ↦ Finset.prod (Finset.filter (fun i : Fin N ↦ i ≤ σ i) (Finset.univ : Finset (Fin N))) (fun i ↦ (A u + B v + Matrix.of (fun r c : Fin N ↦ Finset.sum (Finset.univ : Finset (Fin mc)) (fun t ↦ if r = pIdx t ∧ c = qIdx t then Finset.sum (Finset.univ : Finset (Fin ρ)) (fun rx ↦ f t rx u * g t rx v) else (0 : R)))) i (σ i))) = Finset.sum (Finset.univ : Finset (Fin ((ρ + 1) ^ mc * 2 ^ N))) (fun t ↦ F t u * G t v) := by
  intro R _ U V N mc ρ A B pIdx qIdx f g
  obtain ⟨F, G, hFG⟩ := LoopHafRank.lhOn_coupled_rank N mc ρ A B pIdx qIdx f g Finset.univ
  refine ⟨F, G, fun u v ↦ ?_⟩
  have hinv : LoopHafRank.invOn (Finset.univ : Finset (Fin N)) =
      Finset.filter (fun σ : Equiv.Perm (Fin N) ↦ σ * σ = 1) Finset.univ := by
    ext σ
    simp [LoopHafRank.invOn]
  have hedges : ∀ σ : Equiv.Perm (Fin N),
      LoopHafRank.edgesOn (Finset.univ : Finset (Fin N)) σ =
      Finset.filter (fun i : Fin N ↦ i ≤ σ i) Finset.univ := by
    intro σ
    rfl
  simpa only [LoopHafRank.lhOn, hinv, hedges] using hFG u v

#print axioms t_8031992369be

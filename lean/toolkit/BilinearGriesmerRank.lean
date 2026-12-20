import Mathlib

/-!
# BilinearGriesmerRank: Exact Griesmer Bound and Zero-Divisor-Free Bilinear Peel-Off over Any Finite Field

Toolkit brick `2la` for Front 50 C (bilinear / `r`-tensor rank lower bounds over finite fields,
related to `pnp` rows `165a1aae939e`, `1b1affee69e2`, `903beaf6f25a`, `6faa6be1b32f`, `506e6a1aa1d9`).

DMP / PDL IM frame:
* COUNT: 1 finite field `F` of cardinality `Q = Fintype.card F ≥ 2`; dimension `M`; rank `R`;
  minimum weight `D ≥ 1`; `M` inductive Griesmer residual steps.
* WHY-LINKS:
  1. `ceil_div_pow_succ`: iterated ceiling division `⌈⌈D / Q⌉ / Q^i⌉ = ⌈D / Q^(i+1)⌉` in `ℕ`.
  2. `griesmer_step`: projecting a linear encoder `F^(M+1) → F^R` off the support `S` of a
     minimum-weight nonzero codeword yields a linear encoder `F^M → F^(R - |S|)` of minimum
     weight `≥ ⌈|S| / Q⌉` by double-counting `u + a • v₀` over `a : F`.
  3. `griesmer_bound`: induction on `M` gives `∑ i ∈ Finset.range M, ⌈D / Q^i⌉ ≤ R`.
  4. `bilinear_peel_off_min_weight`: fixing any nonzero `x : Fin M → F` in a zero-divisor-free
     bilinear multiplication `mul : (Fin 2 → Fin M → F) → (Fin M → F)` of rank `R` makes the
     second-factor evaluation restricted to `supp(enc x)` injective, hence `M ≤ wt(enc x)`.
  5. `bilinear_griesmer_rank_bound`: combining (3) and (4) gives
     `∑ i ∈ Finset.range M, (M + Q ^ i - 1) / Q ^ i ≤ R` for every `1 ≤ M`.
* TICKS: finite induction on `M`; double-counting over `F`; `Module.finrank` injectivity.
* BREAK: `tight_M1_Q2` shows `M = 1, Q = 2` meets `R = 1` tightly (no slack above 1 at `M = 1`);
  `griesmer_M2_Q2_D2` evaluates the bound to `3` at `M = 2, Q = 2, D = 2`, ruling out `R = 2`.

Proves no open hub row by itself; provides the reusable exact Griesmer and bilinear peel-off
foundation in `lean/toolkit/`. Created with AI assistance.
-/

namespace BilinearGriesmerRank

/-- Hamming weight of a vector `v : Fin R → F`. -/
def hammingWeight {F : Type*} [Zero F] [DecidableEq F] {R : ℕ} (v : Fin R → F) : ℕ :=
  (Finset.univ.filter (fun l : Fin R => v l ≠ 0)).card

/-- Ceiling division in `ℕ`: `⌈a / b⌉ = (a + b - 1) / b` for `1 ≤ a` and `1 ≤ b`. -/
lemma ceil_div_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ (a + b - 1) / b := by
  rw [Nat.le_div_iff_mul_le hb]
  omega

/-- Iterated ceiling division identity: `⌈⌈D / Q⌉ / P⌉ = ⌈D / (Q * P)⌉` for `D, Q, P ≥ 1`. -/
lemma ceil_div_mul {D Q P : ℕ} (hD : 1 ≤ D) (hQ : 1 ≤ Q) (hP : 1 ≤ P) :
    ((D + Q - 1) / Q + P - 1) / P = (D + Q * P - 1) / (Q * P) := by
  have hQP : 0 < Q * P := Nat.mul_pos hQ hP
  have h1 : (D + Q - 1) / Q = (D - 1) / Q + 1 := by
    have : D + Q - 1 = (D - 1) + Q := by omega
    rw [this, Nat.add_div_right _ hQ]
  have h2 : ((D - 1) / Q + 1 + P - 1) / P = ((D - 1) / Q) / P + 1 := by
    have : (D - 1) / Q + 1 + P - 1 = (D - 1) / Q + P := by
      rw [Nat.add_assoc, Nat.add_sub_assoc (by omega : 1 ≤ 1 + P)]
      have hP1 : 1 + P - 1 = P := by omega
      rw [hP1]
    rw [this, Nat.add_div_right _ hP]
  have h3 : (D + Q * P - 1) / (Q * P) = (D - 1) / (Q * P) + 1 := by
    have : D + Q * P - 1 = (D - 1) + Q * P := by omega
    rw [this, Nat.add_div_right _ hQP]
  rw [h1, h2, h3, Nat.div_div_eq_div_mul]

/-- Exact Griesmer (1960) length lower bound for any `F`-linear encoder `(Fin M → F) → (Fin R → F)`
over a finite field `F` with minimum Hamming weight at least `D ≥ 1`. -/
theorem griesmer_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∀ (M R D : ℕ), 1 ≤ D →
      ∀ (enc : (Fin M → F) → (Fin R → F)),
        (∀ u v, enc (fun i => u i + v i) = fun l => enc u l + enc v l) →
        (∀ (a : F) u, enc (fun i => a * u i) = fun l => a * enc u l) →
        (∀ v : Fin M → F, (∃ i, v i ≠ 0) → D ≤ hammingWeight (enc v)) →
        Finset.sum (Finset.range M)
          (fun i => (D + (Fintype.card F) ^ i - 1) / (Fintype.card F) ^ i) ≤ R := by
  intro M
  induction M with
  | zero =>
    intro R D _ _ _ _ _
    simp
  | succ M ih =>
    intro R D hD enc hadd hsmul hmin
    let Q := Fintype.card F
    have hQ_ge2 : 2 ≤ Q := Fintype.one_lt_card
    have hQ_pos : 1 ≤ Q := by omega
    -- Pick a nonzero vector v₀ minimizing hammingWeight (enc v)
    have hne : (Finset.univ.filter (fun v : Fin (M + 1) → F => ∃ i, v i ≠ 0)).Nonempty := by
      refine ⟨fun _ => (1 : F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, one_ne_zero⟩⟩⟩
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      Finset.exists_min_image _ (fun v => hammingWeight (enc v)) hne
    have hv₀_nz : ∃ i, v₀ i ≠ 0 := (Finset.mem_filter.mp hv₀_mem).2
    obtain ⟨i₀, hi₀⟩ := hv₀_nz
    let S : Finset (Fin R) := Finset.univ.filter (fun l => enc v₀ l ≠ 0)
    let d : ℕ := S.card
    have hd_eq : d = hammingWeight (enc v₀) := rfl
    have hD_le_d : D ≤ d := hmin v₀ ⟨i₀, hi₀⟩
    have hd_le_R : d ≤ R := by
      calc d = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_le_univ S
        _ = R := Fintype.card_fin R
    -- Build the residual encoder on Fin M → F to Fin (R - d) → F
    let Sc : Finset (Fin R) := Sᶜ
    have hSc_card : Sc.card = R - d := by
      rw [Finset.card_compl, Fintype.card_fin]
    let eSc : Fin (R - d) ≃ { l : Fin R // l ∈ Sc } :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc_card])).symm
    let embed : (Fin M → F) → (Fin (M + 1) → F) := fun u => Fin.insertNth i₀ 0 u
    let enc' : (Fin M → F) → (Fin (R - d) → F) := fun u j => enc (embed u) (eSc j).1
    have hembed_add : ∀ u v : Fin M → F,
        embed (fun i => u i + v i) = fun i => embed u i + embed v i := by
      intro u v
      ext k
      refine Fin.succAboveCases i₀ ?_ ?_ k
      · simp [embed]
      · intro j; simp [embed]
    have hembed_smul : ∀ (a : F) (u : Fin M → F),
        embed (fun i => a * u i) = fun i => a * embed u i := by
      intro a u
      ext k
      refine Fin.succAboveCases i₀ ?_ ?_ k
      · simp [embed]
      · intro j; simp [embed]
    have hadd' : ∀ u v, enc' (fun i => u i + v i) = fun j => enc' u j + enc' v j := by
      intro u v
      ext j
      simp only [enc', hembed_add, hadd]
    have hsmul' : ∀ (a : F) u, enc' (fun i => a * u i) = fun j => a * enc' u j := by
      intro a u
      ext j
      simp only [enc', hembed_smul, hsmul]
    -- Minimum weight of enc' is at least D' = (D + Q - 1) / Q
    let D' : ℕ := (D + Q - 1) / Q
    have hD'_pos : 1 ≤ D' := ceil_div_pos hD hQ_pos
    have hmin' : ∀ u : Fin M → F, (∃ i, u i ≠ 0) → D' ≤ hammingWeight (enc' u) := by
      intro u hu
      let w_out := (Sc.filter (fun l => enc (embed u) l ≠ 0)).card
      have hw_eq : hammingWeight (enc' u) = w_out := by
        unfold hammingWeight
        refine Finset.card_bij (fun j _ => (eSc j).1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨(eSc j).2, hj⟩
        · intro j₁ _ j₂ _ h
          exact eSc.injective (Subtype.ext h)
        · intro l hl
          simp only [Finset.mem_filter] at hl
          refine ⟨eSc.symm ⟨l, hl.1⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, enc', Equiv.apply_symm_apply]
          exact hl.2
      rw [hw_eq]
      -- Double-count weight of enc (embed u + a • v₀) over all a : F
      have hsum_ge : Q * d ≤ ∑ a : F, hammingWeight (enc (fun k => embed u k + a * v₀ k)) := by
        calc Q * d = ∑ _a : F, d := by simp [Q]
          _ ≤ ∑ a : F, hammingWeight (enc (fun k => embed u k + a * v₀ k)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hnz : ∃ k, embed u k + a * v₀ k ≠ 0 := by
              by_cases ha : a = 0
              · obtain ⟨j, hj⟩ := hu
                refine ⟨i₀.succAbove j, ?_⟩
                simp [embed, ha, hj]
              · refine ⟨i₀, ?_⟩
                simp [embed, mul_ne_zero ha hi₀]
            exact hv₀_min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      have hsplit : ∀ a : F,
          hammingWeight (enc (fun k => embed u k + a * v₀ k)) =
            w_out + (S.filter (fun l => enc (embed u) l + a * enc v₀ l ≠ 0)).card := by
        intro a
        have heq_vec : enc (fun k => embed u k + a * v₀ k) =
            fun l => enc (embed u) l + a * enc v₀ l := by
          rw [hadd, hsmul]
        rw [heq_vec]
        unfold hammingWeight
        have hpart :
            (Finset.univ.filter (fun l : Fin R => enc (embed u) l + a * enc v₀ l ≠ 0)).card =
              (Sc.filter (fun l : Fin R => enc (embed u) l + a * enc v₀ l ≠ 0)).card +
              (S.filter (fun l : Fin R => enc (embed u) l + a * enc v₀ l ≠ 0)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext l
            simp [Sc]
            tauto
          · exact Finset.disjoint_filter_filter (disjoint_compl_left (a := S))
        rw [hpart]
        congr 1
        refine congrArg Finset.card (Finset.filter_congr fun l hl => ?_)
        have h0 : enc v₀ l = 0 := by
          have : l ∉ S := Finset.mem_compl.mp hl
          simpa [S] using this
        simp [h0]
      have hsum_in :
          (∑ a : F, (S.filter (fun l => enc (embed u) l + a * enc v₀ l ≠ 0)).card) =
            (Q - 1) * d := by
        have hswap :
            (∑ a : F, (S.filter (fun l => enc (embed u) l + a * enc v₀ l ≠ 0)).card) =
              ∑ l ∈ S, (Finset.univ.filter (fun a : F => enc (embed u) l + a * enc v₀ l ≠ 0)).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        rw [hswap]
        have heach : ∀ l ∈ S,
            (Finset.univ.filter (fun a : F => enc (embed u) l + a * enc v₀ l ≠ 0)).card = Q - 1 := by
          intro l hl
          have hvl : enc v₀ l ≠ 0 := (Finset.mem_filter.mp hl).2
          let a₀ : F := -(enc (embed u) l) / enc v₀ l
          have hfilt :
              Finset.univ.filter (fun a : F => enc (embed u) l + a * enc v₀ l ≠ 0) =
                Finset.univ.erase a₀ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            constructor
            · intro hne_a heq_a
              apply hne_a
              rw [heq_a]
              simp [a₀, div_mul_cancel₀ _ hvl]
            · intro hne_a heq_0
              apply hne_a
              have : a * enc v₀ l = -(enc (embed u) l) := eq_neg_of_add_eq_zero_right heq_0
              dsimp only [a₀]
              rw [← this, mul_div_cancel_right₀ _ hvl]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
      have htotal : Q * d ≤ Q * w_out + (Q - 1) * d := by
        calc Q * d ≤ ∑ a : F, hammingWeight (enc (fun k => embed u k + a * v₀ k)) := hsum_ge
          _ = ∑ a : F, (w_out + (S.filter (fun l => enc (embed u) l + a * enc v₀ l ≠ 0)).card) := by
                exact Finset.sum_congr rfl fun a _ => hsplit a
          _ = (∑ _a : F, w_out) +
                ∑ a : F, (S.filter (fun l => enc (embed u) l + a * enc v₀ l ≠ 0)).card := by
                rw [Finset.sum_add_distrib]
          _ = Q * w_out + (Q - 1) * d := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_in]
      have hd_le_Qw : d ≤ Q * w_out := by
        have hQd : (Q - 1) * d + d = Q * d := by
          calc (Q - 1) * d + d = (Q - 1 + 1) * d := by ring
            _ = Q * d := by rw [Nat.sub_add_cancel hQ_pos]
        omega
      have hD_le_Qw : D ≤ Q * w_out := le_trans hD_le_d hd_le_Qw
      show (D + Q - 1) / Q ≤ w_out
      rw [Nat.div_le_iff_le_mul_add_pred hQ_pos]
      omega
    -- Apply induction hypothesis to enc'
    have hih := ih (R - d) D' hD'_pos enc' hadd' hsmul' hmin'
    -- Rewrite Finset.range (M + 1) sum
    rw [Finset.sum_range_succ']
    have h0 : (D + Q ^ 0 - 1) / Q ^ 0 = D := by simp
    have hshift :
        Finset.sum (Finset.range M) (fun i => (D + Q ^ (i + 1) - 1) / Q ^ (i + 1)) =
          Finset.sum (Finset.range M) (fun i => (D' + Q ^ i - 1) / Q ^ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hQi : 1 ≤ Q ^ i := Nat.one_le_pow i Q hQ_pos
      have hpow : Q ^ (i + 1) = Q * Q ^ i := by rw [pow_succ']
      rw [hpow, ← ceil_div_mul hD hQ_pos hQi]
    change (Finset.sum (Finset.range M) (fun i => (D + Q ^ (i + 1) - 1) / Q ^ (i + 1))) +
        (D + Q ^ 0 - 1) / Q ^ 0 ≤ R
    change Finset.sum (Finset.range M) (fun i => (D' + Q ^ i - 1) / Q ^ i) ≤ R - d at hih
    rw [h0, hshift]
    omega

/-- Zero-divisor-free bilinear peel-off: for any rank-`R` bilinear decomposition of a
zero-divisor-free map `(Fin 2 → Fin M → F) → (Fin M → F)`, the first-factor linear encoder
`enc x l = ∑ i, A 0 l i * x i` has minimum Hamming weight at least `M`. -/
theorem bilinear_peel_off_min_weight (F : Type*) [Field F] [DecidableEq F]
    (M R : ℕ) (mul : (Fin 2 → Fin M → F) → (Fin M → F))
    (hzdf : ∀ x : Fin 2 → Fin M → F,
      (∀ j : Fin 2, ∃ i : Fin M, x j i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0)
    (A : Fin 2 → Fin R → Fin M → F) (C : Fin R → Fin M → F)
    (hcomp : ∀ (x : Fin 2 → Fin M → F) (o : Fin M),
      Finset.sum Finset.univ (fun l : Fin R =>
        (Finset.prod Finset.univ (fun j : Fin 2 =>
          Finset.sum Finset.univ (fun i : Fin M => A j l i * x j i))) * C l o) = mul x o) :
    ∀ x : Fin M → F, (∃ i, x i ≠ 0) →
      M ≤ hammingWeight (fun l : Fin R => ∑ i : Fin M, A 0 l i * x i) := by
  intro x hx
  let S : Finset (Fin R) := Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A 0 l i * x i) ≠ 0)
  change M ≤ S.card
  let L : (Fin M → F) →ₗ[F] (S → F) :=
    { toFun := fun y l => ∑ i : Fin M, A 1 l.1 i * y i
      map_add' := fun y₁ y₂ => by
        ext l
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        ext l
        simp [Finset.mul_sum, mul_left_comm] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hy_nz
    have hy_ex : ∃ i, y i ≠ 0 := by
      by_contra h
      push Not at h
      exact hy_nz (funext h)
    let xy : Fin 2 → Fin M → F := ![x, y]
    have hxy_nz : ∀ j : Fin 2, ∃ i : Fin M, xy j i ≠ 0 := by
      intro j
      fin_cases j
      · exact hx
      · exact hy_ex
    obtain ⟨o, ho⟩ := hzdf xy hxy_nz
    apply ho
    rw [← hcomp xy o]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Fin.prod_univ_two]
    by_cases hl : l ∈ S
    · have hyl : ∑ i : Fin M, A 1 l i * y i = 0 := congrFun hy ⟨l, hl⟩
      simp [xy, hyl]
    · have hxl : ∑ i : Fin M, A 0 l i * x i = 0 := by
        simpa [S] using hl
      simp [xy, hxl]
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_coe] using hfin

/-- Combined bilinear Griesmer rank lower bound: over any finite field `F` of size `Q`,
every zero-divisor-free bilinear multiplication `F^M × F^M → F^M` (`1 ≤ M`) of rank `R`
satisfies `∑ i ∈ Finset.range M, ⌈M / Q^i⌉ ≤ R`. -/
theorem bilinear_griesmer_rank_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (M R : ℕ) (hM : 1 ≤ M)
    (mul : (Fin 2 → Fin M → F) → (Fin M → F))
    (hzdf : ∀ x : Fin 2 → Fin M → F,
      (∀ j : Fin 2, ∃ i : Fin M, x j i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0)
    (A : Fin 2 → Fin R → Fin M → F) (C : Fin R → Fin M → F)
    (hcomp : ∀ (x : Fin 2 → Fin M → F) (o : Fin M),
      Finset.sum Finset.univ (fun l : Fin R =>
        (Finset.prod Finset.univ (fun j : Fin 2 =>
          Finset.sum Finset.univ (fun i : Fin M => A j l i * x j i))) * C l o) = mul x o) :
    Finset.sum (Finset.range M)
      (fun i => (M + (Fintype.card F) ^ i - 1) / (Fintype.card F) ^ i) ≤ R := by
  let enc : (Fin M → F) → (Fin R → F) := fun x l => ∑ i : Fin M, A 0 l i * x i
  refine griesmer_bound F M R M hM enc ?_ ?_ (bilinear_peel_off_min_weight F M R mul hzdf A C hcomp)
  · intro u v
    ext l
    simp [enc, mul_add, Finset.sum_add_distrib]
  · intro a u
    ext l
    simp [enc, Finset.mul_sum, mul_left_comm]

/-- Break / tightness witness 1: at `M = 1, Q = 2`, the Griesmer sum is `1`, met tightly by `R = 1`. -/
theorem tight_M1_Q2 :
    Finset.sum (Finset.range 1) (fun i => (1 + 2 ^ i - 1) / 2 ^ i) = 1 := by
  decide

/-- Break / sharpness witness 2: at `M = 2, Q = 2, D = 2`, the Griesmer sum is `3`,
strictly ruling out `R = 2` for any zero-divisor-free bilinear multiplication on `(ZMod 2)^2`. -/
theorem griesmer_M2_Q2_D2 :
    Finset.sum (Finset.range 2) (fun i => (2 + 2 ^ i - 1) / 2 ^ i) = 3 := by
  decide

end BilinearGriesmerRank

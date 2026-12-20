import Mathlib

/-!
# Brick 2lm: M-Convex Deleted-Optimum Rim Criterion (`MConvexDeletedOptimumRim.lean`)

- **DMP / PDL IM Frame (verbose IM; kbl `docs/HOWTO-VERBOSE-IM.md`):**
  - **COUNT:** 2 theorems: `mconvex_deleted_optimum_rim` (exact statement of hub `pnp` 60p `t0` L2 row `e3882e8028f7`, `W20_L2_POLY`, parent `354a6f4a167a`) and `mconvex_rim_needs_exchange` (break test showing `exchangeJd` is essential).
  - **WHY-LINKS:** Let `rootJd` be a global minimizer of an M-convex function `feeJd` on `domJd` that is subsequently deleted (`blockedJd rootJd`). For any surviving site `x ≠ rootJd`, some coordinate differs from `rootJd`; M-convex exchange (`exchangeJd`) between `x` and `rootJd` yields an inward unit transfer `stepJd x i j` in `domJd` with `feeJd (stepJd x i j) ≤ feeJd x` (since `feeJd rootJd ≤ feeJd (stepJd rootJd j i)`). Each inward step strictly decreases the L1 distance `∑ k, (x k - rootJd k).natAbs` by 2, so strong induction on L1 distance reduces global optimality on `openSiteJd` to optimality on `rimJd`.
  - **TICKS:** Strong induction on `D(x) = ∑ k : Fin sizeJd, (x k - rootJd k).natAbs`; each non-rim inward step strictly decreases `D` by 2.
  - **BREAK:** Without `exchangeJd`, a surviving site `x ≠ rootJd` can have no inward parent step at all, making `rimJd` vacuously false everywhere so `testJd` holds while `bestJd` fails. Proved concretely at `sizeJd = 1` in `mconvex_rim_needs_exchange`.
-/

/-- Exact statement of hub `pnp` 60p `t0` L2 row `e3882e8028f7` (`W20_L2_POLY`, `defs: none`):
under M-convex exchange, certifying optimality of a surviving site `pickJd` after deleting a
region containing a global minimizer `rootJd` is equivalent to checking only rim sites whose
nonincreasing inward moves all land in the deleted region. -/
theorem mconvex_deleted_optimum_rim :
  ∀ sizeJd : Nat,
    let IJd := Fin sizeJd
    let XJd := IJd → Int
    let SJd := XJd → Prop
    let FJd := XJd → Int
    let stepJd (xJd : XJd) (iJd jJd : IJd) : XJd := fun kJd => if kJd = iJd then xJd kJd - 1 else if kJd = jJd then xJd kJd + 1 else xJd kJd
    ∀ (domJd blockedJd : SJd) (feeJd : FJd) (rootJd pickJd : XJd),
      let swapJd (xJd yJd : XJd) (iJd jJd : IJd) :=
        domJd (stepJd xJd iJd jJd) ∧ domJd (stepJd yJd jJd iJd) ∧
        feeJd (stepJd xJd iJd jJd) + feeJd (stepJd yJd jJd iJd) ≤ feeJd xJd + feeJd yJd
      let exchangeJd := ∀ xJd yJd, domJd xJd → domJd yJd → ∀ iJd, yJd iJd < xJd iJd → ∃ jJd, xJd jJd < yJd jJd ∧ swapJd xJd yJd iJd jJd
      let openSiteJd (xJd : XJd) := domJd xJd ∧ ¬ blockedJd xJd
      let parentJd (xJd : XJd) (iJd jJd : IJd) := rootJd iJd < xJd iJd ∧ xJd jJd < rootJd jJd ∧
        domJd (stepJd xJd iJd jJd) ∧ feeJd (stepJd xJd iJd jJd) ≤ feeJd xJd
      let rimJd (xJd : XJd) := ∃ iJd jJd, parentJd xJd iJd jJd ∧ ∀ aJd bJd, parentJd xJd aJd bJd → blockedJd (stepJd xJd aJd bJd)
      let bestJd := ∀ xJd, openSiteJd xJd → feeJd pickJd ≤ feeJd xJd
      let testJd := ∀ xJd, openSiteJd xJd → rimJd xJd → feeJd pickJd ≤ feeJd xJd
      domJd rootJd → blockedJd rootJd → (∀ yJd, domJd yJd → feeJd rootJd ≤ feeJd yJd) →
      openSiteJd pickJd → exchangeJd → (bestJd ↔ testJd) := by
  intro sizeJd IJd XJd SJd FJd stepJd domJd blockedJd feeJd rootJd pickJd
    swapJd exchangeJd openSiteJd parentJd rimJd bestJd testJd
    hdomRoot hblkRoot hminRoot _hopenPick hexch
  constructor
  · intro hbest x hx _
    exact hbest x hx
  · intro htest
    let dist : XJd → Nat := fun x => ∑ k : IJd, (x k - rootJd k).natAbs
    have hmain : ∀ d : Nat, ∀ x : XJd, dist x = d → openSiteJd x → feeJd pickJd ≤ feeJd x := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro x hdx hx
        have hne : x ≠ rootJd := by
          intro heq
          exact hx.2 (heq ▸ hblkRoot)
        have hparent : ∃ i j : IJd, parentJd x i j := by
          have hexk : ∃ k : IJd, x k ≠ rootJd k := by
            by_contra hall
            push Not at hall
            exact hne (funext hall)
          rcases hexk with ⟨k, hk⟩
          rcases lt_or_gt_of_ne hk with hlt | hgt
          · rcases hexch rootJd x hdomRoot hx.1 k hlt with ⟨i, hi, hdomR, hdomX, hfee⟩
            have hrm := hminRoot (stepJd rootJd k i) hdomR
            exact ⟨i, k, hi, hlt, hdomX, by omega⟩
          · rcases hexch x rootJd hx.1 hdomRoot k hgt with ⟨j, hj, hdomX, hdomR, hfee⟩
            have hrm := hminRoot (stepJd rootJd j k) hdomR
            exact ⟨k, j, hgt, hj, hdomX, by omega⟩
        by_cases hallblk : ∀ a b : IJd, parentJd x a b → blockedJd (stepJd x a b)
        · rcases hparent with ⟨i, j, hij⟩
          exact htest x hx ⟨i, j, hij, hallblk⟩
        · push Not at hallblk
          rcases hallblk with ⟨a, b, hab, hnotblk⟩
          rcases hab with ⟨ha, hb, hdomStep, hfeeStep⟩
          have hab_ne : a ≠ b := by
            intro heq
            subst heq
            omega
          let x' := stepJd x a b
          have hopen' : openSiteJd x' := ⟨hdomStep, hnotblk⟩
          have hdist_lt : dist x' < dist x := by
            change (∑ k : IJd, (x' k - rootJd k).natAbs) < ∑ k : IJd, (x k - rootJd k).natAbs
            apply Finset.sum_lt_sum
            · intro k _
              by_cases hka : k = a
              · subst hka
                have hval : x' k = x k - 1 := by simp [x', stepJd]
                rw [hval]
                omega
              · by_cases hkb : k = b
                · subst hkb
                  have hval : x' k = x k + 1 := by simp [x', stepJd, hab_ne.symm]
                  rw [hval]
                  omega
                · have hval : x' k = x k := by simp [x', stepJd, hka, hkb]
                  rw [hval]
            · refine ⟨a, Finset.mem_univ a, ?_⟩
              have hval : x' a = x a - 1 := by simp [x', stepJd]
              rw [hval]
              omega
          have hpick' : feeJd pickJd ≤ feeJd x' := ih (dist x') (hdx ▸ hdist_lt) x' rfl hopen'
          exact le_trans hpick' hfeeStep
    intro x hx
    exact hmain (dist x) x rfl hx

/-- Break test: dropping `exchangeJd` breaks the rim criterion even at `sizeJd = 1`.
With `root = 0`, `pick = 2` (fee 2), and an open site `x = 1` (fee 1), no two distinct
coordinates exist to form a parent move, so `rimJd` is empty, `testJd` holds vacuously,
yet `bestJd` fails (`fee pick = 2 > 1 = fee x`). -/
theorem mconvex_rim_needs_exchange :
    let IJd := Fin 1
    let XJd := IJd → Int
    let domJd : XJd → Prop := fun _ => True
    let blockedJd : XJd → Prop := fun x => x 0 = 0
    let feeJd : XJd → Int := fun x => (x 0).natAbs
    let rootJd : XJd := fun _ => 0
    let pickJd : XJd := fun _ => 2
    let stepJd (xJd : XJd) (iJd jJd : IJd) : XJd :=
      fun kJd => if kJd = iJd then xJd kJd - 1 else if kJd = jJd then xJd kJd + 1 else xJd kJd
    let openSiteJd (xJd : XJd) := domJd xJd ∧ ¬ blockedJd xJd
    let parentJd (xJd : XJd) (iJd jJd : IJd) := rootJd iJd < xJd iJd ∧ xJd jJd < rootJd jJd ∧
      domJd (stepJd xJd iJd jJd) ∧ feeJd (stepJd xJd iJd jJd) ≤ feeJd xJd
    let rimJd (xJd : XJd) := ∃ iJd jJd, parentJd xJd iJd jJd ∧
      ∀ aJd bJd, parentJd xJd aJd bJd → blockedJd (stepJd xJd aJd bJd)
    domJd rootJd ∧ blockedJd rootJd ∧ (∀ yJd, domJd yJd → feeJd rootJd ≤ feeJd yJd) ∧
    openSiteJd pickJd ∧
    (∀ xJd, openSiteJd xJd → rimJd xJd → feeJd pickJd ≤ feeJd xJd) ∧
    ¬ (∀ xJd, openSiteJd xJd → feeJd pickJd ≤ feeJd xJd) := by
  refine ⟨trivial, rfl, ?_, ⟨trivial, by decide⟩, ?_, ?_⟩
  · intro y _
    exact Int.natCast_nonneg _
  · intro x _ ⟨i, j, ⟨hi, hj, _, _⟩, _⟩
    have hij : i = j := Subsingleton.elim i j
    subst hij
    omega
  · intro hbest
    have h := hbest (fun _ => 1) ⟨trivial, by decide⟩
    norm_num at h

#print axioms mconvex_deleted_optimum_rim
#print axioms mconvex_rim_needs_exchange

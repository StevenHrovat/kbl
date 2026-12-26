import Mathlib

/-!
# Brick 2mf: Karp Vertex Cover ↔ Feedback Arc Set gadget correctness (general `n`)

Need evidence [R]: pnp hub library row under parent `a2fdb6436003`:
- `7e232e7f7fda` (prove open L2 t0 30p, owner library): Vertex Cover to Feedback Arc Set (Karp 1972)

Quoted formal statement (data only; theorem statement unchanged):
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop) (S : Finset (Fin n)), (∀ u v, adj u v → adj v u) →
    ((∀ x : Fin n × Bool, ¬ Relation.TransGen (fun a b : Fin n × Bool =>
      (a.1 = b.1 ∧ a.2 = false ∧ b.2 = true ∧ a.1 ∉ S) ∨
      (a.2 = true ∧ b.2 = false ∧ adj a.1 b.1)) x x) ↔
    (∀ u v, adj u v → u ∈ S ∨ v ∈ S))

DMP / PDL IM frame (verbose IM):
- SAY: Splitting each vertex `v` into an internal arc `(v, false) → (v, true)` and each
  undirected edge `u–v` into cross-arcs `(u, true) → (v, false)` and `(v, true) → (u, false)`
  yields a digraph whose internal arcs deleted at `S` leave an acyclic digraph iff `S` is a
  vertex cover of `adj`.
- COUNT: 4-level DAG rank `fasRank : Fin n × Bool → ℕ` in `{0, 1, 2, 3}`:
  `(v ∈ S, true) ↦ 3`, `(v ∉ S, false) ↦ 2`, `(v ∉ S, true) ↦ 1`, `(v ∈ S, false) ↦ 0`.
- WHY-LINKS:
  1. [phase 0, 1.0] Forward (`acyclic → vertex cover`): if `adj u v` with `u ∉ S` and `v ∉ S`,
     symmetry gives `adj v u`, forming the 4-cycle
     `(u, false) → (u, true) → (v, false) → (v, true) → (u, false)`, contradicting acyclicity.
  2. [phase 0, 1.0] Converse (`vertex cover → acyclic`): under the vertex-cover hypothesis,
     every gadget step `fasRel adj S a b` strictly decreases `fasRank S` (`fasRank S b < fasRank S a`).
     By induction on `Relation.TransGen`, every non-empty directed path strictly decreases
     `fasRank S`, so no self-loop `TransGen (fasRel adj S) x x` exists.
- TICKS: `fasRel`, `fasRank`, `fasRank_lt_of_step`, `fasRank_lt_of_transGen`,
  `acyclic_of_vertexCover`, `vertexCover_of_acyclic`, `acyclic_iff_vertexCover`,
  `break_symmetry_needed`.
- BREAK: Symmetry of `adj` is strictly required for the forward direction: on `Fin 2` with
  directed edge `0 → 1` only and `S = ∅`, the gadget digraph is a 4-vertex path
  `(0, false) → (0, true) → (1, false) → (1, true)` (acyclic), yet `∅` is not a vertex cover.
- Source: R. M. Karp (1972), "Reducibility among combinatorial problems", in Complexity of
  Computer Computations (Miller/Thatcher), Plenum, pp. 85–103. Mathlib only; no hub imports.
  Created with AI assistance.
-/

namespace KBL.KarpVertexCoverFAS

/-- Directed edge relation of Karp's Vertex Cover → Feedback Arc Set gadget after deleting
internal arcs at `S`. -/
def fasRel {n : ℕ} (adj : Fin n → Fin n → Prop) (S : Finset (Fin n))
    (a b : Fin n × Bool) : Prop :=
  (a.1 = b.1 ∧ a.2 = false ∧ b.2 = true ∧ a.1 ∉ S) ∨
  (a.2 = true ∧ b.2 = false ∧ adj a.1 b.1)

/-- 4-level topological rank witnessing acyclicity when `S` is a vertex cover:
`(v ∈ S, true) ↦ 3`, `(v ∉ S, false) ↦ 2`, `(v ∉ S, true) ↦ 1`, `(v ∈ S, false) ↦ 0`. -/
def fasRank {n : ℕ} (S : Finset (Fin n)) (x : Fin n × Bool) : ℕ :=
  if x.1 ∈ S then (if x.2 then 3 else 0) else (if x.2 then 1 else 2)

/-- Every single gadget step strictly decreases `fasRank S` when `S` is a vertex cover. -/
theorem fasRank_lt_of_step {n : ℕ} {adj : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (hvc : ∀ u v, adj u v → u ∈ S ∨ v ∈ S) {a b : Fin n × Bool}
    (h : fasRel adj S a b) : fasRank S b < fasRank S a := by
  rcases h with ⟨h1, ha2, hb2, haS⟩ | ⟨ha2, hb2, hadj⟩
  · have hbS : b.1 ∉ S := h1 ▸ haS
    simp [fasRank, haS, hbS, ha2, hb2]
  · by_cases haS : a.1 ∈ S
    · by_cases hbS : b.1 ∈ S <;> simp [fasRank, haS, hbS, ha2, hb2]
    · have hbS : b.1 ∈ S := (hvc a.1 b.1 hadj).resolve_left haS
      simp [fasRank, haS, hbS, ha2, hb2]

/-- Every non-empty directed path in `fasRel adj S` strictly decreases `fasRank S`. -/
theorem fasRank_lt_of_transGen {n : ℕ} {adj : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (hvc : ∀ u v, adj u v → u ∈ S ∨ v ∈ S) {a b : Fin n × Bool}
    (h : Relation.TransGen (fasRel adj S) a b) : fasRank S b < fasRank S a := by
  induction h with
  | single hab => exact fasRank_lt_of_step hvc hab
  | tail _ hbc ih => exact lt_trans (fasRank_lt_of_step hvc hbc) ih

/-- Converse direction: if `S` covers every edge, the gadget digraph has no directed cycle. -/
theorem acyclic_of_vertexCover {n : ℕ} {adj : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (hvc : ∀ u v, adj u v → u ∈ S ∨ v ∈ S) :
    ∀ x : Fin n × Bool, ¬ Relation.TransGen (fasRel adj S) x x := by
  intro x hxx
  exact Nat.lt_irrefl _ (fasRank_lt_of_transGen hvc hxx)

/-- Forward direction: for symmetric `adj`, acyclicity forces `S` to cover every edge. -/
theorem vertexCover_of_acyclic {n : ℕ} {adj : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (hsym : ∀ u v, adj u v → adj v u)
    (hacyc : ∀ x : Fin n × Bool, ¬ Relation.TransGen (fasRel adj S) x x) :
    ∀ u v, adj u v → u ∈ S ∨ v ∈ S := by
  intro u v huv
  by_contra h
  have hu : u ∉ S := fun hu => h (Or.inl hu)
  have hv : v ∉ S := fun hv => h (Or.inr hv)
  have h1 : fasRel adj S (u, false) (u, true) := Or.inl ⟨rfl, rfl, rfl, hu⟩
  have h2 : fasRel adj S (u, true) (v, false) := Or.inr ⟨rfl, rfl, huv⟩
  have h3 : fasRel adj S (v, false) (v, true) := Or.inl ⟨rfl, rfl, rfl, hv⟩
  have h4 : fasRel adj S (v, true) (u, false) := Or.inr ⟨rfl, rfl, hsym u v huv⟩
  have hcyc : Relation.TransGen (fasRel adj S) (u, false) (u, false) :=
    (((Relation.TransGen.single h1).tail h2).tail h3).tail h4
  exact hacyc (u, false) hcyc

/-- Exact Karp 1972 VC ↔ FAS gadget equivalence (matches hub row `7e232e7f7fda`). -/
theorem acyclic_iff_vertexCover (n : ℕ) (adj : Fin n → Fin n → Prop) (S : Finset (Fin n))
    (hsym : ∀ u v, adj u v → adj v u) :
    (∀ x : Fin n × Bool, ¬ Relation.TransGen (fasRel adj S) x x) ↔
      (∀ u v, adj u v → u ∈ S ∨ v ∈ S) :=
  ⟨vertexCover_of_acyclic hsym, acyclic_of_vertexCover⟩

/-- Break test: dropping symmetry of `adj` breaks the forward direction (`0 → 1` on `Fin 2`,
`S = ∅` is acyclic in the gadget digraph yet `∅` fails to cover edge `0 → 1`). -/
theorem break_symmetry_needed :
    let adj : Fin 2 → Fin 2 → Prop := fun u v => u = 0 ∧ v = 1
    let S : Finset (Fin 2) := ∅
    (∀ x : Fin 2 × Bool, ¬ Relation.TransGen (fasRel adj S) x x) ∧
      ¬ (∀ u v, adj u v → u ∈ S ∨ v ∈ S) := by
  dsimp only
  let rank2 : Fin 2 × Bool → ℕ := fun x =>
    if x.1 = 0 then (if x.2 then 2 else 3) else (if x.2 then 0 else 1)
  have hstep : ∀ {a b : Fin 2 × Bool},
      fasRel (fun u v : Fin 2 => u = 0 ∧ v = 1) ∅ a b → rank2 b < rank2 a := by
    intro a b h
    rcases h with ⟨h1, ha2, hb2, _⟩ | ⟨ha2, hb2, h0, h1⟩
    · by_cases ha0 : a.1 = 0
      · have hb0 : b.1 = 0 := h1 ▸ ha0
        simp [rank2, ha0, hb0, ha2, hb2]
      · have hb0 : b.1 ≠ 0 := h1 ▸ ha0
        simp [rank2, ha0, hb0, ha2, hb2]
    · simp [rank2, h0, h1, ha2, hb2]
  have hpath : ∀ {a b : Fin 2 × Bool},
      Relation.TransGen (fasRel (fun u v : Fin 2 => u = 0 ∧ v = 1) ∅) a b →
        rank2 b < rank2 a := by
    intro a b h
    induction h with
    | single hab => exact hstep hab
    | tail _ hbc ih => exact lt_trans (hstep hbc) ih
  refine ⟨fun x hxx => Nat.lt_irrefl _ (hpath hxx), ?_⟩
  intro hvc
  have h01 := hvc 0 1 ⟨rfl, rfl⟩
  simp at h01

end KBL.KarpVertexCoverFAS

#print axioms KBL.KarpVertexCoverFAS.acyclic_iff_vertexCover
#print axioms KBL.KarpVertexCoverFAS.break_symmetry_needed

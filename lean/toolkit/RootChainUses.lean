import Mathlib

/-! # RootChainUses: may `USES` side edges form a cycle? (kbl Q-rootchain-002, a model, not a rule)

Created with AI assistance (Entropy executor, pnp/2026-12-13-0621, council run-0620).

Source modelled, quoted from kbl `docs/PDL-v0.md` line 135 (section 3.6, itself Moin's shape **[R]** for
Steven's one sentence, see `docs/HOWTO-ROOT-CHAIN.md` 1c and 2.5): "*L* sees E0 plus its own Ek. A second
HML's Ek is visible only if *L* names it (`USES`, section 4.3)". The grammar line 205 of the same file:
`[ "USES" lname { "," lname } ]`, a list of layer names on the layer's own header.

What this file proves **[Lean]**, about that model only:
* `visible` is the one-hop reading of line 135: E0, the layer's own Ek, and the Ek of each layer it names.
  It is a plain set, defined for every `USES` relation, cyclic or not (no recursion, nothing to terminate).
* `visible_local`: what a layer sees depends only on its own `USES` edges.
* `visible_addEdge_other`: adding any edge that starts at another layer (for example the edge that closes
  a cycle) leaves what this layer sees unchanged; `visible_cycle_eq` is the two-layer cycle case.
* Break attempt, `one_hop_ne_transitive`: the words "only if *L* names it" carry weight. Under a transitive
  reading (`visibleT`, `Relation.TransGen`), a chain 0 → 1 → 2 lets layer 0 see layer 2's term, while the
  one-hop reading does not. So the model is not vacuous: the two readings really differ.

What it does NOT settle (stays **[open]**, Steven's choice of rule): whether `USES` *should* be acyclic; the
Ek-extends-Ek case (PDL open item 9.13d), where an override order along a parent walk would need a
well-founded parent relation; no such mechanism exists in PDL-v0 yet, so it is not modelled here.
First author of the DMP frame: StevenHrovat (credit in the docstring only; no axiom used). -/

namespace KBL.RootChainUses

variable {Layer Term : Type}

/-- One-hop visibility (PDL-v0 3.6, line 135): E0, the layer's own Ek, and the Ek of each named layer. -/
def visible (e0 : Set Term) (ek : Layer → Set Term) (uses : Layer → Layer → Prop) (l : Layer) :
    Set Term :=
  e0 ∪ ek l ∪ {t | ∃ m, uses l m ∧ t ∈ ek m}

/-- The transitive reading, for the break attempt only (not what line 135 says). -/
def visibleT (e0 : Set Term) (ek : Layer → Set Term) (uses : Layer → Layer → Prop) (l : Layer) :
    Set Term :=
  e0 ∪ ek l ∪ {t | ∃ m, Relation.TransGen uses l m ∧ t ∈ ek m}

/-- Locality: what `l` sees depends only on `l`'s own `USES` edges. -/
theorem visible_local (e0 : Set Term) (ek : Layer → Set Term) (u u' : Layer → Layer → Prop)
    (l : Layer) (h : ∀ m, u l m ↔ u' l m) : visible e0 ek u l = visible e0 ek u' l := by
  ext t
  simp only [visible, Set.mem_union, Set.mem_ofPred_eq, h]

/-- `u` plus one more edge `a → b`. -/
def addEdge (u : Layer → Layer → Prop) (a b : Layer) : Layer → Layer → Prop :=
  fun x y => u x y ∨ (x = a ∧ y = b)

/-- An edge that starts at another layer (for example the one that closes a cycle) changes nothing
that `l` sees. -/
theorem visible_addEdge_other (e0 : Set Term) (ek : Layer → Set Term) (u : Layer → Layer → Prop)
    (a b l : Layer) (hl : l ≠ a) : visible e0 ek (addEdge u a b) l = visible e0 ek u l :=
  visible_local e0 ek _ _ l (fun m => by simp [addEdge, hl])

/-- The two-layer cycle `0 USES 1`, `1 USES 0`: layer 0 sees exactly what it sees with its own edge alone. -/
theorem visible_cycle_eq (e0 : Set Term) (ek : Layer → Set Term) (a b : Layer) (hab : a ≠ b) :
    visible e0 ek (addEdge (fun x y => x = a ∧ y = b) b a) a
      = visible e0 ek (fun x y => x = a ∧ y = b) a :=
  visible_addEdge_other e0 ek _ b a a hab

/-- The chain `0 → 1 → 2` on three layers, each Ek holding its own index. -/
def chain3 : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

/-- Break attempt: one-hop and transitive readings differ, so "visible only if L names it" carries weight. -/
theorem one_hop_ne_transitive :
    (2 : Fin 3) ∈ visibleT (∅ : Set (Fin 3)) (fun i => {i}) chain3 0 ∧
    (2 : Fin 3) ∉ visible (∅ : Set (Fin 3)) (fun i => {i}) chain3 0 := by
  refine ⟨?_, ?_⟩
  · refine Or.inr ⟨2, ?_, rfl⟩
    exact Relation.TransGen.tail (Relation.TransGen.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  · simp only [visible, chain3, Set.mem_union, Set.mem_empty_iff_false, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, false_or]
    rintro (h | ⟨m, (⟨-, rfl⟩ | ⟨h0, -⟩), h⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h0 (by decide)

end KBL.RootChainUses

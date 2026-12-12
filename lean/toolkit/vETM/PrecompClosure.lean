import Mathlib

/-!
# VETM.PrecompClosure: the "closed under precomposition" reduction form

Built in council session hunt/2026-12-12-1347 (run-1346, Entropy executor, no worker ask); compiled
first-hand with leancheck on the judge image (Lean 4.36.0, pinned Mathlib), PASS sidecar
`PrecompClosure.lean.check`. Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"): two live
pnp hub rows, pieces of the certified cut of B2-103-RST-NP-COMPLETE-TOP (og show, 2026-12-12
13:48 CET; statements by an outside account, read as data), state their reduction not as
"f is poly-time" but as closure under precomposition:
* f60850afcd76 (piece 1 of 4): `∃ f : W → R, (∀ g : R → W, ComputableInPolyTime encR encW g →
  ComputableInPolyTime encW encW (fun w => g (f w))) ∧ ...`
* d1b5312a4772 (piece 2 of 4): `∃ f : R → T, (∀ g : T → W, ComputableInPolyTime encT encW g →
  ComputableInPolyTime encR encW (fun a => g (f a))) ∧ ...`

English first.
* (`precomp_closed_of_mem`) If the class is closed under composition and `f` is in it, then
  `f` is closed under precomposition. On the hub, instantiate `PT` with
  `ComputableInPolyTime` and `comp` with `VETM.computableInPolyTime_comp` (vETM/VETM.lean,
  poly-time section): the first conjunct of both rows then follows from a poly-time `f`.
  Witness: a scratch copy of vETM/VETM.lean plus that one-line instantiation
  (`hub_precomp_closed`) compiled with leancheck in run-1346 (13:51 CET, standard axioms); it is
  not kept as a file because it is VETM.lean plus one theorem.
* (`mem_of_precomp_closed`) The converse holds when the target type has a retraction pair in the
  class: `g₀ : R → V` and `d : V → R` both in the class with `d (g₀ r) = r`.
* (`precomp_closed_not_mem`) Break attempt: without the retraction pair the converse fails. For
  the class of constant maps (closed under composition), the identity on `Bool` is closed under
  precomposition but is not in the class. So the closure form is weaker than "f is in the class"
  in general; on the hub the two agree only once a poly-time retraction pair `R → W → R` (resp.
  `T → W → T`) is built, which needs a machine that parses `encodeList`/`encodeNat` codes
  (docs/GAPS.md Q-vetm-006, still open).

DMP gloss: none needed; the bricks are plain composition facts. No vBox/vAPI/vII meaning is used.
-/

namespace VETM.PrecompClosure

/-- Closure under composition gives closure under precomposition. -/
theorem precomp_closed_of_mem
    (PT : ∀ {α β : Type}, (α → List Bool) → (β → List Bool) → (α → β) → Prop)
    (comp : ∀ {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool)
      (g : α → β) (h : β → γ), PT ea eb g → PT eb ec h → PT ea ec (h ∘ g))
    {W R V : Type} (eW : W → List Bool) (eR : R → List Bool) (eV : V → List Bool)
    (f : W → R) (hf : PT eW eR f) :
    ∀ g : R → V, PT eR eV g → PT eW eV (fun w => g (f w)) :=
  fun g hg => comp eW eR eV f g hf hg

/-- With a retraction pair in the class, closure under precomposition gives membership. -/
theorem mem_of_precomp_closed
    (PT : ∀ {α β : Type}, (α → List Bool) → (β → List Bool) → (α → β) → Prop)
    (comp : ∀ {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool)
      (g : α → β) (h : β → γ), PT ea eb g → PT eb ec h → PT ea ec (h ∘ g))
    {W R V : Type} (eW : W → List Bool) (eR : R → List Bool) (eV : V → List Bool)
    (f : W → R) (g₀ : R → V) (d : V → R) (hg₀ : PT eR eV g₀) (hd : PT eV eR d)
    (hret : ∀ r, d (g₀ r) = r)
    (hcl : ∀ g : R → V, PT eR eV g → PT eW eV (fun w => g (f w))) :
    PT eW eR f := by
  have h := comp eW eV eR (fun w => g₀ (f w)) d (hcl g₀ hg₀) hd
  have e : (d ∘ fun w => g₀ (f w)) = f := funext fun w => hret (f w)
  rwa [e] at h

/-- The class of constant maps, a class closed under composition. -/
def ConstPT {α β : Type} (_ea : α → List Bool) (_eb : β → List Bool) (g : α → β) : Prop :=
  ∀ a b, g a = g b

theorem constPT_comp {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (g : α → β) (h : β → γ) (hg : ConstPT ea eb g) (_hh : ConstPT eb ec h) :
    ConstPT ea ec (h ∘ g) := fun a b => by simp [Function.comp, hg a b]

/-- Break: without a retraction pair, closure under precomposition does not give membership. -/
theorem precomp_closed_not_mem :
    let e : Bool → List Bool := fun b => [b]
    (∀ g : Bool → Bool, ConstPT e e g → ConstPT e e (fun w => g (id w))) ∧
      ¬ ConstPT e e (id : Bool → Bool) := by
  intro e
  refine ⟨fun g hg => hg, fun h => ?_⟩
  exact absurd (h true false) (by decide)

end VETM.PrecompClosure

#print axioms VETM.PrecompClosure.precomp_closed_of_mem
#print axioms VETM.PrecompClosure.mem_of_precomp_closed
#print axioms VETM.PrecompClosure.constPT_comp
#print axioms VETM.PrecompClosure.precomp_closed_not_mem

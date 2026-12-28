import Mathlib
import Mathlib.Computability.Language

/-!
# L1MedianGridEdge: input parsing and the edge-path lower bounds of the grid gadget
# for Truth row 8d1ecb7ebd36 (planar L1 p-median, piece 2 of 2)

Built in council session pnp/2026-12-27-1512 (Entropy executor). Created with AI assistance.
Source of the Lean text: the partial pre-solve Part1Test.lean left by the Neon run of
pnp/2026-12-27-1402 (og-neon/lean/8d1en/Part1Test.lean, last written 14:56 CET, which does not
compile as a whole: 25 errors, and G2_spec depends on sorryAx). Lines 1-1464 of that file
compile on their own (leancheck exit 0, standard axioms). This file is those lines, with the two
hub imports replaced by Mathlib imports and the hub definitions encodeNat, encodeInt, encodeList
(PEqualNP.CircuitLowerBounds lines 164-175) copied byte for byte into the namespace.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
Truth row 8d1ecb7ebd36 asks for a G2 with ComputableInPolyTime and, for every z,
"G2 z = enc2 pts p" and "z in L_DS6 <-> exists D ... unit L1 covering". The Neon attempt builds
G2 as a grid of tiles whose edge paths carry the dominating-set budget. The lemmas here are the
parse side of the input (parseInst_encode, parseInst_sound, encodeInst_inj) and the lower bounds
on how many dominating points an edge path needs (edge_dom_lower_t, edge_dom_lower_t_add_one).

Update hunt/2026-12-28-1443 (council session hunt-2026-12-28-1443): this file now also carries
GridVC.ds_iff_vc (the gadget master equivalence: GridDSNat pts (k + verts.length + tSum) <-> HasVC k),
completed from the hunt/2026-12-28-1016 scratch repair (which failed on one rewrite in the
filter-length count) by restating that count for a general decidable predicate. Created with AI assistance.
Open: the poly-time conjunct ComputableInPolyTime G2 and the planar grid embedding that builds a
GridVC from a degree<=6 graph are not addressed here. Nothing here is a hand-in.
-/



namespace PMedianPiece2

/-! Hub definitions, copied byte for byte from PEqualNP.CircuitLowerBounds (lines 164-175). -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- An integer: a sign bit (`true` for negative), then its absolute value. -/
def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-- A depth-two threshold circuit as a binary string, of length linear in the number of bits
of its weights and thresholds. -/

def L_DS6 : Language Bool :=
  {z : List Bool | ∃ n : ℕ, ∃ p : ℕ, ∃ E : List (ℕ × ℕ),
    z = encodeNat n ++ encodeList (fun e => encodeNat e.1 ++ encodeNat e.2) E ++ encodeNat p ∧
    (∀ e ∈ E, e.1 < n ∧ e.2 < n) ∧
    (∀ v : ℕ, v < n → (E.filter (fun e => e.1 = v ∨ e.2 = v)).length ≤ 6) ∧
    ∃ D : List ℕ, D.length ≤ p ∧ (∀ v ∈ D, v < n) ∧
    ∀ v : ℕ, v < n → (v ∈ D ∨ ∃ e ∈ E, (e.1 = v ∧ e.2 ∈ D) ∨ (e.2 = v ∧ e.1 ∈ D))}

def encodeEdges (E : List (ℕ × ℕ)) : List Bool :=
  encodeList (fun e => encodeNat e.1 ++ encodeNat e.2) E

def encodeInst (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : List Bool :=
  encodeNat n ++ encodeEdges E ++ encodeNat k

/-! #### Canonical binary representation and exact parser -/

def ofBits : List Bool → ℕ
  | [] => 0
  | b :: r => 2 * ofBits r + b.toNat

def isCanon : List Bool → Bool
  | [] => true
  | [b] => b
  | _ :: b :: r => isCanon (b :: r)

theorem bits_double (n : ℕ) (hn : n ≠ 0) : Nat.bits (2 * n) = false :: Nat.bits n := by
  have h := Nat.bits_append_bit n false (fun h0 => absurd h0 hn)
  rwa [Nat.bit_false_apply] at h

theorem bits_double_add_one (n : ℕ) : Nat.bits (2 * n + 1) = true :: Nat.bits n := by
  have h := Nat.bits_append_bit n true (fun _ => rfl)
  rwa [Nat.bit_true_apply] at h

theorem halving_ind {P : ℕ → Prop} (h0 : P 0) (hs : ∀ m, m ≠ 0 → P (m / 2) → P m) (m : ℕ) : P m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m = 0
    · subst hm; exact h0
    · exact hs m hm (ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)))

theorem bits_rec (m : ℕ) (hm : m ≠ 0) :
    Nat.bits m = decide (m % 2 = 1) :: Nat.bits (m / 2) := by
  by_cases h2 : m % 2 = 1
  · have e : m = 2 * (m / 2) + 1 := by omega
    rw [decide_eq_true h2]
    conv_lhs => rw [e]
    exact bits_double_add_one (m / 2)
  · have hq : m / 2 ≠ 0 := by omega
    have e : m = 2 * (m / 2) := by omega
    rw [decide_eq_false h2]
    conv_lhs => rw [e]
    exact bits_double (m / 2) hq

theorem ofBits_bits (m : ℕ) : ofBits (Nat.bits m) = m := by
  refine halving_ind (P := fun m => ofBits (Nat.bits m) = m) ?_ ?_ m
  · simp [Nat.zero_bits, ofBits]
  · intro n hn ih
    rw [bits_rec n hn, ofBits, ih]
    by_cases h : n % 2 = 1
    · rw [decide_eq_true h]; simp; omega
    · rw [decide_eq_false h]; simp; omega

theorem isCanon_bits (m : ℕ) : isCanon (Nat.bits m) = true := by
  refine halving_ind (P := fun m => isCanon (Nat.bits m) = true) ?_ ?_ m
  · simp [Nat.zero_bits, isCanon]
  · intro n hn ih
    rw [bits_rec n hn]
    cases hq : Nat.bits (n / 2) with
    | nil =>
      have hdiv : n / 2 = 0 := by
        have := ofBits_bits (n / 2); rw [hq] at this; simpa [ofBits] using this.symm
      have hmod : n % 2 = 1 := by omega
      simp [isCanon, hmod]
    | cons c r =>
      rw [hq] at ih
      simpa [isCanon] using ih

theorem ofBits_ne_zero_of_canon : ∀ bs : List Bool, bs ≠ [] → isCanon bs = true → ofBits bs ≠ 0
  | [], h, _ => absurd rfl h
  | [b], _, hc => by
    simp [isCanon] at hc
    subst hc
    simp [ofBits]
  | b :: c :: r, _, hc => by
    have ih := ofBits_ne_zero_of_canon (c :: r) (by simp) (by simpa [isCanon] using hc)
    change 2 * ofBits (c :: r) + b.toNat ≠ 0
    omega

theorem bits_ofBits_of_canon : ∀ bs : List Bool, isCanon bs = true → Nat.bits (ofBits bs) = bs
  | [], _ => by simp [ofBits, Nat.zero_bits]
  | [b], hc => by
    simp [isCanon] at hc; subst hc
    simp only [ofBits, Nat.mul_zero, Nat.zero_add, Bool.toNat_true]
    exact Nat.one_bits
  | b :: c :: r, hc => by
    have hc' : isCanon (c :: r) = true := by simpa [isCanon] using hc
    have hnz : ofBits (c :: r) ≠ 0 := ofBits_ne_zero_of_canon (c :: r) (by simp) hc'
    have ih := bits_ofBits_of_canon (c :: r) hc'
    change Nat.bits (2 * ofBits (c :: r) + b.toNat) = b :: c :: r
    cases b
    · simp only [Bool.toNat_false, Nat.add_zero]
      rw [bits_double _ hnz, ih]
    · simp only [Bool.toNat_true]
      rw [bits_double_add_one, ih]

theorem bits_injective : Function.Injective Nat.bits := fun a b h => by
  rw [← ofBits_bits a, ← ofBits_bits b, h]

def parseBitsAux : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: r => some ([], r)
  | [true] => none
  | true :: b :: r => (parseBitsAux r).map (fun p => (b :: p.1, p.2))

def parseNatCanon (w : List Bool) : Option (ℕ × List Bool) :=
  match parseBitsAux w with
  | some (bs, r) => if isCanon bs then some (ofBits bs, r) else none
  | none => none

theorem parseBitsAux_flatMap (bs r : List Bool) :
    parseBitsAux (bs.flatMap (fun b => [true, b]) ++ false :: r) = some (bs, r) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (parseBitsAux (bs.flatMap (fun b => [true, b]) ++ false :: r)).map _ = _
    rw [ih]; rfl

theorem parseBitsAux_sound : ∀ w bs r, parseBitsAux w = some (bs, r) →
    w = bs.flatMap (fun b => [true, b]) ++ false :: r
  | [], _, _, h => by simp [parseBitsAux] at h
  | false :: rest, bs, r, h => by
    simp [parseBitsAux] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | [true], _, _, h => by simp [parseBitsAux] at h
  | true :: b :: rest, bs, r, h => by
    simp only [parseBitsAux, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h1, h2⟩ := h
    injection h2 with h2a h2b; subst h2a; subst h2b
    have ih := parseBitsAux_sound rest bs' r' h1
    rw [ih]; simp

theorem parseNatCanon_encodeNat (m : ℕ) (r : List Bool) :
    parseNatCanon (encodeNat m ++ r) = some (m, r) := by
  unfold parseNatCanon encodeNat
  rw [List.append_assoc, List.singleton_append, parseBitsAux_flatMap]
  dsimp only
  simp [isCanon_bits, ofBits_bits]

theorem parseNatCanon_sound (w : List Bool) (m : ℕ) (r : List Bool)
    (h : parseNatCanon w = some (m, r)) : w = encodeNat m ++ r := by
  unfold parseNatCanon at h
  cases hp : parseBitsAux w with
  | none => rw [hp] at h; cases h
  | some p =>
    rcases p with ⟨bs, rest⟩
    rw [hp] at h; dsimp only at h
    by_cases hc : isCanon bs = true
    · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hw := parseBitsAux_sound w bs rest hp
      unfold encodeNat
      rw [bits_ofBits_of_canon bs hc, List.append_assoc, List.singleton_append]
      exact hw
    · simp [hc] at h

theorem parseNatCanon_length_lt (w : List Bool) (m : ℕ) (r : List Bool)
    (h : parseNatCanon w = some (m, r)) : r.length < w.length := by
  have hw := parseNatCanon_sound w m r h
  rw [hw, encodeNat, List.length_append, List.length_append, List.length_singleton]
  omega

def parseEdgesFuel : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some ([], r)
  | fuel + 1, true :: r =>
    match parseNatCanon r with
    | none => none
    | some (u, r1) =>
      match parseNatCanon r1 with
      | none => none
      | some (v, r2) =>
        match parseEdgesFuel fuel r2 with
        | none => none
        | some (es, r3) => some ((u, v) :: es, r3)

theorem parseEdgesFuel_encode (E : List (ℕ × ℕ)) (r : List Bool) (fuel : ℕ)
    (hf : E.length < fuel) :
    parseEdgesFuel fuel (encodeEdges E ++ r) = some (E, r) := by
  induction E generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | cons e E ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeEdges, encodeList, List.flatMap_cons, List.cons_append, List.append_assoc]
      unfold parseEdgesFuel
      rw [parseNatCanon_encodeNat]
      dsimp only
      rw [parseNatCanon_encodeNat]
      dsimp only
      have ih' := ih f (by simp at hf; omega)
      simp only [encodeEdges, encodeList, List.append_assoc, List.singleton_append] at ih'
      simp only [List.nil_append]
      rw [ih']

theorem parseEdgesFuel_sound (fuel : ℕ) (w : List Bool) (E : List (ℕ × ℕ)) (r : List Bool)
    (h : parseEdgesFuel fuel w = some (E, r)) : w = encodeEdges E ++ r := by
  induction fuel generalizing w E r with
  | zero => simp [parseEdgesFuel] at h
  | succ f ih =>
    cases w with
    | nil => simp [parseEdgesFuel] at h
    | cons b rest =>
      cases b with
      | false =>
        simp [parseEdgesFuel] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | true =>
        simp only [parseEdgesFuel] at h
        cases h1 : parseNatCanon rest with
        | none => rw [h1] at h; cases h
        | some p1 =>
          rcases p1 with ⟨u, r1⟩; rw [h1] at h; dsimp only at h
          cases h2 : parseNatCanon r1 with
          | none => rw [h2] at h; cases h
          | some p2 =>
            rcases p2 with ⟨v, r2⟩; rw [h2] at h; dsimp only at h
            cases h3 : parseEdgesFuel f r2 with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨es, r3⟩; rw [h3] at h; dsimp only at h
              injection h with hEq; injection hEq with hE hr; subst hE; subst hr
              have hw1 := parseNatCanon_sound rest u r1 h1
              have hw2 := parseNatCanon_sound r1 v r2 h2
              have hw3 := ih r2 es r3 h3
              rw [hw1, hw2, hw3]
              simp [encodeEdges, encodeList, List.append_assoc]

theorem length_lt_encodeEdges (E : List (ℕ × ℕ)) : E.length < (encodeEdges E).length := by
  induction E with
  | nil => simp [encodeEdges, encodeList]
  | cons e E ih =>
    simp only [encodeEdges, encodeList, List.flatMap_cons, List.length_cons, List.length_append] at ih ⊢
    omega

def parseInst (w : List Bool) : Option (ℕ × List (ℕ × ℕ) × ℕ) :=
  match parseNatCanon w with
  | none => none
  | some (n, r1) =>
    match parseEdgesFuel r1.length r1 with
    | none => none
    | some (E, r2) =>
      match parseNatCanon r2 with
      | none => none
      | some (k, r3) => if r3.isEmpty then some (n, E, k) else none

theorem parseInst_encode (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    parseInst (encodeInst n E k) = some (n, E, k) := by
  unfold parseInst encodeInst
  rw [List.append_assoc, parseNatCanon_encodeNat]
  dsimp only
  have hlen : E.length < (encodeEdges E ++ encodeNat k).length := by
    rw [List.length_append]
    have := length_lt_encodeEdges E
    omega
  rw [parseEdgesFuel_encode E (encodeNat k) _ hlen]
  dsimp only
  have hk : encodeNat k = encodeNat k ++ [] := (List.append_nil _).symm
  conv_lhs => rw [hk]
  rw [parseNatCanon_encodeNat]
  rfl

theorem parseInst_sound (w : List Bool) (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ)
    (h : parseInst w = some (n, E, k)) : w = encodeInst n E k := by
  unfold parseInst at h
  cases h1 : parseNatCanon w with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨n', r1⟩; rw [h1] at h; dsimp only at h
    cases h2 : parseEdgesFuel r1.length r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨E', r2⟩; rw [h2] at h; dsimp only at h
      cases h3 : parseNatCanon r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨k', r3⟩; rw [h3] at h; dsimp only at h
        cases r3 with
        | cons b bs => simp at h
        | nil =>
          simp only [List.isEmpty_nil, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hw1 := parseNatCanon_sound w n' r1 h1
          have hw2 := parseEdgesFuel_sound r1.length r1 E' r2 h2
          have hw3 := parseNatCanon_sound r2 k' [] h3
          rw [hw1, hw2, hw3, List.append_nil]
          simp [encodeInst, List.append_assoc]

theorem encodeInst_inj {n₁ n₂ k₁ k₂ : ℕ} {E₁ E₂ : List (ℕ × ℕ)}
    (h : encodeInst n₁ E₁ k₁ = encodeInst n₂ E₂ k₂) :
    n₁ = n₂ ∧ E₁ = E₂ ∧ k₁ = k₂ := by
  have h1 := parseInst_encode n₁ E₁ k₁
  rw [h, parseInst_encode] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩

theorem encodeInst_ne_nil (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    encodeInst n E k ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp only [encodeInst, encodeNat, List.length_append, List.length_singleton, List.length_nil] at hl
  omega



def deg (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (E.filter (fun e => e.1 = v ∨ e.2 = v)).length

def dedupAdd (U : List ℕ) (v : ℕ) : List ℕ :=
  if v ∈ U then U else v :: U

def activeVerts (E : List (ℕ × ℕ)) : List ℕ :=
  (E.flatMap (fun e => [e.1, e.2])).foldl dedupAdd []

def idxOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, x => if a = x then 0 else idxOf l x + 1
/-! #### Properties of `activeVerts` and `idxOf` -/

theorem mem_foldl_dedupAdd (L U : List ℕ) (v : ℕ) :
    v ∈ L.foldl dedupAdd U ↔ v ∈ U ∨ v ∈ L := by
  induction L generalizing U with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, ih, dedupAdd]
    by_cases ha : a ∈ U
    · rw [if_pos ha]; simp only [List.mem_cons]; constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (h | rfl | h); exact Or.inl h; exact Or.inl ha; exact Or.inr h
    · rw [if_neg ha]; simp only [List.mem_cons]; tauto

theorem nodup_foldl_dedupAdd (L U : List ℕ) (hU : U.Nodup) :
    (L.foldl dedupAdd U).Nodup := by
  induction L generalizing U with
  | nil => exact hU
  | cons a L ih =>
    simp only [List.foldl_cons, dedupAdd]
    by_cases ha : a ∈ U
    · rw [if_pos ha]; exact ih U hU
    · rw [if_neg ha]; exact ih (a :: U) (List.nodup_cons.mpr ⟨ha, hU⟩)

theorem mem_activeVerts_iff (E : List (ℕ × ℕ)) (v : ℕ) :
    v ∈ activeVerts E ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v := by
  unfold activeVerts
  rw [mem_foldl_dedupAdd]
  simp only [List.not_mem_nil, false_or, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨e, he, rfl | rfl⟩ <;> exact ⟨e, he, by simp⟩
  · rintro ⟨e, he, rfl | rfl⟩ <;> exact ⟨e, he, by simp⟩

theorem activeVerts_nodup (E : List (ℕ × ℕ)) : (activeVerts E).Nodup :=
  nodup_foldl_dedupAdd _ [] List.nodup_nil

theorem idxOf_lt_length {U : List ℕ} {x : ℕ} (hx : x ∈ U) : idxOf U x < U.length := by
  induction U with
  | nil => cases hx
  | cons a l ih =>
    simp only [idxOf, List.length_cons]
    by_cases h : a = x
    · rw [if_pos h]; omega
    · rw [if_neg h]
      have hx' : x ∈ l := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h'
        · exact absurd rfl h
        · exact h'
      have := ih hx'; omega

theorem getElem_idxOf {U : List ℕ} {x : ℕ} (hx : x ∈ U) :
    U[idxOf U x]'(idxOf_lt_length hx) = x := by
  induction U with
  | nil => cases hx
  | cons a l ih =>
    by_cases h : a = x
    · subst h; simp [idxOf]
    · have hx' : x ∈ l := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h'
        · exact absurd rfl h
        · exact h'
      simp only [idxOf, if_neg h, List.getElem_cons_succ]
      exact ih hx'

theorem idxOf_getElem {U : List ℕ} (hnd : U.Nodup) {i : ℕ} (hi : i < U.length) :
    idxOf U U[i] = i := by
  induction U generalizing i with
  | nil => cases hi
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp [idxOf]
    | succ j =>
      simp only [List.getElem_cons_succ, idxOf]
      have hne : a ≠ l[j]'(by simp at hi; omega) := fun heq => hnd.1 (heq ▸ List.getElem_mem _)
      rw [if_neg hne, ih hnd.2]

theorem idxOf_eq_iff {U : List ℕ} {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) :
    idxOf U x = idxOf U y ↔ x = y := by
  constructor
  · intro h
    have hx' := getElem_idxOf hx
    have hy' := getElem_idxOf hy
    rw [← hx', ← hy']
    congr 1
  · intro h; subst h; rfl

/-! #### Graph correctness: compression + gadget -/

theorem deg_all_iff (E : List (ℕ × ℕ)) (n : ℕ) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (∀ v < n, deg E v ≤ 3) ↔ ∀ e ∈ E, deg E e.1 ≤ 3 ∧ deg E e.2 ≤ 3 := by
  constructor
  · intro h e he
    have ⟨h1, h2⟩ := hE e he
    exact ⟨h e.1 h1, h e.2 h2⟩
  · intro h v _
    by_cases hv : ∃ e ∈ E, e.1 = v ∨ e.2 = v
    · obtain ⟨e, he, rfl | rfl⟩ := hv
      · exact (h e he).1
      · exact (h e he).2
    · have hf : E.filter (fun e => decide (e.1 = v ∨ e.2 = v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        simp only [decide_eq_true_eq]
        exact fun h' => hv ⟨e, he, h'⟩
      unfold deg
      rw [hf]; simp

/-! #### Concrete 64x128 tile and border geometry data -/

def tileVertSpec : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) := [
  ((18, 2), (19, 2), (20, 2)), -- 0: t
  ((18, 125), (19, 125), (20, 125)), -- 1: f_next
  ((2, 62), (3, 62), (4, 62)), -- 2: h
  ((61, 62), (61, 61), (61, 60)), -- 3: hp_next
  ((18, 44), (19, 44), (20, 44)), -- 4: m1
  ((18, 83), (19, 83), (20, 83)), -- 5: m2
  ((2, 57), (3, 57), (4, 57)), -- 6: aw1
  ((2, 67), (3, 67), (4, 67)), -- 7: aw2
  ((7, 7), (7, 6), (7, 5)), -- 8: a_top
  ((7, 88), (7, 87), (7, 86)), -- 9: a_bot
  ((34, 7), (34, 6), (34, 5)), -- 10: b_top
  ((39, 7), (39, 6), (39, 5)), -- 11: bw1
  ((34, 88), (34, 87), (34, 86)), -- 12: b_bot
  ((39, 88), (39, 87), (39, 86)), -- 13: bw2
  ((12, 7), (13, 7), (14, 7)), -- 14: c1_qb11
  ((32, 7), (31, 7), (30, 7)), -- 15: c1_qb01
  ((12, 12), (13, 12), (14, 12)), -- 16: c1_q11
  ((32, 12), (32, 13), (32, 14)), -- 17: c1_q01
  ((16, 16), (16, 15), (16, 14)), -- 18: c1_v10
  ((24, 16), (25, 16), (26, 16)), -- 19: c1_v11
  ((20, 20), (20, 19), (20, 18)), -- 20: c1_v12
  ((20, 22), (21, 22), (22, 22)), -- 21: c1_s
  ((20, 24), (19, 24), (18, 24)), -- 22: c1_sb
  ((20, 26), (20, 27), (20, 28)), -- 23: c1_v15
  ((16, 30), (16, 31), (16, 32)), -- 24: c1_v13
  ((24, 30), (24, 31), (24, 32)), -- 25: c1_v14
  ((12, 34), (13, 34), (14, 34)), -- 26: c1_q10
  ((28, 34), (27, 34), (26, 34)), -- 27: c1_q00
  ((12, 39), (13, 39), (14, 39)), -- 28: c1_qb10
  ((28, 39), (27, 39), (26, 39)), -- 29: c1_qb00
  ((12, 88), (13, 88), (14, 88)), -- 30: c2_qb11
  ((32, 88), (31, 88), (30, 88)), -- 31: c2_qb01
  ((12, 93), (13, 93), (14, 93)), -- 32: c2_q11
  ((32, 93), (32, 94), (32, 95)), -- 33: c2_q01
  ((16, 97), (16, 96), (16, 95)), -- 34: c2_v10
  ((24, 97), (25, 97), (26, 97)), -- 35: c2_v11
  ((20, 101), (20, 100), (20, 99)), -- 36: c2_v12
  ((20, 103), (21, 103), (22, 103)), -- 37: c2_s
  ((20, 105), (19, 105), (18, 105)), -- 38: c2_sb
  ((20, 107), (20, 108), (20, 109)), -- 39: c2_v15
  ((16, 111), (16, 112), (16, 113)), -- 40: c2_v13
  ((24, 111), (24, 112), (24, 113)), -- 41: c2_v14
  ((12, 115), (13, 115), (14, 115)), -- 42: c2_q10
  ((28, 115), (27, 115), (26, 115)), -- 43: c2_q00
  ((12, 120), (13, 120), (14, 120)), -- 44: c2_qb10
  ((28, 120), (27, 120), (26, 120)) -- 45: c2_qb00
]

def tileBaseEdges : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (4, 5, [(18,45), (18,46), (18,47), (18,48), (18,49), (18,50), (18,51), (18,52), (18,53), (18,54), (18,55), (18,56), (18,57), (18,58), (18,59), (18,60), (17,60), (17,61), (17,62), (18,62), (18,63), (18,64), (18,65), (18,66), (18,67), (18,68), (18,69), (18,70), (18,71), (18,72), (18,73), (18,74), (18,75), (18,76), (18,77), (18,78), (18,79), (18,80), (18,81), (18,82)]), -- 0: m1-m2
  (2, 6, [(2,61), (2,60), (2,59), (2,58)]), -- 1: h-aw1
  (6, 8, [(2,56), (2,55), (2,54), (2,53), (2,52), (2,51), (2,50), (2,49), (2,48), (2,47), (2,46), (2,45), (2,44), (2,43), (2,42), (2,41), (2,40), (2,39), (2,38), (2,37), (2,36), (2,35), (2,34), (2,33), (2,32), (2,31), (2,30), (3,30), (4,30), (4,29), (4,28), (3,28), (2,28), (2,27), (2,26), (2,25), (2,24), (2,23), (2,22), (2,21), (2,20), (2,19), (2,18), (2,17), (2,16), (2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (3,7), (4,7), (5,7), (6,7)]), -- 2: aw1-a_top
  (2, 7, [(2,63), (2,64), (2,65), (2,66)]), -- 3: h-aw2
  (7, 9, [(2,68), (2,69), (2,70), (2,71), (2,72), (2,73), (2,74), (2,75), (2,76), (2,77), (2,78), (2,79), (2,80), (2,81), (2,82), (2,83), (2,84), (2,85), (2,86), (2,87), (2,88), (3,88), (4,88), (5,88), (6,88)]), -- 4: aw2-a_bot
  (10, 11, [(35,7), (36,7), (37,7), (38,7)]), -- 5: b_top-bw1
  (11, 3, [(39,8), (39,9), (39,10), (39,11), (39,12), (39,13), (39,14), (39,15), (39,16), (39,17), (39,18), (39,19), (39,20), (39,21), (39,22), (39,23), (39,24), (39,25), (39,26), (39,27), (39,28), (39,29), (39,30), (39,31), (39,32), (39,33), (39,34), (39,35), (39,36), (39,37), (39,38), (39,39), (39,40), (39,41), (39,42), (39,43), (39,44), (39,45), (39,46), (39,47), (39,48), (39,49), (39,50), (39,51), (39,52), (39,53), (39,54), (39,55), (39,56), (39,57), (39,58), (39,59), (39,60), (39,61), (39,62), (40,62), (41,62), (42,62), (43,62), (44,62), (45,62), (46,62), (47,62), (48,62), (49,62), (50,62), (51,62), (52,62), (53,62), (54,62), (55,62), (56,62), (57,62), (58,62), (59,62), (60,62)]), -- 6: bw1-hp_next
  (12, 13, [(35,88), (36,88), (37,88), (38,88)]), -- 7: b_bot-bw2
  (13, 3, [(40,88), (41,88), (42,88), (43,88), (44,88), (45,88), (45,89), (46,89), (47,89), (48,89), (49,89), (50,89), (51,89), (52,89), (53,89), (54,89), (55,89), (56,89), (57,89), (58,89), (59,89), (60,89), (61,89), (61,88), (61,87), (61,86), (61,85), (61,84), (61,83), (61,82), (61,81), (61,80), (61,79), (61,78), (61,77), (61,76), (61,75), (61,74), (61,73), (61,72), (61,71), (61,70), (61,69), (61,68), (61,67), (61,66), (61,65), (61,64), (61,63)]), -- 8: bw2-hp_next
  (0, 14, [(17,2), (16,2), (15,2), (14,2), (13,2), (12,2), (12,3), (12,4), (12,5), (12,6)]), -- 9: t-c1_qb11
  (0, 15, [(18,3), (18,4), (19,4), (20,4), (21,4), (22,4), (23,4), (24,4), (25,4), (25,3), (25,2), (26,2), (27,2), (27,3), (27,4), (28,4), (29,4), (30,4), (31,4), (32,4), (32,5), (32,6)]), -- 10: t-c1_qb01
  (8, 14, [(8,7), (9,7), (10,7), (11,7)]), -- 11: a_top-c1_qb11
  (14, 16, [(12,8), (12,9), (12,10), (12,11)]), -- 12: c1_qb11-c1_q11
  (15, 17, [(32,8), (32,9), (32,10), (32,11)]), -- 13: c1_qb01-c1_q01
  (16, 18, [(12,13), (12,14), (12,15), (12,16), (13,16), (14,16), (15,16)]), -- 14: c1_q11-c1_v10
  (17, 19, [(31,12), (30,12), (29,12), (28,12), (28,11), (27,11), (26,11), (25,11), (24,11), (24,12), (24,13), (24,14), (24,15)]), -- 15: c1_q01-c1_v11
  (18, 19, [(17,16), (18,16), (19,16), (20,16), (21,16), (22,16), (23,16)]), -- 16: c1_v10-c1_v11
  (18, 20, [(16,17), (16,18), (16,19), (16,20), (17,20), (18,20), (19,20)]), -- 17: c1_v10-c1_v12
  (19, 20, [(24,17), (24,18), (24,19), (24,20), (23,20), (22,20), (21,20)]), -- 18: c1_v11-c1_v12
  (20, 21, [(20,21)]), -- 19: c1_v12-c1_s
  (21, 22, [(20,23)]), -- 20: c1_s-c1_sb
  (22, 23, [(20,25)]), -- 21: c1_sb-c1_v15
  (23, 24, [(19,26), (18,26), (17,26), (16,26), (16,27), (16,28), (16,29)]), -- 22: c1_v15-c1_v13
  (23, 25, [(21,26), (22,26), (23,26), (24,26), (24,27), (24,28), (24,29)]), -- 23: c1_v15-c1_v14
  (24, 25, [(17,30), (18,30), (19,30), (20,30), (21,30), (22,30), (23,30)]), -- 24: c1_v13-c1_v14
  (24, 26, [(15,30), (14,30), (13,30), (12,30), (12,31), (12,32), (12,33)]), -- 25: c1_v13-c1_q10
  (25, 27, [(25,30), (26,30), (27,30), (28,30), (28,31), (28,32), (28,33)]), -- 26: c1_v14-c1_q00
  (26, 28, [(12,35), (12,36), (12,37), (12,38)]), -- 27: c1_q10-c1_qb10
  (27, 29, [(28,35), (28,36), (28,37), (28,38)]), -- 28: c1_q00-c1_qb00
  (8, 28, [(7,8), (7,9), (7,10), (8,10), (9,10), (10,10), (10,11), (10,12), (10,13), (10,14), (10,15), (10,16), (10,17), (10,18), (10,19), (10,20), (10,21), (10,22), (9,22), (8,22), (8,23), (8,24), (9,24), (10,24), (10,25), (10,26), (10,27), (10,28), (10,29), (10,30), (10,31), (10,32), (10,33), (10,34), (10,35), (10,36), (10,37), (10,38), (10,39), (11,39)]), -- 29: a_top-c1_qb10
  (10, 29, [(34,8), (34,9), (34,10), (34,11), (34,12), (34,13), (34,14), (34,15), (34,16), (34,17), (34,18), (34,19), (34,20), (34,21), (34,22), (34,23), (34,24), (34,25), (34,26), (34,27), (34,28), (34,29), (34,30), (34,31), (34,32), (34,33), (34,34), (34,35), (34,36), (34,37), (34,38), (34,39), (33,39), (32,39), (31,39), (30,39), (29,39)]), -- 30: b_top-c1_qb00
  (28, 4, [(12,40), (12,41), (12,42), (12,43), (12,44), (13,44), (14,44), (15,44), (16,44), (17,44)]), -- 31: c1_qb10-m1
  (29, 4, [(28,40), (28,41), (28,42), (28,43), (27,43), (26,43), (25,43), (24,43), (23,43), (23,42), (22,42), (21,42), (20,42), (19,42), (18,42), (18,43)]), -- 32: c1_qb00-m1
  (5, 30, [(17,83), (16,83), (15,83), (14,83), (13,83), (12,83), (12,84), (12,85), (12,86), (12,87)]), -- 33: m2-c2_qb11
  (5, 31, [(18,84), (18,85), (19,85), (20,85), (21,85), (22,85), (23,85), (24,85), (25,85), (25,84), (25,83), (26,83), (27,83), (27,84), (27,85), (28,85), (29,85), (30,85), (31,85), (32,85), (32,86), (32,87)]), -- 34: m2-c2_qb01
  (9, 30, [(8,88), (9,88), (10,88), (11,88)]), -- 35: a_bot-c2_qb11
  (30, 32, [(12,89), (12,90), (12,91), (12,92)]), -- 36: c2_qb11-c2_q11
  (31, 33, [(32,89), (32,90), (32,91), (32,92)]), -- 37: c2_qb01-c2_q01
  (32, 34, [(12,94), (12,95), (12,96), (12,97), (13,97), (14,97), (15,97)]), -- 38: c2_q11-c2_v10
  (33, 35, [(31,93), (30,93), (29,93), (28,93), (28,92), (27,92), (26,92), (25,92), (24,92), (24,93), (24,94), (24,95), (24,96)]), -- 39: c2_q01-c2_v11
  (34, 35, [(17,97), (18,97), (19,97), (20,97), (21,97), (22,97), (23,97)]), -- 40: c2_v10-c2_v11
  (34, 36, [(16,98), (16,99), (16,100), (16,101), (17,101), (18,101), (19,101)]), -- 41: c2_v10-c2_v12
  (35, 36, [(24,98), (24,99), (24,100), (24,101), (23,101), (22,101), (21,101)]), -- 42: c2_v11-c2_v12
  (36, 37, [(20,102)]), -- 43: c2_v12-c2_s
  (37, 38, [(20,104)]), -- 44: c2_s-c2_sb
  (38, 39, [(20,106)]), -- 45: c2_sb-c2_v15
  (39, 40, [(19,107), (18,107), (17,107), (16,107), (16,108), (16,109), (16,110)]), -- 46: c2_v15-c2_v13
  (39, 41, [(21,107), (22,107), (23,107), (24,107), (24,108), (24,109), (24,110)]), -- 47: c2_v15-c2_v14
  (40, 41, [(17,111), (18,111), (19,111), (20,111), (21,111), (22,111), (23,111)]), -- 48: c2_v13-c2_v14
  (40, 42, [(15,111), (14,111), (13,111), (12,111), (12,112), (12,113), (12,114)]), -- 49: c2_v13-c2_q10
  (41, 43, [(25,111), (26,111), (27,111), (28,111), (28,112), (28,113), (28,114)]), -- 50: c2_v14-c2_q00
  (42, 44, [(12,116), (12,117), (12,118), (12,119)]), -- 51: c2_q10-c2_qb10
  (43, 45, [(28,116), (28,117), (28,118), (28,119)]), -- 52: c2_q00-c2_qb00
  (9, 44, [(7,89), (7,90), (7,91), (8,91), (9,91), (10,91), (10,92), (10,93), (10,94), (10,95), (10,96), (10,97), (10,98), (10,99), (10,100), (10,101), (10,102), (10,103), (9,103), (8,103), (8,104), (8,105), (9,105), (10,105), (10,106), (10,107), (10,108), (10,109), (10,110), (10,111), (10,112), (10,113), (10,114), (10,115), (10,116), (10,117), (10,118), (10,119), (10,120), (11,120)]), -- 53: a_bot-c2_qb10
  (12, 45, [(34,89), (34,90), (34,91), (34,92), (34,93), (34,94), (34,95), (34,96), (34,97), (34,98), (34,99), (34,100), (34,101), (34,102), (34,103), (34,104), (34,105), (34,106), (34,107), (34,108), (34,109), (34,110), (34,111), (34,112), (34,113), (34,114), (34,115), (34,116), (34,117), (34,118), (34,119), (34,120), (33,120), (32,120), (31,120), (30,120), (29,120)]), -- 54: b_bot-c2_qb00
  (44, 1, [(12,121), (12,122), (12,123), (12,124), (12,125), (13,125), (14,125), (15,125), (16,125), (17,125)]), -- 55: c2_qb10-f_next
  (45, 1, [(28,121), (28,122), (28,123), (28,124), (27,124), (26,124), (25,124), (24,124), (23,124), (23,123), (22,123), (21,123), (20,123), (19,123), (18,123), (18,124)]) -- 56: c2_qb00-f_next
]

def tileTogEdges : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (10, 15, [(33,7)]), -- 0: b_top-c1_qb01
  (12, 31, [(33,88)]) -- 1: b_bot-c2_qb01
]

def tileStubPts : List (ℕ × ℕ) := [(18,0), (18,1), (18,126), (18,127), (0,62), (1,62), (62,62), (63,62)]

def tileBasePts : List (ℕ × ℕ) :=
  tileVertSpec.flatMap (fun v => [v.1, v.2.1, v.2.2]) ++
  tileBaseEdges.flatMap (fun e => e.2.2) ++
  tileStubPts

def tileTogPts : List (ℕ × ℕ) := tileTogEdges.flatMap (fun e => e.2.2)

def tileFullPts : List (ℕ × ℕ) := tileBasePts ++ tileTogPts

def tileRow : ℕ → List ℕ
  | 0 => [18]
  | 1 => [18]
  | 2 => [12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27]
  | 3 => [12, 18, 25, 27]
  | 4 => [12, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32]
  | 5 => [7, 12, 32, 34, 39]
  | 6 => [7, 12, 32, 34, 39]
  | 7 => [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 8 => [2, 7, 12, 32, 34, 39]
  | 9 => [2, 7, 12, 32, 34, 39]
  | 10 => [2, 7, 8, 9, 10, 12, 32, 34, 39]
  | 11 => [2, 10, 12, 24, 25, 26, 27, 28, 32, 34, 39]
  | 12 => [2, 10, 12, 13, 14, 24, 28, 29, 30, 31, 32, 34, 39]
  | 13 => [2, 10, 12, 24, 32, 34, 39]
  | 14 => [2, 10, 12, 16, 24, 32, 34, 39]
  | 15 => [2, 10, 12, 16, 24, 34, 39]
  | 16 => [2, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 34, 39]
  | 17 => [2, 10, 16, 24, 34, 39]
  | 18 => [2, 10, 16, 20, 24, 34, 39]
  | 19 => [2, 10, 16, 20, 24, 34, 39]
  | 20 => [2, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 34, 39]
  | 21 => [2, 10, 20, 34, 39]
  | 22 => [2, 8, 9, 10, 20, 21, 22, 34, 39]
  | 23 => [2, 8, 20, 34, 39]
  | 24 => [2, 8, 9, 10, 18, 19, 20, 34, 39]
  | 25 => [2, 10, 20, 34, 39]
  | 26 => [2, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 34, 39]
  | 27 => [2, 10, 16, 20, 24, 34, 39]
  | 28 => [2, 3, 4, 10, 16, 20, 24, 34, 39]
  | 29 => [4, 10, 16, 24, 34, 39]
  | 30 => [2, 3, 4, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 39]
  | 31 => [2, 10, 12, 16, 24, 28, 34, 39]
  | 32 => [2, 10, 12, 16, 24, 28, 34, 39]
  | 33 => [2, 10, 12, 28, 34, 39]
  | 34 => [2, 10, 12, 13, 14, 26, 27, 28, 34, 39]
  | 35 => [2, 10, 12, 28, 34, 39]
  | 36 => [2, 10, 12, 28, 34, 39]
  | 37 => [2, 10, 12, 28, 34, 39]
  | 38 => [2, 10, 12, 28, 34, 39]
  | 39 => [2, 10, 11, 12, 13, 14, 26, 27, 28, 29, 30, 31, 32, 33, 34, 39]
  | 40 => [2, 12, 28, 39]
  | 41 => [2, 12, 28, 39]
  | 42 => [2, 12, 18, 19, 20, 21, 22, 23, 28, 39]
  | 43 => [2, 12, 18, 23, 24, 25, 26, 27, 28, 39]
  | 44 => [2, 12, 13, 14, 15, 16, 17, 18, 19, 20, 39]
  | 45 => [2, 18, 39]
  | 46 => [2, 18, 39]
  | 47 => [2, 18, 39]
  | 48 => [2, 18, 39]
  | 49 => [2, 18, 39]
  | 50 => [2, 18, 39]
  | 51 => [2, 18, 39]
  | 52 => [2, 18, 39]
  | 53 => [2, 18, 39]
  | 54 => [2, 18, 39]
  | 55 => [2, 18, 39]
  | 56 => [2, 18, 39]
  | 57 => [2, 3, 4, 18, 39]
  | 58 => [2, 18, 39]
  | 59 => [2, 18, 39]
  | 60 => [2, 17, 18, 39, 61]
  | 61 => [2, 17, 39, 61]
  | 62 => [0, 1, 2, 3, 4, 17, 18, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
  | 63 => [2, 18, 61]
  | 64 => [2, 18, 61]
  | 65 => [2, 18, 61]
  | 66 => [2, 18, 61]
  | 67 => [2, 3, 4, 18, 61]
  | 68 => [2, 18, 61]
  | 69 => [2, 18, 61]
  | 70 => [2, 18, 61]
  | 71 => [2, 18, 61]
  | 72 => [2, 18, 61]
  | 73 => [2, 18, 61]
  | 74 => [2, 18, 61]
  | 75 => [2, 18, 61]
  | 76 => [2, 18, 61]
  | 77 => [2, 18, 61]
  | 78 => [2, 18, 61]
  | 79 => [2, 18, 61]
  | 80 => [2, 18, 61]
  | 81 => [2, 18, 61]
  | 82 => [2, 18, 61]
  | 83 => [2, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27, 61]
  | 84 => [2, 12, 18, 25, 27, 61]
  | 85 => [2, 12, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 61]
  | 86 => [2, 7, 12, 32, 34, 39, 61]
  | 87 => [2, 7, 12, 32, 34, 39, 61]
  | 88 => [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 61]
  | 89 => [7, 12, 32, 34, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]
  | 90 => [7, 12, 32, 34]
  | 91 => [7, 8, 9, 10, 12, 32, 34]
  | 92 => [10, 12, 24, 25, 26, 27, 28, 32, 34]
  | 93 => [10, 12, 13, 14, 24, 28, 29, 30, 31, 32, 34]
  | 94 => [10, 12, 24, 32, 34]
  | 95 => [10, 12, 16, 24, 32, 34]
  | 96 => [10, 12, 16, 24, 34]
  | 97 => [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 34]
  | 98 => [10, 16, 24, 34]
  | 99 => [10, 16, 20, 24, 34]
  | 100 => [10, 16, 20, 24, 34]
  | 101 => [10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 34]
  | 102 => [10, 20, 34]
  | 103 => [8, 9, 10, 20, 21, 22, 34]
  | 104 => [8, 20, 34]
  | 105 => [8, 9, 10, 18, 19, 20, 34]
  | 106 => [10, 20, 34]
  | 107 => [10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 34]
  | 108 => [10, 16, 20, 24, 34]
  | 109 => [10, 16, 20, 24, 34]
  | 110 => [10, 16, 24, 34]
  | 111 => [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34]
  | 112 => [10, 12, 16, 24, 28, 34]
  | 113 => [10, 12, 16, 24, 28, 34]
  | 114 => [10, 12, 28, 34]
  | 115 => [10, 12, 13, 14, 26, 27, 28, 34]
  | 116 => [10, 12, 28, 34]
  | 117 => [10, 12, 28, 34]
  | 118 => [10, 12, 28, 34]
  | 119 => [10, 12, 28, 34]
  | 120 => [10, 11, 12, 13, 14, 26, 27, 28, 29, 30, 31, 32, 33, 34]
  | 121 => [12, 28]
  | 122 => [12, 28]
  | 123 => [12, 18, 19, 20, 21, 22, 23, 28]
  | 124 => [12, 18, 23, 24, 25, 26, 27, 28]
  | 125 => [12, 13, 14, 15, 16, 17, 18, 19, 20]
  | 126 => [18]
  | 127 => [18]
  | _ => []

def tileIdxRow : ℕ → List (ℕ × ℕ)
  | 0 => [(18,870)]
  | 1 => [(18,871)]
  | 2 => [(18,0), (19,1), (20,2), (17,402), (16,403), (15,404), (14,405), (13,406), (12,407), (25,422), (26,423), (27,424)]
  | 3 => [(12,408), (18,412), (25,421), (27,425)]
  | 4 => [(12,409), (18,413), (19,414), (20,415), (21,416), (22,417), (23,418), (24,419), (25,420), (27,426), (28,427), (29,428), (30,429), (31,430), (32,431)]
  | 5 => [(7,26), (34,32), (39,35), (12,410), (32,432)]
  | 6 => [(7,25), (34,31), (39,34), (12,411), (32,433)]
  | 7 => [(7,24), (34,30), (39,33), (12,42), (13,43), (14,44), (32,45), (31,46), (30,47), (2,235), (3,236), (4,237), (5,238), (6,239), (35,269), (36,270), (37,271), (38,272), (8,434), (9,435), (10,436), (11,437), (33,878)]
  | 8 => [(2,234), (39,273), (12,438), (32,442), (7,533), (34,573)]
  | 9 => [(2,233), (39,274), (12,439), (32,443), (7,534), (34,574)]
  | 10 => [(2,232), (39,275), (12,440), (32,444), (7,535), (8,536), (9,537), (10,538), (34,575)]
  | 11 => [(2,231), (39,276), (12,441), (32,445), (28,457), (27,458), (26,459), (25,460), (24,461), (10,539), (34,576)]
  | 12 => [(12,48), (13,49), (14,50), (32,51), (2,230), (39,277), (31,453), (30,454), (29,455), (28,456), (24,462), (10,540), (34,577)]
  | 13 => [(32,52), (2,229), (39,278), (12,446), (24,463), (10,541), (34,578)]
  | 14 => [(32,53), (16,56), (2,228), (39,279), (12,447), (24,464), (10,542), (34,579)]
  | 15 => [(16,55), (2,227), (39,280), (12,448), (24,465), (10,543), (34,580)]
  | 16 => [(16,54), (24,57), (25,58), (26,59), (2,226), (39,281), (12,449), (13,450), (14,451), (15,452), (17,466), (18,467), (19,468), (20,469), (21,470), (22,471), (23,472), (10,544), (34,581)]
  | 17 => [(2,225), (39,282), (16,473), (24,480), (10,545), (34,582)]
  | 18 => [(20,62), (2,224), (39,283), (16,474), (24,481), (10,546), (34,583)]
  | 19 => [(20,61), (2,223), (39,284), (16,475), (24,482), (10,547), (34,584)]
  | 20 => [(20,60), (2,222), (39,285), (16,476), (17,477), (18,478), (19,479), (24,483), (23,484), (22,485), (21,486), (10,548), (34,585)]
  | 21 => [(2,221), (39,286), (20,487), (10,549), (34,586)]
  | 22 => [(20,63), (21,64), (22,65), (2,220), (39,287), (10,550), (9,551), (8,552), (34,587)]
  | 23 => [(2,219), (39,288), (20,488), (8,553), (34,588)]
  | 24 => [(20,66), (19,67), (18,68), (2,218), (39,289), (8,554), (9,555), (10,556), (34,589)]
  | 25 => [(2,217), (39,290), (20,489), (10,557), (34,590)]
  | 26 => [(20,69), (2,216), (39,291), (19,490), (18,491), (17,492), (16,493), (21,497), (22,498), (23,499), (24,500), (10,558), (34,591)]
  | 27 => [(20,70), (2,215), (39,292), (16,494), (24,501), (10,559), (34,592)]
  | 28 => [(20,71), (4,212), (3,213), (2,214), (39,293), (16,495), (24,502), (10,560), (34,593)]
  | 29 => [(4,211), (39,294), (16,496), (24,503), (10,561), (34,594)]
  | 30 => [(16,72), (24,75), (2,208), (3,209), (4,210), (39,295), (17,504), (18,505), (19,506), (20,507), (21,508), (22,509), (23,510), (15,511), (14,512), (13,513), (12,514), (25,518), (26,519), (27,520), (28,521), (10,562), (34,595)]
  | 31 => [(16,73), (24,76), (2,207), (39,296), (12,515), (28,522), (10,563), (34,596)]
  | 32 => [(16,74), (24,77), (2,206), (39,297), (12,516), (28,523), (10,564), (34,597)]
  | 33 => [(2,205), (39,298), (12,517), (28,524), (10,565), (34,598)]
  | 34 => [(12,78), (13,79), (14,80), (28,81), (27,82), (26,83), (2,204), (39,299), (10,566), (34,599)]
  | 35 => [(2,203), (39,300), (12,525), (28,529), (10,567), (34,600)]
  | 36 => [(2,202), (39,301), (12,526), (28,530), (10,568), (34,601)]
  | 37 => [(2,201), (39,302), (12,527), (28,531), (10,569), (34,602)]
  | 38 => [(2,200), (39,303), (12,528), (28,532), (10,570), (34,603)]
  | 39 => [(12,84), (13,85), (14,86), (28,87), (27,88), (26,89), (2,199), (39,304), (10,571), (11,572), (34,604), (33,605), (32,606), (31,607), (30,608), (29,609)]
  | 40 => [(2,198), (39,305), (12,610), (28,620)]
  | 41 => [(2,197), (39,306), (12,611), (28,621)]
  | 42 => [(2,196), (39,307), (12,612), (28,622), (23,629), (22,630), (21,631), (20,632), (19,633), (18,634)]
  | 43 => [(2,195), (39,308), (12,613), (28,623), (27,624), (26,625), (25,626), (24,627), (23,628), (18,635)]
  | 44 => [(18,12), (19,13), (20,14), (2,194), (39,309), (12,614), (13,615), (14,616), (15,617), (16,618), (17,619)]
  | 45 => [(18,138), (2,193), (39,310)]
  | 46 => [(18,139), (2,192), (39,311)]
  | 47 => [(18,140), (2,191), (39,312)]
  | 48 => [(18,141), (2,190), (39,313)]
  | 49 => [(18,142), (2,189), (39,314)]
  | 50 => [(18,143), (2,188), (39,315)]
  | 51 => [(18,144), (2,187), (39,316)]
  | 52 => [(18,145), (2,186), (39,317)]
  | 53 => [(18,146), (2,185), (39,318)]
  | 54 => [(18,147), (2,184), (39,319)]
  | 55 => [(18,148), (2,183), (39,320)]
  | 56 => [(18,149), (2,182), (39,321)]
  | 57 => [(2,18), (3,19), (4,20), (18,150), (39,322)]
  | 58 => [(18,151), (2,181), (39,323)]
  | 59 => [(18,152), (2,180), (39,324)]
  | 60 => [(61,11), (18,153), (17,154), (2,179), (39,325)]
  | 61 => [(61,10), (17,155), (2,178), (39,326)]
  | 62 => [(2,6), (3,7), (4,8), (61,9), (17,156), (18,157), (39,327), (40,328), (41,329), (42,330), (43,331), (44,332), (45,333), (46,334), (47,335), (48,336), (49,337), (50,338), (51,339), (52,340), (53,341), (54,342), (55,343), (56,344), (57,345), (58,346), (59,347), (60,348), (0,874), (1,875), (62,876), (63,877)]
  | 63 => [(18,158), (2,240), (61,401)]
  | 64 => [(18,159), (2,241), (61,400)]
  | 65 => [(18,160), (2,242), (61,399)]
  | 66 => [(18,161), (2,243), (61,398)]
  | 67 => [(2,21), (3,22), (4,23), (18,162), (61,397)]
  | 68 => [(18,163), (2,244), (61,396)]
  | 69 => [(18,164), (2,245), (61,395)]
  | 70 => [(18,165), (2,246), (61,394)]
  | 71 => [(18,166), (2,247), (61,393)]
  | 72 => [(18,167), (2,248), (61,392)]
  | 73 => [(18,168), (2,249), (61,391)]
  | 74 => [(18,169), (2,250), (61,390)]
  | 75 => [(18,170), (2,251), (61,389)]
  | 76 => [(18,171), (2,252), (61,388)]
  | 77 => [(18,172), (2,253), (61,387)]
  | 78 => [(18,173), (2,254), (61,386)]
  | 79 => [(18,174), (2,255), (61,385)]
  | 80 => [(18,175), (2,256), (61,384)]
  | 81 => [(18,176), (2,257), (61,383)]
  | 82 => [(18,177), (2,258), (61,382)]
  | 83 => [(18,15), (19,16), (20,17), (2,259), (61,381), (17,636), (16,637), (15,638), (14,639), (13,640), (12,641), (25,656), (26,657), (27,658)]
  | 84 => [(2,260), (61,380), (12,642), (18,646), (25,655), (27,659)]
  | 85 => [(2,261), (61,379), (12,643), (18,647), (19,648), (20,649), (21,650), (22,651), (23,652), (24,653), (25,654), (27,660), (28,661), (29,662), (30,663), (31,664), (32,665)]
  | 86 => [(7,29), (34,38), (39,41), (2,262), (61,378), (12,644), (32,666)]
  | 87 => [(7,28), (34,37), (39,40), (2,263), (61,377), (12,645), (32,667)]
  | 88 => [(7,27), (34,36), (39,39), (12,90), (13,91), (14,92), (32,93), (31,94), (30,95), (2,264), (3,265), (4,266), (5,267), (6,268), (35,349), (36,350), (37,351), (38,352), (40,353), (41,354), (42,355), (43,356), (44,357), (45,358), (61,376), (8,668), (9,669), (10,670), (11,671), (33,879)]
  | 89 => [(45,359), (46,360), (47,361), (48,362), (49,363), (50,364), (51,365), (52,366), (53,367), (54,368), (55,369), (56,370), (57,371), (58,372), (59,373), (60,374), (61,375), (12,672), (32,676), (7,767), (34,807)]
  | 90 => [(12,673), (32,677), (7,768), (34,808)]
  | 91 => [(12,674), (32,678), (7,769), (8,770), (9,771), (10,772), (34,809)]
  | 92 => [(12,675), (32,679), (28,691), (27,692), (26,693), (25,694), (24,695), (10,773), (34,810)]
  | 93 => [(12,96), (13,97), (14,98), (32,99), (31,687), (30,688), (29,689), (28,690), (24,696), (10,774), (34,811)]
  | 94 => [(32,100), (12,680), (24,697), (10,775), (34,812)]
  | 95 => [(32,101), (16,104), (12,681), (24,698), (10,776), (34,813)]
  | 96 => [(16,103), (12,682), (24,699), (10,777), (34,814)]
  | 97 => [(16,102), (24,105), (25,106), (26,107), (12,683), (13,684), (14,685), (15,686), (17,700), (18,701), (19,702), (20,703), (21,704), (22,705), (23,706), (10,778), (34,815)]
  | 98 => [(16,707), (24,714), (10,779), (34,816)]
  | 99 => [(20,110), (16,708), (24,715), (10,780), (34,817)]
  | 100 => [(20,109), (16,709), (24,716), (10,781), (34,818)]
  | 101 => [(20,108), (16,710), (17,711), (18,712), (19,713), (24,717), (23,718), (22,719), (21,720), (10,782), (34,819)]
  | 102 => [(20,721), (10,783), (34,820)]
  | 103 => [(20,111), (21,112), (22,113), (10,784), (9,785), (8,786), (34,821)]
  | 104 => [(20,722), (8,787), (34,822)]
  | 105 => [(20,114), (19,115), (18,116), (8,788), (9,789), (10,790), (34,823)]
  | 106 => [(20,723), (10,791), (34,824)]
  | 107 => [(20,117), (19,724), (18,725), (17,726), (16,727), (21,731), (22,732), (23,733), (24,734), (10,792), (34,825)]
  | 108 => [(20,118), (16,728), (24,735), (10,793), (34,826)]
  | 109 => [(20,119), (16,729), (24,736), (10,794), (34,827)]
  | 110 => [(16,730), (24,737), (10,795), (34,828)]
  | 111 => [(16,120), (24,123), (17,738), (18,739), (19,740), (20,741), (21,742), (22,743), (23,744), (15,745), (14,746), (13,747), (12,748), (25,752), (26,753), (27,754), (28,755), (10,796), (34,829)]
  | 112 => [(16,121), (24,124), (12,749), (28,756), (10,797), (34,830)]
  | 113 => [(16,122), (24,125), (12,750), (28,757), (10,798), (34,831)]
  | 114 => [(12,751), (28,758), (10,799), (34,832)]
  | 115 => [(12,126), (13,127), (14,128), (28,129), (27,130), (26,131), (10,800), (34,833)]
  | 116 => [(12,759), (28,763), (10,801), (34,834)]
  | 117 => [(12,760), (28,764), (10,802), (34,835)]
  | 118 => [(12,761), (28,765), (10,803), (34,836)]
  | 119 => [(12,762), (28,766), (10,804), (34,837)]
  | 120 => [(12,132), (13,133), (14,134), (28,135), (27,136), (26,137), (10,805), (11,806), (34,838), (33,839), (32,840), (31,841), (30,842), (29,843)]
  | 121 => [(12,844), (28,854)]
  | 122 => [(12,845), (28,855)]
  | 123 => [(12,846), (28,856), (23,863), (22,864), (21,865), (20,866), (19,867), (18,868)]
  | 124 => [(12,847), (28,857), (27,858), (26,859), (25,860), (24,861), (23,862), (18,869)]
  | 125 => [(18,3), (19,4), (20,5), (12,848), (13,849), (14,850), (15,851), (16,852), (17,853)]
  | 126 => [(18,872)]
  | 127 => [(18,873)]
  | _ => []

def topPts : List (ℕ × ℕ) :=
  [(18,120), (19,120), (20,120), (18,125), (19,125), (20,125),
   (18,121), (18,122), (18,123), (18,124), (18,126), (18,127)]

def botPts : List (ℕ × ℕ) :=
  [(18,2), (19,2), (20,2), (18,0), (18,1)]

def leftPts : List (ℕ × ℕ) :=
  [(56,62), (56,61), (56,60), (61,62), (61,61), (61,60),
   (57,62), (58,62), (59,62), (60,62), (62,62), (63,62)]

def rightPts : List (ℕ × ℕ) :=
  [(2,62), (2,61), (2,60), (7,62), (7,61), (7,60),
   (3,62), (4,62), (5,62), (6,62), (0,62), (1,62)]


/-! #### Pure reduction stages for `G2` -/

def l1Nat (p q : ℕ × ℕ) : ℕ :=
  (if p.1 ≤ q.1 then q.1 - p.1 else p.1 - q.1) +
  (if p.2 ≤ q.2 then q.2 - p.2 else p.2 - q.2)

theorem l1Nat_comm (p q : ℕ × ℕ) : l1Nat p q = l1Nat q p := by
  unfold l1Nat; split_ifs <;> omega

theorem l1Nat_self (p : ℕ × ℕ) : l1Nat p p = 0 := by
  unfold l1Nat; simp

def toIntPt (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

theorem toIntPt_inj : Function.Injective toIntPt := by
  intro a b h
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [toIntPt, Prod.mk.injEq, Int.ofNat_inj] at h
  exact Prod.ext h.1 h.2

theorem l1Int_eq_l1Nat (p q : ℕ × ℕ) :
    ((toIntPt p).1 - (toIntPt q).1).natAbs + ((toIntPt p).2 - (toIntPt q).2).natAbs = l1Nat p q := by
  unfold toIntPt l1Nat
  split_ifs <;> omega

def shiftPt (c r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (64 * c + p.1, 128 * r + p.2)

def shiftPts (c r : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L.map (shiftPt c r)

def isInc (E : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  decide (i = j) || E.any (fun e => (decide (e.1 = i) && decide (e.2 = j)) || (decide (e.1 = j) && decide (e.2 = i)))

theorem isInc_iff (E : List (ℕ × ℕ)) (i j : ℕ) :
    isInc E i j = true ↔ i = j ∨ ∃ e ∈ E, (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j) := by
  simp only [isInc, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro (h | ⟨e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, Or.inl ⟨h1, h2⟩⟩
    · exact Or.inr ⟨e, he, Or.inr ⟨h2, h1⟩⟩
  · rintro (h | ⟨e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, Or.inl ⟨h1, h2⟩⟩
    · exact Or.inr ⟨e, he, Or.inr ⟨h2, h1⟩⟩

def staticGridPts (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap (fun j => shiftPts (j + 1) 0 topPts) ++
  (List.range m).flatMap (fun j => shiftPts (j + 1) (m + 1) botPts) ++
  (List.range m).flatMap (fun i => shiftPts 0 (i + 1) leftPts) ++
  (List.range m).flatMap (fun i => shiftPts (m + 1) (i + 1) rightPts) ++
  (List.range m).flatMap (fun i =>
    (List.range m).flatMap (fun j => shiftPts (j + 1) (i + 1) tileBasePts))

def toggleGridPts (m : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range m).flatMap (fun i =>
    (List.range m).flatMap (fun j =>
      if isInc E i j then [] else shiftPts (j + 1) (i + 1) tileTogPts))

def gridPts (m : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  staticGridPts m ++ toggleGridPts m E

def checkRangeKeepN : Option (ℕ × List (ℕ × ℕ) × ℕ) → Option (List (ℕ × ℕ) × ℕ × ℕ)
  | none => none
  | some (n, E, p) =>
    if E.all (fun e => decide (e.1 < n) && decide (e.2 < n)) then some (E, p, n) else none

def checkDeg6 : Option (List (ℕ × ℕ) × ℕ × ℕ) → Option (List (ℕ × ℕ) × ℕ × ℕ)
  | none => none
  | some (E, p, n) =>
    if E.all (fun e => decide (deg E e.1 ≤ 6) && decide (deg E e.2 ≤ 6)) then some (E, p, n) else none

def buildU2 : Option (List (ℕ × ℕ) × ℕ × ℕ) → Option (List ℕ × List (ℕ × ℕ) × ℕ × ℕ)
  | none => none
  | some (E, p, n) => some (activeVerts E, E, p, n)

def compress2 : Option (List ℕ × List (ℕ × ℕ) × ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ) × ℕ × ℕ)
  | none => none
  | some (U, E, p, n) => some (U.length, E.map (fun e => (idxOf U e.1, idxOf U e.2)), p, n)

inductive GridJob
  | noInst
  | yesInst
  | grid (m : ℕ) (E : List (ℕ × ℕ)) (p : ℕ)

def adjustBudget : Option (ℕ × List (ℕ × ℕ) × ℕ × ℕ) → GridJob
  | none => .noInst
  | some (m, E, p, n) =>
    if n ≤ p then .yesInst
    else if p + m < n then .noInst
    else .grid m E (p + m - n)

def computeOutBudget : GridJob → GridJob
  | .noInst => .noInst
  | .yesInst => .yesInst
  | .grid m E p => .grid m E (p + 298 * m * m + 14 * m)

inductive GridJob2
  | noInst
  | yesInst
  | gridPtsOnly (m : ℕ) (tog : List (ℕ × ℕ)) (pOut : ℕ)

def emitToggles : GridJob → GridJob2
  | .noInst => .noInst
  | .yesInst => .yesInst
  | .grid m E pOut => .gridPtsOnly m (toggleGridPts m E) pOut

def emitStaticGrid : GridJob2 → List (ℕ × ℕ) × ℕ
  | .noInst => ([(0, 0)], 0)
  | .yesInst => ([], 0)
  | .gridPtsOnly m tog pOut => (staticGridPts m ++ tog, pOut)

def enc2Fn (pts : List (ℤ × ℤ)) (p : ℕ) : List Bool :=
  encodeList (fun q : ℤ × ℤ => encodeInt q.1 ++ encodeInt q.2) pts ++ encodeNat p

def emitEnc2 : List (ℕ × ℕ) × ℕ → List Bool
  | (pts, p) => enc2Fn (pts.map toIntPt) p

def G2 : List Bool → List Bool :=
  emitEnc2 ∘ emitStaticGrid ∘ emitToggles ∘ computeOutBudget ∘ adjustBudget ∘ compress2 ∘ buildU2 ∘ checkDeg6 ∘ checkRangeKeepN ∘ parseInst

/-! #### Lemma 1A: Dominating set compression (`compress_ds_iff`) -/

def HasDS (n : ℕ) (E : List (ℕ × ℕ)) (p : ℕ) : Prop :=
  ∃ D : List ℕ, D.length ≤ p ∧ (∀ v ∈ D, v < n) ∧
    ∀ v : ℕ, v < n → (v ∈ D ∨ ∃ e ∈ E, (e.1 = v ∧ e.2 ∈ D) ∨ (e.2 = v ∧ e.1 ∈ D))

theorem deg6_all_iff (E : List (ℕ × ℕ)) (n : ℕ) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (∀ v : ℕ, v < n → deg E v ≤ 6) ↔
      E.all (fun e => decide (deg E e.1 ≤ 6) && decide (deg E e.2 ≤ 6)) = true := by
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h e he
    exact ⟨h e.1 (hE e he).1, h e.2 (hE e he).2⟩
  · intro h v hv
    by_cases hmem : ∃ e ∈ E, e.1 = v ∨ e.2 = v
    · obtain ⟨e, he, h1 | h2⟩ := hmem
      · rw [← h1]; exact (h e he).1
      · rw [← h2]; exact (h e he).2
    · unfold deg
      have hempty : E.filter (fun e => decide (e.1 = v ∨ e.2 = v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        simp only [decide_eq_true_eq]
        intro hdisj
        exact hmem ⟨e, he, hdisj⟩
      rw [hempty]; simp

theorem activeVerts_length_le (n : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (activeVerts E).length ≤ n := by
  have hsub : (activeVerts E).toFinset ⊆ Finset.range n := by
    intro v hv
    rw [List.mem_toFinset, mem_activeVerts_iff] at hv
    rw [Finset.mem_range]
    obtain ⟨e, he, h1 | h2⟩ := hv
    · rw [← h1]; exact (hE e he).1
    · rw [← h2]; exact (hE e he).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, List.toFinset_card_of_nodup (activeVerts_nodup E)] at hcard
  exact hcard

theorem hasDS_of_le (n p : ℕ) (E : List (ℕ × ℕ)) (hnp : n ≤ p) : HasDS n E p := by
  refine ⟨List.range n, by simp [hnp], fun v hv => by simpa using hv, fun v hv => Or.inl (by simpa using hv)⟩

theorem not_hasDS_of_lt (n p : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hlt : p + (activeVerts E).length < n) : ¬ HasDS n E p := by
  rintro ⟨D, hDlen, _, hDdom⟩
  set U := activeVerts E
  have hsub : (Finset.range n) \ U.toFinset ⊆ D.toFinset := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset] at hv
    rw [List.mem_toFinset]
    rcases hDdom v hv.1 with h1 | ⟨e, he, ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · exact h1
    · exact absurd ((mem_activeVerts_iff E v).2 ⟨e, he, Or.inl h1⟩) hv.2
    · exact absurd ((mem_activeVerts_iff E v).2 ⟨e, he, Or.inr h2⟩) hv.2
  have hUsub : U.toFinset ⊆ Finset.range n := by
    intro v hv
    rw [List.mem_toFinset, mem_activeVerts_iff] at hv
    rw [Finset.mem_range]
    obtain ⟨e, he, h1 | h2⟩ := hv
    · rw [← h1]; exact (hE e he).1
    · rw [← h2]; exact (hE e he).2
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_eq_left.2 hUsub, Finset.card_range,
    List.toFinset_card_of_nodup (activeVerts_nodup E)] at hc1
  have hc2 : D.toFinset.card ≤ D.length := List.toFinset_card_le D
  have hmle : U.length ≤ n := activeVerts_length_le n E hE
  change n - U.length ≤ D.toFinset.card at hc1
  omega

theorem compress_ds_iff (n p : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hge : n ≤ p + (activeVerts E).length) :
    HasDS n E p ↔ HasDS (activeVerts E).length (E.map (fun e => (idxOf (activeVerts E) e.1, idxOf (activeVerts E) e.2)))
      (p + (activeVerts E).length - n) := by
  set U := activeVerts E
  set E' := E.map (fun e => (idxOf U e.1, idxOf U e.2))
  have hUnd : U.Nodup := activeVerts_nodup E
  have hUsub : U.toFinset ⊆ Finset.range n := by
    intro v hv
    rw [List.mem_toFinset, mem_activeVerts_iff] at hv
    rw [Finset.mem_range]
    obtain ⟨e, he, h1 | h2⟩ := hv
    · rw [← h1]; exact (hE e he).1
    · rw [← h2]; exact (hE e he).2
  have hmle : U.length ≤ n := activeVerts_length_le n E hE
  constructor
  · rintro ⟨D, hDlen, _, hDdom⟩
    set S := D.toFinset
    have hiso : (Finset.range n) \ U.toFinset ⊆ S \ U.toFinset := by
      intro v hv
      rw [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset] at hv
      rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
      refine ⟨?_, hv.2⟩
      rcases hDdom v hv.1 with h1 | ⟨e, he, ⟨h1, _⟩ | ⟨h2, _⟩⟩
      · exact h1
      · exact absurd ((mem_activeVerts_iff E v).2 ⟨e, he, Or.inl h1⟩) hv.2
      · exact absurd ((mem_activeVerts_iff E v).2 ⟨e, he, Or.inr h2⟩) hv.2
    have hcard_iso : n - U.length ≤ (S \ U.toFinset).card := by
      have hc := Finset.card_le_card hiso
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hUsub, Finset.card_range,
        List.toFinset_card_of_nodup hUnd] at hc
      exact hc
    have hsplit : (S ∩ U.toFinset).card + (S \ U.toFinset).card = S.card :=
      Finset.card_inter_add_card_sdiff S U.toFinset
    have hScard : S.card ≤ p := le_trans (List.toFinset_card_le D) hDlen
    let D' := (S ∩ U.toFinset).toList.map (idxOf U)
    refine ⟨D', ?_, ?_, ?_⟩
    · simp only [D', List.length_map, Finset.length_toList]; omega
    · intro i hi
      simp only [D', List.mem_map, Finset.mem_toList, Finset.mem_inter, List.mem_toFinset] at hi
      obtain ⟨v, ⟨_, hvU⟩, rfl⟩ := hi
      exact idxOf_lt_length hvU
    · intro i hi
      set v := U[i]
      have hvU : v ∈ U := List.getElem_mem hi
      have hvn : v < n := Finset.mem_range.1 (hUsub (List.mem_toFinset.2 hvU))
      have hidx_v : idxOf U v = i := idxOf_getElem hUnd hi
      rcases hDdom v hvn with hvD | ⟨e, he, ⟨he1, he2⟩ | ⟨he2, he1⟩⟩
      · left
        simp only [D', List.mem_map, Finset.mem_toList, Finset.mem_inter, List.mem_toFinset]
        exact ⟨v, ⟨List.mem_toFinset.2 hvD, hvU⟩, hidx_v⟩
      · right
        have huU : e.2 ∈ U := (mem_activeVerts_iff E e.2).2 ⟨e, he, Or.inr rfl⟩
        refine ⟨(idxOf U e.1, idxOf U e.2), List.mem_map.2 ⟨e, he, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
        · rw [he1, hidx_v]
        · simp only [D', List.mem_map, Finset.mem_toList, Finset.mem_inter, List.mem_toFinset]
          exact ⟨e.2, ⟨List.mem_toFinset.2 he2, huU⟩, rfl⟩
      · right
        have huU : e.1 ∈ U := (mem_activeVerts_iff E e.1).2 ⟨e, he, Or.inl rfl⟩
        refine ⟨(idxOf U e.1, idxOf U e.2), List.mem_map.2 ⟨e, he, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
        · rw [he2, hidx_v]
        · simp only [D', List.mem_map, Finset.mem_toList, Finset.mem_inter, List.mem_toFinset]
          exact ⟨e.1, ⟨List.mem_toFinset.2 he1, huU⟩, rfl⟩
  · rintro ⟨D', hD'len, hD'rng, hD'dom⟩
    let isoList := ((Finset.range n) \ U.toFinset).toList
    let D := D'.map (fun i => U.getD i 0) ++ isoList
    refine ⟨D, ?_, ?_, ?_⟩
    · simp only [D, isoList, List.length_append, List.length_map, Finset.length_toList,
        Finset.card_sdiff, Finset.inter_eq_left.2 hUsub, Finset.card_range,
        List.toFinset_card_of_nodup hUnd]
      omega
    · intro v hv
      simp only [D, isoList, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_sdiff,
        Finset.mem_range] at hv
      rcases hv with ⟨i, hi, rfl⟩ | ⟨hvn, _⟩
      · have hilt : i < U.length := hD'rng i hi
        have hget : U.getD i 0 = U[i] := by simp [List.getD_eq_getElem?_getD, hilt]
        rw [hget]
        exact Finset.mem_range.1 (hUsub (List.mem_toFinset.2 (List.getElem_mem hilt)))
      · exact hvn
    · intro v hvn
      by_cases hvU : v ∈ U
      · have hi : idxOf U v < U.length := idxOf_lt_length hvU
        rcases hD'dom (idxOf U v) hi with h1 | ⟨e', he', ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
        · left
          simp only [D, List.mem_append, List.mem_map]
          left
          refine ⟨idxOf U v, h1, ?_⟩
          simp [List.getD_eq_getElem?_getD, hi, getElem_idxOf hvU]
        · right
          simp only [E', List.mem_map] at he'
          obtain ⟨e, he, rfl⟩ := he'
          have he1U : e.1 ∈ U := (mem_activeVerts_iff E e.1).2 ⟨e, he, Or.inl rfl⟩
          have he2U : e.2 ∈ U := (mem_activeVerts_iff E e.2).2 ⟨e, he, Or.inr rfl⟩
          have he1v : e.1 = v := (idxOf_eq_iff he1U hvU).1 h1
          have hi2 : idxOf U e.2 < U.length := idxOf_lt_length he2U
          refine ⟨e, he, Or.inl ⟨he1v, ?_⟩⟩
          simp only [D, List.mem_append, List.mem_map]
          left
          refine ⟨idxOf U e.2, h2, ?_⟩
          simp [List.getD_eq_getElem?_getD, hi2, getElem_idxOf he2U]
        · right
          simp only [E', List.mem_map] at he'
          obtain ⟨e, he, rfl⟩ := he'
          have he1U : e.1 ∈ U := (mem_activeVerts_iff E e.1).2 ⟨e, he, Or.inl rfl⟩
          have he2U : e.2 ∈ U := (mem_activeVerts_iff E e.2).2 ⟨e, he, Or.inr rfl⟩
          have he2v : e.2 = v := (idxOf_eq_iff he2U hvU).1 h2
          have hi1 : idxOf U e.1 < U.length := idxOf_lt_length he1U
          refine ⟨e, he, Or.inr ⟨he2v, ?_⟩⟩
          simp only [D, List.mem_append, List.mem_map]
          left
          refine ⟨idxOf U e.1, h1, ?_⟩
          simp [List.getD_eq_getElem?_getD, hi1, getElem_idxOf he1U]
      · left
        simp only [D, isoList, List.mem_append, Finset.mem_toList, Finset.mem_sdiff,
          Finset.mem_range, List.mem_toFinset]
        exact Or.inr ⟨hvn, hvU⟩

/-! #### Lemma 1B: `GridDSNat` bridge and Master Theorem (`GridVC.ds_iff_vc`) -/

def GridDSNat (pts : List (ℕ × ℕ)) (p : ℕ) : Prop :=
  ∃ D : Finset (ℕ × ℕ), D.card ≤ p ∧ (∀ q ∈ D, q ∈ pts) ∧
    ∀ q ∈ pts, ∃ d ∈ D, l1Nat q d ≤ 1

theorem gridDSNat_iff_fin (pts : List (ℕ × ℕ)) (hnd : pts.Nodup) (p : ℕ) :
    GridDSNat pts p ↔
      ∃ D : Finset (Fin (pts.map toIntPt).length), D.card ≤ p ∧
        ∀ i : Fin (pts.map toIntPt).length, ∃ j ∈ D,
          (((pts.map toIntPt).get i).1 - ((pts.map toIntPt).get j).1).natAbs +
          (((pts.map toIntPt).get i).2 - ((pts.map toIntPt).get j).2).natAbs ≤ 1 := by
  have hlen : (pts.map toIntPt).length = pts.length := List.length_map _
  constructor
  · rintro ⟨D, hDcard, hDmem, hDdom⟩
    let f : Fin (pts.map toIntPt).length → ℕ × ℕ := fun i => pts[i.1]'(by omega)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 : (⟨i.1, by omega⟩ : Fin pts.length) = ⟨j.1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.1 hnd) hij
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    let Df : Finset (Fin (pts.map toIntPt).length) := Finset.univ.filter (fun i => f i ∈ D)
    refine ⟨Df, ?_, ?_⟩
    · have hsub : Df.image f ⊆ D := by
        intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨i, hi, rfl⟩ := hq
        exact (Finset.mem_filter.1 hi).2
      rw [← Finset.card_image_of_injective Df hf_inj]
      exact le_trans (Finset.card_le_card hsub) hDcard
    · intro i
      have hmem : f i ∈ pts := List.getElem_mem (by omega)
      obtain ⟨d, hdD, hdist⟩ := hDdom (f i) hmem
      have hdmem : d ∈ pts := hDmem d hdD
      obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hdmem
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · simp only [Df, Finset.mem_filter, Finset.mem_univ, true_and, f]
        rwa [hkd]
      · simp only [List.get_eq_getElem, List.getElem_map]
        rw [l1Int_eq_l1Nat]
        simpa [f, hkd] using hdist
  · rintro ⟨Df, hDfcard, hDfdom⟩
    let f : Fin (pts.map toIntPt).length → ℕ × ℕ := fun i => pts[i.1]'(by omega)
    let D : Finset (ℕ × ℕ) := Df.image f
    refine ⟨D, le_trans Finset.card_image_le hDfcard, ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨i, _, rfl⟩ := hq
      exact List.getElem_mem (by omega)
    · intro q hq
      obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem hq
      obtain ⟨j, hjDf, hdist⟩ := hDfdom ⟨k, by omega⟩
      refine ⟨f j, Finset.mem_image_of_mem f hjDf, ?_⟩
      simp only [List.get_eq_getElem, List.getElem_map] at hdist
      rw [l1Int_eq_l1Nat] at hdist
      simpa [f, hkq] using hdist

structure GridVC (pts : List (ℕ × ℕ)) where
  verts : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))
  edges : List ((ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ))
  hcover : ∀ q ∈ pts, (∃ v ∈ verts, q = v.1 ∨ q = v.2.1 ∨ q = v.2.2) ∨ (∃ e ∈ edges, q ∈ e.2.2)
  hvert_mem : ∀ v ∈ verts, v.1 ∈ pts ∧ v.2.1 ∈ pts ∧ v.2.2 ∈ pts
  hvert_adj : ∀ v ∈ verts, l1Nat v.1 v.2.1 = 1 ∧ l1Nat v.2.1 v.2.2 = 1
  htail_iso : ∀ v ∈ verts, ∀ q ∈ pts, l1Nat v.2.2 q ≤ 1 → q = v.2.1 ∨ q = v.2.2
  hedge_ends : ∀ e ∈ edges, (∃ v ∈ verts, e.1 = v.1) ∧ (∃ v ∈ verts, e.2.1 = v.1)
  hedge_mem : ∀ e ∈ edges, (∀ q ∈ e.2.2, q ∈ pts) ∧ e.2.2.length % 3 = 1
  hedge_adj : ∀ e ∈ edges, ∀ k : ℕ, (hk : k < e.2.2.length) →
    l1Nat (if h0 : k = 0 then e.1 else e.2.2[k - 1]'(by omega)) (e.2.2[k]'hk) = 1 ∧
    l1Nat (e.2.2[k]'hk) (if h1 : k + 1 < e.2.2.length then e.2.2[k + 1]'h1 else e.2.1) = 1
  hedge_iso : ∀ e ∈ edges, ∀ k : ℕ, (hk : k < e.2.2.length) → ∀ q ∈ pts,
    l1Nat (e.2.2[k]'hk) q ≤ 1 →
    q = (if h0 : k = 0 then e.1 else e.2.2[k - 1]'(by omega)) ∨
    q = e.2.2[k]'hk ∨
    q = (if h1 : k + 1 < e.2.2.length then e.2.2[k + 1]'h1 else e.2.1)
  hdisj : (verts.flatMap (fun v => [v.1, v.2.1, v.2.2]) ++ edges.flatMap (fun e => e.2.2)).Nodup

def GridVC.tSum {pts : List (ℕ × ℕ)} (G : GridVC pts) : ℕ :=
  (G.edges.map (fun e => e.2.2.length / 3)).sum

def GridVC.HasVC {pts : List (ℕ × ℕ)} (G : GridVC pts) (k : ℕ) : Prop :=
  ∃ C : Finset (ℕ × ℕ), C.card ≤ k ∧ (∀ c ∈ C, ∃ v ∈ G.verts, c = v.1) ∧
    ∀ e ∈ G.edges, e.1 ∈ C ∨ e.2.1 ∈ C

/-! Helpers for disjoint Finset card lower/upper bounds on Lists -/

theorem card_filter_le_sum_flatMap {α : Type} [DecidableEq α] (S : Finset α) :
    ∀ (L : List (List α)), (L.flatten).Nodup →
      (L.map (fun B => (S ∩ B.toFinset).card)).sum ≤ (S ∩ (L.flatten).toFinset).card
  | [], _ => by simp
  | B :: R, hnd => by
    simp only [List.flatten_cons, List.map_cons, List.sum_cons, List.toFinset_append] at hnd ⊢
    rw [List.nodup_append] at hnd
    have hdisj : Disjoint (S ∩ B.toFinset) (S ∩ (R.flatten).toFinset) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_inter, List.mem_toFinset] at hx1 hx2
      exact hnd.2.2 x hx1.2 x hx2.2 rfl
    have hunion : (S ∩ B.toFinset) ∪ (S ∩ (R.flatten).toFinset) = S ∩ (B.toFinset ∪ (R.flatten).toFinset) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]; tauto
    have ih := card_filter_le_sum_flatMap S R hnd.2.1
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
    omega

theorem flatMap_eq_flatten_map {α β : Type} (f : α → List β) (L : List α) :
    L.flatMap f = (L.map f).flatten := by
  induction L with
  | nil => rfl
  | cons a r ih => simp [ih]

theorem card_union_list_le {α : Type} [DecidableEq α] :
    ∀ (L : List (Finset α)), (L.foldr (· ∪ ·) (∅ : Finset α)).card ≤ (L.map Finset.card).sum
  | [] => by simp
  | A :: R => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have h1 := Finset.card_union_le A (R.foldr (· ∪ ·) (∅ : Finset α))
    have ih := card_union_list_le R
    omega

theorem mem_foldr_union {α : Type} [DecidableEq α] (x : α) :
    ∀ (L : List (Finset α)), x ∈ L.foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ A ∈ L, x ∈ A
  | [] => by simp
  | A :: R => by
    simp only [List.foldr_cons, Finset.mem_union, mem_foldr_union x R, List.mem_cons]
    constructor
    · rintro (h | ⟨B, hB, hx⟩)
      · exact ⟨A, Or.inl rfl, h⟩
      · exact ⟨B, Or.inr hB, hx⟩
    · rintro ⟨B, rfl | hB, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨B, hB, hx⟩

-- Forward pick on an edge path of length 3*t + 1
def edgeDomPick (ips : List (ℕ × ℕ)) (uIn : Bool) : Finset (ℕ × ℕ) :=
  ((List.range (ips.length / 3)).map (fun r =>
    if uIn then ips.getD (3 * r + 2) (0, 0) else ips.getD (3 * r + 1) (0, 0))).toFinset

theorem edgeDomPick_card (ips : List (ℕ × ℕ)) (uIn : Bool) :
    (edgeDomPick ips uIn).card ≤ ips.length / 3 := by
  unfold edgeDomPick
  exact le_trans (List.toFinset_card_le _) (by simp)

theorem edgeDomPick_mem (ips : List (ℕ × ℕ)) (hlen : ips.length % 3 = 1) (uIn : Bool)
    (q : ℕ × ℕ) (hq : q ∈ edgeDomPick ips uIn) : q ∈ ips := by
  unfold edgeDomPick at hq
  rw [List.mem_toFinset, List.mem_map] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  rw [List.mem_range] at hr
  cases uIn
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hk : 3 * r + 1 < ips.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  · simp only [↓reduceIte]
    have hk : 3 * r + 2 < ips.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk

theorem edgeDomPick_dom (u v : ℕ × ℕ) (ips : List (ℕ × ℕ)) (hlen : ips.length % 3 = 1)
    (hadj : ∀ k : ℕ, (hk : k < ips.length) →
      l1Nat (if h0 : k = 0 then u else ips[k - 1]'(by omega)) (ips[k]'hk) = 1 ∧
      l1Nat (ips[k]'hk) (if h1 : k + 1 < ips.length then ips[k + 1]'h1 else v) = 1)
    (uIn : Bool) (q : ℕ × ℕ) (hq : q ∈ ips) :
    ∃ d, (d = (if uIn then u else v) ∨ d ∈ edgeDomPick ips uIn) ∧ l1Nat q d ≤ 1 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  set t := ips.length / 3
  have ht : ips.length = 3 * t + 1 := by omega
  cases uIn
  · -- v is in C! Pick indices 3*r + 1 for r < t.
    by_cases hlast : k = 3 * t
    · refine ⟨v, Or.inl rfl, ?_⟩
      have h2 := (hadj k hk).2
      have hnot : ¬ (k + 1 < ips.length) := by omega
      simp only [hnot, ↓reduceDIte] at h2
      omega
    · set r := k / 3
      have hr : r < t := by omega
      have hidx : 3 * r + 1 < ips.length := by omega
      have hmem : ips[3 * r + 1]'hidx ∈ edgeDomPick ips false := by
        unfold edgeDomPick
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨r, List.mem_range.2 hr, ?_⟩
        simp [List.getD_eq_getElem?_getD, hidx]
      refine ⟨ips[3 * r + 1]'hidx, Or.inr hmem, ?_⟩
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · have heq : 3 * r + 1 = k + 1 := by omega
        have h2 := (hadj k hk).2
        have hlt : k + 1 < ips.length := by omega
        simp only [hlt, ↓reduceDIte] at h2
        have : ips[3 * r + 1]'hidx = ips[k + 1]'hlt := by congr 1
        rw [this]; omega
      · have heq : 3 * r + 1 = k := by omega
        have : ips[3 * r + 1]'hidx = ips[k]'hk := by congr 1
        rw [this, l1Nat_self]; omega
      · have heq : 3 * r + 1 = k - 1 := by omega
        have h1 := (hadj k hk).1
        have hne : k ≠ 0 := by omega
        simp only [hne, ↓reduceDIte] at h1
        have : ips[3 * r + 1]'hidx = ips[k - 1]'(by omega) := by congr 1
        rw [this, l1Nat_comm]; omega
  · -- u is in C! Pick indices 3*r + 2 for r < t.
    by_cases hzero : k = 0
    · refine ⟨u, Or.inl rfl, ?_⟩
      have h1 := (hadj k hk).1
      simp only [hzero, ↓reduceDIte] at h1
      rw [l1Nat_comm]; exact le_of_eq (by simpa [hzero] using h1)
    · set r := (k - 1) / 3
      have hr : r < t := by omega
      have hidx : 3 * r + 2 < ips.length := by omega
      have hmem : ips[3 * r + 2]'hidx ∈ edgeDomPick ips true := by
        unfold edgeDomPick
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨r, List.mem_range.2 hr, ?_⟩
        simp [List.getD_eq_getElem?_getD, hidx]
      refine ⟨ips[3 * r + 2]'hidx, Or.inr hmem, ?_⟩
      have hmod : (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · have heq : 3 * r + 2 = k + 1 := by omega
        have h2 := (hadj k hk).2
        have hlt : k + 1 < ips.length := by omega
        simp only [hlt, ↓reduceDIte] at h2
        have : ips[3 * r + 2]'hidx = ips[k + 1]'hlt := by congr 1
        rw [this]; omega
      · have heq : 3 * r + 2 = k := by omega
        have : ips[3 * r + 2]'hidx = ips[k]'hk := by congr 1
        rw [this, l1Nat_self]; omega
      · have heq : 3 * r + 2 = k - 1 := by omega
        have h1 := (hadj k hk).1
        simp only [hzero, ↓reduceDIte] at h1
        have : ips[3 * r + 2]'hidx = ips[k - 1]'(by omega) := by congr 1
        rw [this, l1Nat_comm]; omega

-- Backward lower bounds on an edge path using k/3 and (k+1)/3 partitions!
theorem edge_dom_lower_t (pts : List (ℕ × ℕ)) (D : Finset (ℕ × ℕ))
    (hDmem : ∀ d ∈ D, d ∈ pts) (hDdom : ∀ q ∈ pts, ∃ d ∈ D, l1Nat q d ≤ 1)
    (u v : ℕ × ℕ) (ips : List (ℕ × ℕ)) (hnd : ips.Nodup)
    (hmem : ∀ q ∈ ips, q ∈ pts) (hlen : ips.length % 3 = 1)
    (hiso : ∀ k : ℕ, (hk : k < ips.length) → ∀ q ∈ pts, l1Nat (ips[k]'hk) q ≤ 1 →
      q = (if h0 : k = 0 then u else ips[k - 1]'(by omega)) ∨
      q = ips[k]'hk ∨
      q = (if h1 : k + 1 < ips.length then ips[k + 1]'h1 else v)) :
    ips.length / 3 ≤ (D ∩ ips.toFinset).card := by
  set t := ips.length / 3
  -- Map each element d ∈ D ∩ ips.toFinset to (idx / 3) via a surjection onto Finset.range t!
  let idxFn : ℕ × ℕ → ℕ := fun q => (ips.idxOf q) / 3
  have hsub : Finset.range t ⊆ (D ∩ ips.toFinset).image idxFn := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hk : 3 * r + 1 < ips.length := by omega
    obtain ⟨d, hdD, hdist⟩ := hDdom (ips[3 * r + 1]'hk) (hmem _ (List.getElem_mem hk))
    have hcase := hiso (3 * r + 1) hk d (hDmem d hdD) hdist
    have hne0 : 3 * r + 1 ≠ 0 := by omega
    have hlt1 : (3 * r + 1) + 1 < ips.length := by omega
    simp only [hne0, hlt1, ↓reduceDIte] at hcase
    rw [Finset.mem_image]
    refine ⟨d, Finset.mem_inter.2 ⟨hdD, List.mem_toFinset.2 ?_⟩, ?_⟩
    · rcases hcase with rfl | rfl | rfl <;> exact List.getElem_mem _
    · rcases hcase with rfl | rfl | rfl
      · simp only [idxFn, List.Nodup.idxOf_getElem hnd]; omega
      · simp only [idxFn, List.Nodup.idxOf_getElem hnd]; omega
      · simp only [idxFn, List.Nodup.idxOf_getElem hnd]; omega
  calc t = (Finset.range t).card := (Finset.card_range t).symm
    _ ≤ ((D ∩ ips.toFinset).image idxFn).card := Finset.card_le_card hsub
    _ ≤ (D ∩ ips.toFinset).card := Finset.card_image_le

theorem edge_dom_lower_t_add_one (pts : List (ℕ × ℕ)) (D : Finset (ℕ × ℕ))
    (hDmem : ∀ d ∈ D, d ∈ pts) (hDdom : ∀ q ∈ pts, ∃ d ∈ D, l1Nat q d ≤ 1)
    (u v : ℕ × ℕ) (ips : List (ℕ × ℕ)) (hnd : ips.Nodup)
    (hmem : ∀ q ∈ ips, q ∈ pts) (hlen : ips.length % 3 = 1)
    (hiso : ∀ k : ℕ, (hk : k < ips.length) → ∀ q ∈ pts, l1Nat (ips[k]'hk) q ≤ 1 →
      q = (if h0 : k = 0 then u else ips[k - 1]'(by omega)) ∨
      q = ips[k]'hk ∨
      q = (if h1 : k + 1 < ips.length then ips[k + 1]'h1 else v))
    (hu : u ∉ D) (hv : v ∉ D) :
    ips.length / 3 + 1 ≤ (D ∩ ips.toFinset).card := by
  set t := ips.length / 3
  let idxFn : ℕ × ℕ → ℕ := fun q => (ips.idxOf q + 1) / 3
  have hsub : Finset.range (t + 1) ⊆ (D ∩ ips.toFinset).image idxFn := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hk : 3 * r < ips.length := by omega
    obtain ⟨d, hdD, hdist⟩ := hDdom (ips[3 * r]'hk) (hmem _ (List.getElem_mem hk))
    have hcase := hiso (3 * r) hk d (hDmem d hdD) hdist
    rw [Finset.mem_image]
    rcases hcase with h1 | h2 | h3
    · by_cases h0 : 3 * r = 0
      · simp only [h0, ↓reduceDIte] at h1; subst h1; exact absurd hdD hu
      · simp only [h0, ↓reduceDIte] at h1; subst h1
        refine ⟨_, Finset.mem_inter.2 ⟨hdD, List.mem_toFinset.2 (List.getElem_mem _)⟩, ?_⟩
        simp only [idxFn, List.Nodup.idxOf_getElem hnd]; omega
    · subst h2
      refine ⟨_, Finset.mem_inter.2 ⟨hdD, List.mem_toFinset.2 (List.getElem_mem _)⟩, ?_⟩
      simp only [idxFn, List.Nodup.idxOf_getElem hnd]; omega
    · by_cases hlt : 3 * r + 1 < ips.length
      · simp only [hlt, ↓reduceDIte] at h3; subst h3
        refine ⟨_, Finset.mem_inter.2 ⟨hdD, List.mem_toFinset.2 (List.getElem_mem _)⟩, ?_⟩
        simp only [idxFn, List.Nodup.idxOf_getElem hnd]; omega
      · simp only [hlt, ↓reduceDIte] at h3; subst h3; exact absurd hdD hv
  calc t + 1 = (Finset.range (t + 1)).card := (Finset.card_range _).symm
    _ ≤ ((D ∩ ips.toFinset).image idxFn).card := Finset.card_le_card hsub
    _ ≤ (D ∩ ips.toFinset).card := Finset.card_image_le
theorem GridVC.ds_iff_vc {pts : List (ℕ × ℕ)} (G : GridVC pts) (k : ℕ) :
    GridDSNat pts (k + G.verts.length + G.tSum) ↔ G.HasVC k := by
  classical
  constructor
  · rintro ⟨D, hDcard, hDmem, hDdom⟩
    -- Split D into disjoint regions: vPt (verts), tail {t1,t2} (verts), internal (edges)
    let vPts : List (ℕ × ℕ) := G.verts.map (fun v => v.1)
    let tailBlocks : List (List (ℕ × ℕ)) := G.verts.map (fun v => [v.2.1, v.2.2])
    let edgeBlocks : List (List (ℕ × ℕ)) := G.edges.map (fun e => e.2.2)
    have hperm : (vPts :: tailBlocks ++ edgeBlocks).flatten.Perm
        (G.verts.flatMap (fun v => [v.1, v.2.1, v.2.2]) ++ G.edges.flatMap (fun e => e.2.2)) := by
      have hv_gen : ∀ (V : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))),
          (V.map (fun v => v.1) ++ (V.map (fun v => [v.2.1, v.2.2])).flatten).Perm
            (V.flatMap (fun v => [v.1, v.2.1, v.2.2])) := by
        intro V; induction V with
        | nil => simp
        | cons v R ih =>
          simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.cons_append, List.nil_append]
          refine List.Perm.cons v.1 ?_
          have h1 : (R.map (fun v => v.1) ++ (v.2.1 :: v.2.2 :: (R.map (fun v => [v.2.1, v.2.2])).flatten)).Perm
              (v.2.1 :: v.2.2 :: (R.map (fun v => v.1) ++ (R.map (fun v => [v.2.1, v.2.2])).flatten)) := by
            have := List.perm_middle (l₁ := R.map (fun v => v.1)) (a := v.2.1)
              (l₂ := v.2.2 :: (R.map (fun v => [v.2.1, v.2.2])).flatten)
            have h2 := List.perm_middle (l₁ := R.map (fun v => v.1)) (a := v.2.2)
              (l₂ := (R.map (fun v => [v.2.1, v.2.2])).flatten)
            exact this.trans (List.Perm.cons v.2.1 h2)
          exact h1.trans (List.Perm.cons v.2.1 (List.Perm.cons v.2.2 ih))
      have hv : (vPts ++ tailBlocks.flatten).Perm (G.verts.flatMap (fun v => [v.1, v.2.1, v.2.2])) :=
        hv_gen G.verts
      simp only [List.flatten_cons, List.flatten_append, List.append_assoc]
      have he : edgeBlocks.flatten = G.edges.flatMap (fun e => e.2.2) :=
        (flatMap_eq_flatten_map (fun e => e.2.2) G.edges).symm
      rw [← List.append_assoc, he]
      exact hv.append_right _
    have hallNd : (vPts :: tailBlocks ++ edgeBlocks).flatten.Nodup :=
      hperm.nodup_iff.2 G.hdisj
    have hsumLe := card_filter_le_sum_flatMap D (vPts :: tailBlocks ++ edgeBlocks) hallNd
    have hDle : (D ∩ ((vPts :: tailBlocks ++ edgeBlocks).flatten).toFinset).card ≤ D.card :=
      Finset.card_le_card Finset.inter_subset_left
    -- Every tail block has >= 1 in D
    have htail_ge : ∀ v ∈ G.verts, 1 ≤ (D ∩ ([v.2.1, v.2.2] : List (ℕ × ℕ)).toFinset).card := by
      intro v hv
      obtain ⟨d, hdD, hdist⟩ := hDdom v.2.2 (G.hvert_mem v hv).2.2
      have hcase := G.htail_iso v hv d (hDmem d hdD) hdist
      have hmem : d ∈ D ∩ ([v.2.1, v.2.2] : List (ℕ × ℕ)).toFinset := by
        rw [Finset.mem_inter, List.mem_toFinset]
        exact ⟨hdD, by simpa using hcase⟩
      exact Finset.card_pos.2 ⟨d, hmem⟩
    have htail_sum : G.verts.length ≤ (tailBlocks.map (fun B => (D ∩ B.toFinset).card)).sum := by
      have hlen : G.verts.length = (G.verts.map (fun _ => 1)).sum := by simp
      rw [hlen]
      simp only [tailBlocks, List.map_map]
      exact List.sum_le_sum (fun v hv => htail_ge v hv)
    -- Every edge block has nodup and >= t_e + (if u ∉ D ∧ v ∉ D then 1 else 0)
    have hedgesNd : (G.edges.flatMap (fun e => e.2.2)).Nodup := (List.nodup_append.1 G.hdisj).2.1
    have hedge_nd : ∀ e ∈ G.edges, e.2.2.Nodup := by
      intro e he
      rw [flatMap_eq_flatten_map] at hedgesNd
      exact (List.sublist_flatten_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)).nodup hedgesNd
    let badEdges := G.edges.filter (fun e => decide (e.1 ∉ D ∧ e.2.1 ∉ D))
    have hedge_sum : G.tSum + badEdges.length ≤ (edgeBlocks.map (fun B => (D ∩ B.toFinset).card)).sum := by
      have hbadLen : badEdges.length = (G.edges.map (fun e => if e.1 ∉ D ∧ e.2.1 ∉ D then 1 else 0)).sum := by
        have hgen : ∀ (p : ((ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)) → Prop) [DecidablePred p] (Es : List ((ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ))),
            (Es.filter (fun e => decide (p e))).length = (Es.map (fun e => if p e then 1 else 0)).sum := by
          intro p _ Es; induction Es with
          | nil => simp
          | cons e R ih =>
            by_cases hb : p e
            · simp [List.filter_cons, hb, ih] <;> omega
            · simp [List.filter_cons, hb, ih]
        exact hgen (fun e => e.1 ∉ D ∧ e.2.1 ∉ D) G.edges
      have hcomb : G.tSum + badEdges.length =
          (G.edges.map (fun e => e.2.2.length / 3 + if e.1 ∉ D ∧ e.2.1 ∉ D then 1 else 0)).sum := by
        rw [GridVC.tSum, hbadLen]
        have hgen : ∀ (Es : List ((ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ))),
            (Es.map (fun e => e.2.2.length / 3)).sum + (Es.map (fun e => if e.1 ∉ D ∧ e.2.1 ∉ D then 1 else 0)).sum =
            (Es.map (fun e => e.2.2.length / 3 + if e.1 ∉ D ∧ e.2.1 ∉ D then 1 else 0)).sum := by
          intro Es; induction Es with
          | nil => simp
          | cons e R ih => simp only [List.map_cons, List.sum_cons]; omega
        exact hgen G.edges
      rw [hcomb]
      simp only [edgeBlocks, List.map_map]
      refine List.sum_le_sum (fun e he => ?_)
      by_cases hbad : e.1 ∉ D ∧ e.2.1 ∉ D
      · simp only [hbad, ↓reduceIte, Function.comp_apply]
        exact edge_dom_lower_t_add_one pts D hDmem hDdom e.1 e.2.1 e.2.2 (hedge_nd e he)
          (G.hedge_mem e he).1 (G.hedge_mem e he).2 (G.hedge_iso e he) hbad.1 hbad.2
      · simp only [hbad, ↓reduceIte, Nat.add_zero, Function.comp_apply]
        exact edge_dom_lower_t pts D hDmem hDdom e.1 e.2.1 e.2.2 (hedge_nd e he)
          (G.hedge_mem e he).1 (G.hedge_mem e he).2 (G.hedge_iso e he)
    -- Construct Vertex Cover C = (D ∩ vPts.toFinset) ∪ (badEdges.map Prod.fst).toFinset
    let C : Finset (ℕ × ℕ) := (D ∩ vPts.toFinset) ∪ (badEdges.map Prod.fst).toFinset
    refine ⟨C, ?_, ?_, ?_⟩
    · have hc1 : C.card ≤ (D ∩ vPts.toFinset).card + badEdges.length := by
        calc C.card ≤ (D ∩ vPts.toFinset).card + (badEdges.map Prod.fst).toFinset.card := Finset.card_union_le _ _
          _ ≤ (D ∩ vPts.toFinset).card + (badEdges.map Prod.fst).length := Nat.add_le_add_left (List.toFinset_card_le _) _
          _ = (D ∩ vPts.toFinset).card + badEdges.length := by simp
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at hsumLe
      omega
    · intro c hc
      simp only [C, Finset.mem_union, Finset.mem_inter, List.mem_toFinset, List.mem_map, vPts,
        badEdges, List.mem_filter] at hc
      rcases hc with ⟨_, ⟨v, hv, rfl⟩⟩ | ⟨e, ⟨he, _⟩, rfl⟩
      · exact ⟨v, hv, rfl⟩
      · exact (G.hedge_ends e he).1
    · intro e he
      by_cases h1 : e.1 ∈ D
      · left
        simp only [C, Finset.mem_union, Finset.mem_inter, List.mem_toFinset, List.mem_map, vPts]
        left
        obtain ⟨v, hv, hve⟩ := (G.hedge_ends e he).1
        exact ⟨h1, ⟨v, hv, hve.symm⟩⟩
      · by_cases h2 : e.2.1 ∈ D
        · right
          simp only [C, Finset.mem_union, Finset.mem_inter, List.mem_toFinset, List.mem_map, vPts]
          left
          obtain ⟨v, hv, hve⟩ := (G.hedge_ends e he).2
          exact ⟨h2, ⟨v, hv, hve.symm⟩⟩
        · left
          simp only [C, Finset.mem_union, List.mem_toFinset, List.mem_map, badEdges, List.mem_filter,
            decide_eq_true_eq]
          exact Or.inr ⟨e, ⟨he, ⟨h1, h2⟩⟩, rfl⟩
  · rintro ⟨C, hCcard, hCmem, hCcov⟩
    let Dtail : Finset (ℕ × ℕ) := (G.verts.map (fun v => v.2.1)).toFinset
    let DedgeSets : List (Finset (ℕ × ℕ)) :=
      G.edges.map (fun e => edgeDomPick e.2.2 (decide (e.1 ∈ C)))
    let Dedge : Finset (ℕ × ℕ) := DedgeSets.foldr (· ∪ ·) (∅ : Finset (ℕ × ℕ))
    let D : Finset (ℕ × ℕ) := C ∪ Dtail ∪ Dedge
    refine ⟨D, ?_, ?_, ?_⟩
    · have hc1 : D.card ≤ C.card + Dtail.card + Dedge.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hc2 : Dtail.card ≤ G.verts.length :=
        le_trans (List.toFinset_card_le _) (by simp)
      have hc3 : Dedge.card ≤ G.tSum := by
        calc Dedge.card ≤ (DedgeSets.map Finset.card).sum := card_union_list_le DedgeSets
          _ = (G.edges.map (fun e => (edgeDomPick e.2.2 (decide (e.1 ∈ C))).card)).sum := by
                simp [DedgeSets, List.map_map, Function.comp_def]
          _ ≤ (G.edges.map (fun e => e.2.2.length / 3)).sum :=
                List.sum_le_sum (fun e _ => edgeDomPick_card e.2.2 _)
      omega
    · intro q hq
      simp only [D, Finset.mem_union] at hq
      rcases hq with (hqC | hqT) | hqE
      · obtain ⟨v, hv, rfl⟩ := hCmem q hqC
        exact (G.hvert_mem v hv).1
      · simp only [Dtail, List.mem_toFinset, List.mem_map] at hqT
        obtain ⟨v, hv, rfl⟩ := hqT
        exact (G.hvert_mem v hv).2.1
      · rw [mem_foldr_union] at hqE
        obtain ⟨A, hA, hqA⟩ := hqE
        simp only [DedgeSets, List.mem_map] at hA
        obtain ⟨e, he, rfl⟩ := hA
        exact (G.hedge_mem e he).1 q (edgeDomPick_mem e.2.2 (G.hedge_mem e he).2 _ q hqA)
    · intro q hq
      rcases G.hcover q hq with ⟨v, hv, rfl | rfl | rfl⟩ | ⟨e, he, hqe⟩
      · refine ⟨v.2.1, ?_, ?_⟩
        · simp only [D, Finset.mem_union, Dtail, List.mem_toFinset, List.mem_map]
          exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
        · have := (G.hvert_adj v hv).1; omega
      · refine ⟨v.2.1, ?_, ?_⟩
        · simp only [D, Finset.mem_union, Dtail, List.mem_toFinset, List.mem_map]
          exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
        · rw [l1Nat_self]; omega
      · refine ⟨v.2.1, ?_, ?_⟩
        · simp only [D, Finset.mem_union, Dtail, List.mem_toFinset, List.mem_map]
          exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
        · rw [l1Nat_comm]; have := (G.hvert_adj v hv).2; omega
      · obtain ⟨d, hd, hdist⟩ := edgeDomPick_dom e.1 e.2.1 e.2.2 (G.hedge_mem e he).2
          (G.hedge_adj e he) (decide (e.1 ∈ C)) q hqe
        refine ⟨d, ?_, hdist⟩
        rcases hd with rfl | hdPick
        · by_cases h1 : e.1 ∈ C
          · simp only [decide_eq_true h1, ↓reduceIte, D, Finset.mem_union]
            exact Or.inl (Or.inl h1)
          · have h2 : e.2.1 ∈ C := (hCcov e he).resolve_left h1
            simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, D, Finset.mem_union]
            exact Or.inl (Or.inl h2)
        · simp only [D, Finset.mem_union]
          right
          rw [mem_foldr_union]
          exact ⟨edgeDomPick e.2.2 (decide (e.1 ∈ C)), List.mem_map.2 ⟨e, he, rfl⟩, hdPick⟩

#print axioms PMedianPiece2.GridVC.ds_iff_vc

import HardnessReductions.Cycle
import HardnessReductions.Graph.EdgeList
import HardnessReductions.Graph.VertexCover.BoundedDegree
import HardnessReductions.Logic.Sat3

/-!
# 3SAT → VERTEX COVER on graphs of maximum degree at most three

Garey–Johnson–Stockmeyer's Theorem 2.6. The graph has two kinds of vertex:

* a **circuit** of two vertices `T`, `F` per *slot* — a clause index together
  with one of three positions — with all the slots carrying one variable
  chained cyclically, `F` of each to `T` of the next. The circuit of a variable
  with `m` slots is a cycle of length `2m`, whose covers of minimum size `m` are
  exactly "all the `T`s" and "all the `F`s"; that is the truth value.
* a **triangle** of three vertices per clause, one per slot, needing two of its
  three vertices in any cover. The vertex left out is joined — the connection
  edge — to the circuit vertex asserting that its slot's literal is true, so
  leaving it out forces the literal true.

With `p` clauses there are `3p` slots and `p` triangles, so a cover needs at
least `3p + 2p` vertices, and one of exactly that size exists precisely when
every clause can have a true literal. Every vertex has degree at most three:
a circuit vertex has its partner, one circuit neighbour and at most one
connection edge; a triangle vertex has its two triangle neighbours and its
connection edge.

## Three slots per clause, always

The paper assumes clauses of exactly three literals, "possibly with
duplication". Here that assumption is discharged by the *slots*: a clause always
has three of them, and a slot past the clause's width reads the clause's first
literal again. Duplication costs nothing — the duplicate gets its own circuit
slot — and it keeps the whole construction a rectangle, `Fin p × Fin 3`, with
no dependence on the widths anywhere in the vertex names.

## The junk, absorbed by the threshold

Two kinds of input are not what the construction is for: a clause of more than
three literals (the slots would silently drop the rest, which would turn an
unsatisfiable formula into a yes-instance) and an empty clause (whose slots read
nothing). Neither can be repaired locally, but neither needs to be: the *graph*
is built the same way regardless, and only the threshold is guarded. A cover
needs `5p` vertices whatever the formula looks like (`le_card_of_isVertexCover`,
which assumes nothing), so asking for `5p - 1` on junk inputs makes them
no-instances — which is right, because a formula with an over-wide clause is a
no-instance of 3SAT, and one with an empty clause is unsatisfiable.
-/

namespace Hardness

variable {V : Type*} {φ : CNF V}

/-! ## Slots

A slot is a clause index with one of three positions. It reads the literal at
that position of its clause, or the clause's first literal when the clause is
shorter — the paper's duplication, done positionally. `slotLit?` is an `Option`
because the clause may be empty; every statement of substance is about slots
that do read a literal, and `slotHolds_iff` is the bridge. -/

/-- A slot of `φ`: a clause index together with one of three positions. -/
abbrev Slot (φ : CNF V) : Type := Fin φ.length × Fin 3

/-- Every slot of `φ`, clause by clause. -/
def allSlots (φ : CNF V) : List (Slot φ) :=
  (List.finRange φ.length).flatMap fun i ↦ (List.finRange 3).map fun t ↦ (i, t)

theorem mem_allSlots (s : Slot φ) : s ∈ allSlots φ :=
  List.mem_flatMap.mpr ⟨s.1, List.mem_finRange _,
    List.mem_map.mpr ⟨s.2, List.mem_finRange _, rfl⟩⟩

theorem nodup_allSlots (φ : CNF V) : (allSlots φ).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · exact (List.nodup_finRange 3).map fun t t' h ↦ (Prod.mk.injEq .. ▸ h).2
  · refine (List.nodup_finRange _).imp_of_mem fun _ _ hne ↦ ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨t, -, rfl⟩ ⟨t', -, hc⟩
    exact hne (congrArg Prod.fst hc).symm

/-- The position of its clause that a slot reads: its own, or position zero
when the clause is shorter. -/
def slotPos (φ : CNF V) (s : Slot φ) : ℕ :=
  if s.2.1 < (φ[s.1.1]'s.1.isLt).length then s.2.1 else 0

/-- The literal a slot reads — `none` exactly for the slots of an empty
clause. -/
def slotLit? (φ : CNF V) (s : Slot φ) : Option (Literal V) :=
  (φ[s.1.1]'s.1.isLt)[slotPos φ s]?

/-- The variable a slot reads. -/
def slotVar? (φ : CNF V) (s : Slot φ) : Option V := (slotLit? φ s).map Literal.var

/-- The polarity a slot reads; `true` at a slot reading nothing. -/
def slotPol (φ : CNF V) (s : Slot φ) : Bool :=
  ((slotLit? φ s).map Literal.polarity).getD true

/-- The value an assignment gives a slot's variable; `false` at a slot reading
nothing. -/
def slotVal (φ : CNF V) (σ : V → Bool) (s : Slot φ) : Bool :=
  ((slotVar? φ s).map σ).getD false

/-- A slot's literal holds: its variable's value matches its polarity. At a slot
reading nothing this is `false = true`, so such a slot never holds — which is
the right junk convention, an empty clause being unsatisfiable. -/
def SlotHolds (φ : CNF V) (σ : V → Bool) (s : Slot φ) : Prop :=
  slotVal φ σ s = slotPol φ s

instance (φ : CNF V) (σ : V → Bool) (s : Slot φ) : Decidable (SlotHolds φ σ s) := by
  unfold SlotHolds
  infer_instance

/-- A slot of a nonempty clause reads a literal of that clause. -/
theorem exists_slotLit? {s : Slot φ} (h : 0 < (φ[s.1.1]'s.1.isLt).length) :
    ∃ l, slotLit? φ s = some l ∧ l ∈ (φ[s.1.1]'s.1.isLt) := by
  have hlt : slotPos φ s < (φ[s.1.1]'s.1.isLt).length := by
    unfold slotPos
    split <;> omega
  exact ⟨_, List.getElem?_eq_getElem hlt, List.getElem_mem hlt⟩

/-- A position inside its clause is read by the slot of that position. -/
theorem slotLit?_mk {i : Fin φ.length} {j : ℕ} (h3 : j < 3)
    (hj : j < (φ[i.1]'i.isLt).length) :
    slotLit? φ (i, ⟨j, h3⟩) = some ((φ[i.1]'i.isLt)[j]'hj) := by
  have h : slotPos φ (i, ⟨j, h3⟩) = j := if_pos hj
  unfold slotLit?
  rw [h]
  exact List.getElem?_eq_getElem hj

/-- **The bridge**: at a slot that reads a literal, holding is that literal's
holding. -/
theorem slotHolds_iff {σ : V → Bool} {s : Slot φ} {l : Literal V}
    (h : slotLit? φ s = some l) : SlotHolds φ σ s ↔ l.Holds σ := by
  unfold SlotHolds slotVal slotVar? slotPol Literal.Holds
  rw [h]
  simp

/-- Slots reading the same variable get the same value. -/
theorem slotVal_congr {σ : V → Bool} {s s' : Slot φ}
    (h : slotVar? φ s = slotVar? φ s') : slotVal φ σ s = slotVal φ σ s' := by
  unfold slotVal
  rw [h]

/-! ## The groups

The slots reading one variable, in the order `allSlots` lists them. Their
`finRotate` cycle is the variable's circuit. -/

variable [DecidableEq V]

/-- The slots reading variable `u`. -/
def slotsOf (φ : CNF V) (u : V) : List (Slot φ) :=
  (allSlots φ).filter fun s ↦ decide (slotVar? φ s = some u)

theorem mem_slotsOf {u : V} {s : Slot φ} : s ∈ slotsOf φ u ↔ slotVar? φ s = some u := by
  rw [slotsOf, List.mem_filter]
  simp [mem_allSlots]

theorem nodup_slotsOf (φ : CNF V) (u : V) : (slotsOf φ u).Nodup :=
  (nodup_allSlots φ).filter _

/-- The variables the slots read, without duplicates: the groups the
construction builds a circuit for. Not `cnfVars`: what matters here is what the
*slots* read, which on an over-wide clause is less than what the formula
contains — and the certificate computes this list from its slot table, so the
two layers agree by construction. -/
def slotKeys (φ : CNF V) : List V := ((allSlots φ).filterMap (slotVar? φ)).dedup

theorem nodup_slotKeys (φ : CNF V) : (slotKeys φ).Nodup := List.nodup_dedup _

/-- The variable a slot reads is one of the keys — so the slot lies in a group
the construction actually builds a circuit for. -/
theorem mem_slotKeys_of_slotVar? {s : Slot φ} {u : V} (h : slotVar? φ s = some u) :
    u ∈ slotKeys φ := by
  rw [slotKeys, List.mem_dedup, List.mem_filterMap]
  exact ⟨s, mem_allSlots s, h⟩

/-! ## The vertices and the edges -/

/-- A vertex of the gadget: a circuit vertex — a slot with a polarity — or a
clause vertex, one per slot. -/
abbrev VcVtx (φ : CNF V) : Type := (Slot φ × Bool) ⊕ Slot φ

/-- The circuit vertex of a slot at a polarity: GJS's `T` and `F`. -/
def circVtx (φ : CNF V) (s : Slot φ) (b : Bool) : VcVtx φ := Sum.inl (s, b)

/-- The clause vertex of a slot: GJS's `V`. -/
def clauseVtx (φ : CNF V) (s : Slot φ) : VcVtx φ := Sum.inr s

omit [DecidableEq V] in
@[simp] theorem circVtx_inj {s s' : Slot φ} {b b' : Bool} :
    circVtx φ s b = circVtx φ s' b' ↔ s = s' ∧ b = b' := by
  simp [circVtx, Prod.ext_iff]

omit [DecidableEq V] in
@[simp] theorem clauseVtx_inj {s s' : Slot φ} :
    clauseVtx φ s = clauseVtx φ s' ↔ s = s' := by simp [clauseVtx]

omit [DecidableEq V] in
@[simp] theorem circVtx_ne_clauseVtx {s s' : Slot φ} {b : Bool} :
    circVtx φ s b ≠ clauseVtx φ s' := by simp [circVtx, clauseVtx]

omit [DecidableEq V] in
@[simp] theorem clauseVtx_ne_circVtx {s s' : Slot φ} {b : Bool} :
    clauseVtx φ s' ≠ circVtx φ s b := by simp [circVtx, clauseVtx]

/-- The circuit of variable `u`: its slots chained cyclically, the `false`
vertex of each joined to the `true` vertex of the next. A variable with a single
slot gives a single entry, which duplicates that slot's own pair — harmless,
`ofEdgeList` collapsing it. -/
def linkBlock (φ : CNF V) (u : V) : List (VcVtx φ × VcVtx φ) :=
  List.ofFn fun i : Fin (slotsOf φ u).length ↦
    (circVtx φ ((slotsOf φ u)[i.1]'i.isLt) false,
      circVtx φ ((slotsOf φ u)[(finRotate _ i).1]'(finRotate _ i).isLt) true)

/-- The edges of the gadget, in four families: a slot's two polarities, the
circuits, the clause triangles, and the connection edges. -/
def vcEdges (φ : CNF V) : List (VcVtx φ × VcVtx φ) :=
  (allSlots φ).map (fun s ↦ (circVtx φ s true, circVtx φ s false)) ++
  ((slotKeys φ).flatMap (linkBlock φ) ++
  ((allSlots φ).map (fun s ↦ (clauseVtx φ s, clauseVtx φ (s.1, finRotate 3 s.2))) ++
    (allSlots φ).map (fun s ↦ (circVtx φ s (slotPol φ s), clauseVtx φ s))))

theorem mem_vcEdges_slot (s : Slot φ) :
    (circVtx φ s true, circVtx φ s false) ∈ vcEdges φ :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_allSlots s))

theorem mem_vcEdges_link {u : V} (hu : u ∈ slotKeys φ)
    (i : Fin (slotsOf φ u).length) :
    (circVtx φ ((slotsOf φ u)[i.1]'i.isLt) false,
      circVtx φ ((slotsOf φ u)[(finRotate _ i).1]'(finRotate _ i).isLt) true) ∈ vcEdges φ :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨u, hu, List.mem_ofFn.mpr ⟨i, rfl⟩⟩))

theorem mem_vcEdges_triangle (s : Slot φ) :
    (clauseVtx φ s, clauseVtx φ (s.1, finRotate 3 s.2)) ∈ vcEdges φ :=
  List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem (mem_allSlots s))))

theorem mem_vcEdges_conn (s : Slot φ) :
    (circVtx φ s (slotPol φ s), clauseVtx φ s) ∈ vcEdges φ :=
  List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map_of_mem (mem_allSlots s))))

/-- Checking a property of every edge means checking it of the four families.
The interface the cover construction uses; nothing else unfolds `vcEdges`. -/
theorem forall_mem_vcEdges {P : VcVtx φ × VcVtx φ → Prop}
    (h₁ : ∀ s : Slot φ, P (circVtx φ s true, circVtx φ s false))
    (h₂ : ∀ u ∈ slotKeys φ, ∀ i : Fin (slotsOf φ u).length,
      P (circVtx φ ((slotsOf φ u)[i.1]'i.isLt) false,
        circVtx φ ((slotsOf φ u)[(finRotate _ i).1]'(finRotate _ i).isLt) true))
    (h₃ : ∀ s : Slot φ, P (clauseVtx φ s, clauseVtx φ (s.1, finRotate 3 s.2)))
    (h₄ : ∀ s : Slot φ, P (circVtx φ s (slotPol φ s), clauseVtx φ s)) :
    ∀ p ∈ vcEdges φ, P p := by
  intro p hp
  simp only [vcEdges, List.mem_append, List.mem_map, List.mem_flatMap, linkBlock,
    List.mem_ofFn] at hp
  rcases hp with ⟨s, -, rfl⟩ | ⟨u, hu, i, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
  · exact h₁ s
  · exact h₂ u hu i
  · exact h₃ s
  · exact h₄ s

/-- The gadget graph. -/
def vcGraph (φ : CNF V) : SimpleGraph (VcVtx φ) := ofEdgeList (vcEdges φ)

instance (φ : CNF V) : DecidableRel (vcGraph φ).Adj := by
  unfold vcGraph
  infer_instance

/-! ## Degrees

Four families, and each touches a given vertex a bounded number of times: the
slot family and the connection family at most once, the circuits at most once
(only one variable's circuit mentions a slot, and inside it the rotation matches
one position), the triangles at most twice (a slot's own entry and its
predecessor's). A circuit vertex is missed by the triangles and a clause vertex
by the first two families, so either way the total is three. -/

omit [DecidableEq V] in
/-- Every vertex is a circuit vertex or a clause vertex. The case split every
degree computation starts with, phrased so that the naming lemmas fire. -/
theorem vcVtx_cases (v : VcVtx φ) :
    (∃ s b, v = circVtx φ s b) ∨ ∃ s, v = clauseVtx φ s := by
  rcases v with ⟨s, b⟩ | s
  · exact Or.inl ⟨s, b, rfl⟩
  · exact Or.inr ⟨s, rfl⟩

omit [DecidableEq V] in
private theorem countP_slotFamily_le (v : VcVtx φ) :
    ((allSlots φ).map fun s ↦ (circVtx φ s true, circVtx φ s false)).countP
      (fun p ↦ decide (p.1 = v ∨ p.2 = v)) ≤ 1 := by
  rw [List.countP_map]
  refine countP_le_one_of_unique (nodup_allSlots φ) fun a _ b _ ha hb ↦ ?_
  simp only [Function.comp_apply, decide_eq_true_eq] at ha hb
  have key : ∀ c : Slot φ, (circVtx φ c true = v ∨ circVtx φ c false = v) →
      ∃ x, v = Sum.inl (c, x) :=
    fun c h ↦ h.elim (fun h ↦ ⟨true, h.symm⟩) fun h ↦ ⟨false, h.symm⟩
  obtain ⟨x, hx⟩ := key a ha
  obtain ⟨y, hy⟩ := key b hb
  exact congrArg Prod.fst (Sum.inl_injective (hx.symm.trans hy))

omit [DecidableEq V] in
private theorem countP_connFamily_le (v : VcVtx φ) :
    ((allSlots φ).map fun s ↦ (circVtx φ s (slotPol φ s), clauseVtx φ s)).countP
      (fun p ↦ decide (p.1 = v ∨ p.2 = v)) ≤ 1 := by
  rw [List.countP_map]
  refine countP_le_one_of_unique (nodup_allSlots φ) fun a _ b _ ha hb ↦ ?_
  simp only [Function.comp_apply, decide_eq_true_eq] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (circVtx_inj.mp (ha.trans hb.symm)).1
  · exact absurd (ha.trans hb.symm) circVtx_ne_clauseVtx
  · exact absurd (hb.trans ha.symm) circVtx_ne_clauseVtx
  · exact clauseVtx_inj.mp (ha.trans hb.symm)

private theorem countP_linkBlock_le_one (u : V) (v : VcVtx φ) :
    (linkBlock φ u).countP (fun p ↦ decide (p.1 = v ∨ p.2 = v)) ≤ 1 := by
  rw [linkBlock, List.ofFn_eq_map, List.countP_map]
  refine countP_le_one_of_unique (List.nodup_finRange _) fun i _ j _ hi hj ↦ ?_
  simp only [Function.comp_apply, decide_eq_true_eq] at hi hj
  have hget : ∀ {a b : Fin (slotsOf φ u).length},
      (slotsOf φ u)[a.1]'a.isLt = (slotsOf φ u)[b.1]'b.isLt → a = b :=
    fun h ↦ Fin.ext ((nodup_slotsOf φ u).getElem_inj_iff.mp h)
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hget (circVtx_inj.mp (hi.trans hj.symm)).1
  · exact absurd (circVtx_inj.mp (hi.trans hj.symm)).2 (by simp)
  · exact absurd (circVtx_inj.mp (hj.trans hi.symm)).2 (by simp)
  · exact (finRotate _).injective (hget (circVtx_inj.mp (hi.trans hj.symm)).1)

private theorem countP_linkBlock_eq_zero {u : V} {v : VcVtx φ}
    (h : ∀ s ∈ slotsOf φ u, ∀ b, circVtx φ s b ≠ v) :
    (linkBlock φ u).countP (fun p ↦ decide (p.1 = v ∨ p.2 = v)) = 0 := by
  refine List.countP_eq_zero.mpr fun p hp ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  simp only [decide_eq_true_eq, not_or]
  exact ⟨h _ (List.getElem_mem _) false, h _ (List.getElem_mem _) true⟩

private theorem countP_linkFamily_le (v : VcVtx φ) :
    ((slotKeys φ).flatMap (linkBlock φ)).countP
      (fun p ↦ decide (p.1 = v ∨ p.2 = v)) ≤ 1 := by
  rw [countP_flatMap]
  have hsum_zero : ∀ w : VcVtx φ,
      (∀ u : V, ∀ s ∈ slotsOf φ u, ∀ b, circVtx φ s b ≠ w) →
      ((slotKeys φ).map fun u ↦
        (linkBlock φ u).countP (fun p ↦ decide (p.1 = w ∨ p.2 = w))).sum = 0 := by
    intro w hw
    refine List.sum_eq_zero fun n hn ↦ ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hn
    exact countP_linkBlock_eq_zero (hw u)
  rcases vcVtx_cases v with ⟨s₀, b₀, rfl⟩ | ⟨s₀, rfl⟩
  · cases hu₀ : slotVar? φ s₀ with
    | none =>
      have hz := hsum_zero (circVtx φ s₀ b₀) fun u s hs b hb ↦ by
        obtain rfl : s = s₀ := (circVtx_inj.mp hb).1
        rw [mem_slotsOf, hu₀] at hs
        exact absurd hs (by simp)
      omega
    | some u₀ =>
      refine sum_map_le_of_eq_zero (nodup_slotKeys φ)
        (countP_linkBlock_le_one u₀ (circVtx φ s₀ b₀)) fun u _ hne ↦ ?_
      refine countP_linkBlock_eq_zero fun s hs b hb ↦ ?_
      obtain rfl : s = s₀ := (circVtx_inj.mp hb).1
      rw [mem_slotsOf, hu₀] at hs
      exact hne (Option.some_injective _ hs).symm
  · have hz := hsum_zero (clauseVtx φ s₀) fun _ _ _ _ ↦ circVtx_ne_clauseVtx
    omega

omit [DecidableEq V] in
private theorem countP_triangleFamily_le (v : VcVtx φ) :
    ((allSlots φ).map fun s ↦ (clauseVtx φ s, clauseVtx φ (s.1, finRotate 3 s.2))).countP
      (fun p ↦ decide (p.1 = v ∨ p.2 = v)) ≤ 2 := by
  rw [List.countP_map]
  rcases vcVtx_cases v with ⟨s₀, b₀, rfl⟩ | ⟨s₀, rfl⟩
  · rw [List.countP_eq_zero.mpr fun a _ ↦ ?_]
    · exact Nat.zero_le 2
    simp only [Function.comp_apply, decide_eq_true_eq, not_or]
    exact ⟨clauseVtx_ne_circVtx, clauseVtx_ne_circVtx⟩
  · have hlen : ([s₀, (s₀.1, (finRotate 3).symm s₀.2)] : List (Slot φ)).length = 2 := rfl
    rw [← hlen]
    refine countP_le_of_nodup (nodup_allSlots φ) fun a _ ha ↦ ?_
    simp only [Function.comp_apply, decide_eq_true_eq] at ha
    rcases ha with ha | ha
    · exact List.mem_cons.mpr (Or.inl (clauseVtx_inj.mp ha))
    · have h := clauseVtx_inj.mp ha
      have h1 : a.1 = s₀.1 := by rw [← h]
      have h2 : finRotate 3 a.2 = s₀.2 := by rw [← h]
      refine List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl ?_)))
      exact Prod.ext_iff.mpr ⟨h1, (finRotate 3).eq_symm_apply.mpr h2⟩

/-- **Every vertex has degree at most three.** -/
theorem degree_vcGraph_le (φ : CNF V) (v : VcVtx φ) : (vcGraph φ).degree v ≤ 3 := by
  refine le_trans (degree_ofEdgeList_le _ v) ?_
  have hsplit : (vcEdges φ).countP (fun p ↦ decide (p.1 = v ∨ p.2 = v)) =
      ((allSlots φ).map fun s ↦ (circVtx φ s true, circVtx φ s false)).countP
          (fun p ↦ decide (p.1 = v ∨ p.2 = v)) +
        (((slotKeys φ).flatMap (linkBlock φ)).countP (fun p ↦ decide (p.1 = v ∨ p.2 = v)) +
          (((allSlots φ).map fun s ↦
              (clauseVtx φ s, clauseVtx φ (s.1, finRotate 3 s.2))).countP
                (fun p ↦ decide (p.1 = v ∨ p.2 = v)) +
            ((allSlots φ).map fun s ↦ (circVtx φ s (slotPol φ s), clauseVtx φ s)).countP
              (fun p ↦ decide (p.1 = v ∨ p.2 = v)))) := by
    rw [vcEdges, List.countP_append, List.countP_append, List.countP_append]
  rw [hsplit]
  have h₁ := countP_slotFamily_le v
  have h₂ := countP_linkFamily_le v
  have h₃ := countP_triangleFamily_le v
  have h₄ := countP_connFamily_le v
  -- a circuit vertex is missed by the triangles, a clause vertex by the first two
  rcases vcVtx_cases v with ⟨s₀, b₀, rfl⟩ | ⟨s₀, rfl⟩
  · have h₃' : ((allSlots φ).map fun s ↦
        (clauseVtx φ s, clauseVtx φ (s.1, finRotate 3 s.2))).countP
          (fun p ↦ decide (p.1 = circVtx φ s₀ b₀ ∨ p.2 = circVtx φ s₀ b₀)) = 0 := by
      rw [List.countP_map]
      refine List.countP_eq_zero.mpr fun a _ ↦ ?_
      simp only [Function.comp_apply, decide_eq_true_eq, not_or]
      exact ⟨clauseVtx_ne_circVtx, clauseVtx_ne_circVtx⟩
    omega
  · have h₁' : ((allSlots φ).map fun s ↦ (circVtx φ s true, circVtx φ s false)).countP
        (fun p ↦ decide (p.1 = clauseVtx φ s₀ ∨ p.2 = clauseVtx φ s₀)) = 0 := by
      rw [List.countP_map]
      refine List.countP_eq_zero.mpr fun a _ ↦ ?_
      simp only [Function.comp_apply, decide_eq_true_eq, not_or]
      exact ⟨circVtx_ne_clauseVtx, circVtx_ne_clauseVtx⟩
    have h₂' : ((slotKeys φ).flatMap (linkBlock φ)).countP
        (fun p ↦ decide (p.1 = clauseVtx φ s₀ ∨ p.2 = clauseVtx φ s₀)) = 0 := by
      rw [countP_flatMap]
      refine List.sum_eq_zero fun n hn ↦ ?_
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hn
      exact countP_linkBlock_eq_zero fun _ _ _ ↦ circVtx_ne_clauseVtx
    omega

/-! ## The parts

The graph falls into `4p` parts — one per slot (its two circuit vertices) and
one per clause (its three triangle vertices) — and *distinct vertices of one
part are adjacent*. So a cover leaves at most one vertex of each part out, which
is the whole of the counting: `9p` vertices minus at most `4p` left out is at
least `5p` covered, with equality forcing exactly one out of every part. -/

/-- The part a vertex belongs to: its slot's circuit pair, or its clause's
triangle. -/
def part (φ : CNF V) : VcVtx φ → Slot φ ⊕ Fin φ.length
  | Sum.inl (s, _) => Sum.inl s
  | Sum.inr s => Sum.inr s.1

omit [DecidableEq V] in
@[simp] theorem part_circVtx (s : Slot φ) (b : Bool) :
    part φ (circVtx φ s b) = Sum.inl s := rfl

omit [DecidableEq V] in
@[simp] theorem part_clauseVtx (s : Slot φ) :
    part φ (clauseVtx φ s) = Sum.inr s.1 := rfl

omit [DecidableEq V] in
theorem eq_circVtx_of_part {v : VcVtx φ} {s : Slot φ} (h : part φ v = Sum.inl s) :
    ∃ b, v = circVtx φ s b := by
  rcases vcVtx_cases v with ⟨s', b, rfl⟩ | ⟨s', rfl⟩
  · rw [part_circVtx] at h
    obtain rfl : s' = s := Sum.inl_injective h
    exact ⟨b, rfl⟩
  · rw [part_clauseVtx] at h
    exact absurd h (by simp)

omit [DecidableEq V] in
theorem eq_clauseVtx_of_part {v : VcVtx φ} {i : Fin φ.length} (h : part φ v = Sum.inr i) :
    ∃ s : Slot φ, s.1 = i ∧ v = clauseVtx φ s := by
  rcases vcVtx_cases v with ⟨s, b, rfl⟩ | ⟨s, rfl⟩
  · rw [part_circVtx] at h
    exact absurd h (by simp)
  · rw [part_clauseVtx] at h
    exact ⟨s, Sum.inr_injective h, rfl⟩

private theorem fin3_rot_ne (t : Fin 3) : finRotate 3 t ≠ t := by revert t; decide

private theorem fin3_rot_cases {t t' : Fin 3} (h : t ≠ t') :
    finRotate 3 t = t' ∨ finRotate 3 t' = t := by revert h; revert t t'; decide

/-- **Distinct vertices of one part are adjacent**: the two polarities of a slot
by its own edge, two triangle vertices because the rotation of `Fin 3` joins any
two distinct positions in one direction or the other. -/
theorem adj_of_part_eq {v w : VcVtx φ} (hne : v ≠ w) (h : part φ v = part φ w) :
    (vcGraph φ).Adj v w := by
  rcases vcVtx_cases v with ⟨s, b, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases vcVtx_cases w with ⟨s', b', rfl⟩ | ⟨s', rfl⟩
  · rw [part_circVtx, part_circVtx] at h
    obtain rfl : s = s' := Sum.inl_injective h
    have hb : b ≠ b' := fun hc ↦ hne (by rw [hc])
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact (adj_of_mem_ofEdgeList (by simp) (mem_vcEdges_slot s)).symm
    · exact adj_of_mem_ofEdgeList (by simp) (mem_vcEdges_slot s)
    · exact absurd rfl hb
  · rw [part_circVtx, part_clauseVtx] at h
    exact absurd h (by simp)
  · rw [part_clauseVtx, part_circVtx] at h
    exact absurd h (by simp)
  · rw [part_clauseVtx, part_clauseVtx] at h
    have hi : s.1 = s'.1 := Sum.inr_injective h
    have hss : s ≠ s' := fun hc ↦ hne (by rw [hc])
    have ht : s.2 ≠ s'.2 := fun hc ↦ hss (Prod.ext_iff.mpr ⟨hi, hc⟩)
    rcases fin3_rot_cases ht with hr | hr
    · have hs' : (s.1, finRotate 3 s.2) = s' := Prod.ext_iff.mpr ⟨hi, hr⟩
      refine adj_of_mem_ofEdgeList (fun hc ↦ hss (clauseVtx_inj.mp hc)) ?_
      rw [← hs']
      exact mem_vcEdges_triangle s
    · have hs : (s'.1, finRotate 3 s'.2) = s := Prod.ext_iff.mpr ⟨hi.symm, hr⟩
      refine (adj_of_mem_ofEdgeList (fun hc ↦ hss (clauseVtx_inj.mp hc).symm) ?_).symm
      rw [← hs]
      exact mem_vcEdges_triangle s'

/-! ## The size of a cover -/

omit [DecidableEq V] in
theorem card_vcVtx (φ : CNF V) : Fintype.card (VcVtx φ) = 9 * φ.length := by
  simp only [VcVtx, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

omit [DecidableEq V] in
theorem card_parts (φ : CNF V) :
    Fintype.card (Slot φ ⊕ Fin φ.length) = 4 * φ.length := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

variable {S : Finset (VcVtx φ)}

/-- A cover leaves at most one vertex of each part out. -/
theorem part_injOn (hS : (vcGraph φ).IsVertexCover ↑S) :
    Set.InjOn (part φ) ↑(Finset.univ \ S) := by
  intro v hv w hw h
  by_contra hne
  rcases hS (adj_of_part_eq hne h) with hm | hm
  · exact (Finset.mem_sdiff.mp hv).2 hm
  · exact (Finset.mem_sdiff.mp hw).2 hm

theorem card_sdiff_le (hS : (vcGraph φ).IsVertexCover ↑S) :
    (Finset.univ \ S).card ≤ 4 * φ.length := by
  calc (Finset.univ \ S).card = ((Finset.univ \ S).image (part φ)).card :=
        (Finset.card_image_of_injOn (part_injOn hS)).symm
    _ ≤ Fintype.card (Slot φ ⊕ Fin φ.length) := Finset.card_le_univ _
    _ = 4 * φ.length := card_parts φ

/-- **Every cover has at least `5p` vertices** — whatever the formula looks
like. This is what lets the threshold absorb junk inputs: asking for one fewer
is asking for the impossible. -/
theorem le_card_of_isVertexCover (hS : (vcGraph φ).IsVertexCover ↑S) :
    5 * φ.length ≤ S.card := by
  have h1 : (Finset.univ \ S).card + S.card = Fintype.card (VcVtx φ) := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  have h2 := card_sdiff_le hS
  rw [card_vcVtx] at h1
  omega

/-- A cover of exactly `5p` vertices leaves *some* vertex of every part out. -/
theorem exists_notMem_part (hS : (vcGraph φ).IsVertexCover ↑S)
    (hcard : S.card ≤ 5 * φ.length) (q : Slot φ ⊕ Fin φ.length) :
    ∃ v, part φ v = q ∧ v ∉ S := by
  have h1 : (Finset.univ \ S).card + S.card = Fintype.card (VcVtx φ) := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  have h2 := card_sdiff_le hS
  rw [card_vcVtx] at h1
  have hcard' : (Finset.univ \ S).card = 4 * φ.length := by omega
  have himg : (Finset.univ \ S).image (part φ) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn (part_injOn hS), hcard']
    exact (card_parts φ).symm
  obtain ⟨v, hv, hq⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ q)
  exact ⟨v, hq, (Finset.mem_sdiff.mp hv).2⟩

/-! ## From a cover to an assignment

A cover keeps exactly one of each slot's two circuit vertices: at least one,
because they are adjacent, and at most one, because some vertex of the part is
left out. Which one it keeps is the slot's truth value; the circuit forces the
value to agree across all the slots of a variable, and the triangle vertex left
out of each clause forces that clause's literal true. -/

/-- The polarity a cover keeps at a slot. -/
def coverPol (φ : CNF V) (S : Finset (VcVtx φ)) (s : Slot φ) : Bool :=
  decide (circVtx φ s true ∈ S)

theorem mem_iff_coverPol (hS : (vcGraph φ).IsVertexCover ↑S)
    (hcard : S.card ≤ 5 * φ.length) (s : Slot φ) (b : Bool) :
    circVtx φ s b ∈ S ↔ b = coverPol φ S s := by
  obtain ⟨v, hv, hvS⟩ := exists_notMem_part hS hcard (Sum.inl s)
  obtain ⟨b₀, rfl⟩ := eq_circVtx_of_part hv
  have hother : circVtx φ s (!b₀) ∈ S := by
    have hpair := mem_or_mem_of_isVertexCover hS (mem_vcEdges_slot s) (by simp)
    simp only [Finset.mem_coe] at hpair
    cases b₀ <;> simp only [Bool.not_false, Bool.not_true] <;>
      [skip; skip] <;> rcases hpair with h | h <;> simp_all
  have hpol : coverPol φ S s = !b₀ := by
    cases b₀ <;> simp only [coverPol, Bool.not_false, Bool.not_true] at hother ⊢
    · exact decide_eq_true hother
    · exact decide_eq_false hvS
  rw [hpol]
  constructor
  · intro hb
    by_contra hc
    obtain rfl : b = b₀ := by cases b <;> cases b₀ <;> simp_all
    exact hvS hb
  · rintro rfl
    exact hother

/-- **The circuit forces agreement**: a cover keeps the same polarity at every
slot of one variable. Truth propagates one step around the circuit, and
`eq_of_finRotate_closed` carries it the rest of the way. -/
theorem coverPol_congr (hS : (vcGraph φ).IsVertexCover ↑S)
    (hcard : S.card ≤ 5 * φ.length) {u : V} (hu : u ∈ slotKeys φ)
    (i j : Fin (slotsOf φ u).length) :
    coverPol φ S ((slotsOf φ u)[i.1]'i.isLt) = coverPol φ S ((slotsOf φ u)[j.1]'j.isLt) := by
  refine eq_of_finRotate_closed (fun k ↦ coverPol φ S ((slotsOf φ u)[k.1]'k.isLt)) ?_ i j
  intro k hk
  have hedge := mem_or_mem_of_isVertexCover hS (mem_vcEdges_link hu k) (by simp)
  simp only [Finset.mem_coe] at hedge
  rcases hedge with hm | hm
  · rw [mem_iff_coverPol hS hcard] at hm
    exact absurd (hm.trans hk) (by simp)
  · rw [mem_iff_coverPol hS hcard] at hm
    exact hm.symm

/-- The assignment a cover determines: each variable takes the polarity its
circuit keeps. -/
def assignOf (φ : CNF V) (S : Finset (VcVtx φ)) (u : V) : Bool :=
  if h : 0 < (slotsOf φ u).length then coverPol φ S ((slotsOf φ u)[0]'h) else false

theorem coverPol_eq_assignOf (hS : (vcGraph φ).IsVertexCover ↑S)
    (hcard : S.card ≤ 5 * φ.length) {s : Slot φ} {u : V} (hsu : slotVar? φ s = some u) :
    coverPol φ S s = assignOf φ S u := by
  have hmem : s ∈ slotsOf φ u := mem_slotsOf.mpr hsu
  obtain ⟨k, hk, hks⟩ := List.getElem_of_mem hmem
  have hpos : 0 < (slotsOf φ u).length := by omega
  rw [assignOf, dif_pos hpos, ← hks]
  exact coverPol_congr hS hcard (mem_slotKeys_of_slotVar? hsu) ⟨k, hk⟩ ⟨0, hpos⟩

/-! ## The threshold -/

/-- The widths the construction is built for: every clause has between one and
three literals. -/
def WidthsOk (φ : CNF V) : Prop := ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3

instance (φ : CNF V) : Decidable (WidthsOk φ) := by
  unfold WidthsOk
  infer_instance

/-- The cover threshold: `5` per clause, or one less — below the graph's cover
number, hence unreachable — on the inputs the construction is not built for. -/
def vcThreshold (φ : CNF V) : ℕ :=
  if WidthsOk φ then 5 * φ.length else 5 * φ.length - 1

omit [DecidableEq V] in
/-- A satisfiable formula of width at most three has the widths the
construction is built for: a satisfied clause is nonempty. -/
theorem widthsOk_of_satisfiable (h3 : ∀ c ∈ φ, c.length ≤ 3)
    (hsat : φ.Satisfiable) : WidthsOk φ := by
  obtain ⟨σ, hσ⟩ := hsat
  refine fun c hc ↦ ⟨?_, h3 c hc⟩
  obtain ⟨l, hl, -⟩ := hσ c hc
  exact List.length_pos_of_mem hl

/-! ## Correctness -/

/-- **From a cover to a satisfying assignment.** -/
theorem sat_assignOf (hw : WidthsOk φ) (hS : (vcGraph φ).IsVertexCover ↑S)
    (hcard : S.card ≤ 5 * φ.length) : φ.Sat (assignOf φ S) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  -- the triangle of clause `i` has a vertex outside the cover
  obtain ⟨v, hv, hvS⟩ := exists_notMem_part hS hcard (Sum.inr ⟨i, hi⟩)
  obtain ⟨⟨s₁, s₂⟩, hsi, rfl⟩ := eq_clauseVtx_of_part hv
  subst hsi
  -- its connection edge must be covered on the circuit side
  have hconn := mem_or_mem_of_isVertexCover hS
    (mem_vcEdges_conn ((⟨i, hi⟩, s₂) : Slot φ)) (by simp)
  simp only [Finset.mem_coe] at hconn
  have hcirc : circVtx φ ((⟨i, hi⟩, s₂) : Slot φ)
      (slotPol φ ((⟨i, hi⟩, s₂) : Slot φ)) ∈ S := hconn.resolve_right hvS
  rw [mem_iff_coverPol hS hcard] at hcirc
  -- so the slot's literal holds
  have hpos : 0 < (φ[i]'hi).length := (hw _ (List.getElem_mem hi)).1
  obtain ⟨l, hl, hlmem⟩ := exists_slotLit? (s := ((⟨i, hi⟩, s₂) : Slot φ)) hpos
  have hvar : slotVar? φ ((⟨i, hi⟩, s₂) : Slot φ) = some l.var := by
    rw [slotVar?, hl]; rfl
  have hholds : SlotHolds φ (assignOf φ S) ((⟨i, hi⟩, s₂) : Slot φ) := by
    rw [SlotHolds, slotVal, hvar]
    simp only [Option.map_some, Option.getD_some]
    rw [← coverPol_eq_assignOf hS hcard hvar]
    exact hcirc.symm
  exact ⟨l, hlmem, (slotHolds_iff hl).mp hholds⟩

/-- **From a satisfying assignment to a cover** of exactly `5p` vertices: keep,
of each slot, the circuit vertex matching the assignment, and, of each clause
triangle, all but one vertex whose literal the assignment makes true. -/
theorem exists_cover_of_sat (hw : WidthsOk φ) {σ : V → Bool} (hσ : φ.Sat σ) :
    ∃ S : Finset (VcVtx φ), (vcGraph φ).IsVertexCover ↑S ∧ S.card ≤ 5 * φ.length := by
  have hpick : ∀ i : Fin φ.length, ∃ t : Fin 3, SlotHolds φ σ (i, t) := by
    intro i
    obtain ⟨l, hl, hh⟩ := hσ _ (List.getElem_mem i.isLt)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have h3 : j < 3 := lt_of_lt_of_le hj (hw _ (List.getElem_mem i.isLt)).2
    exact ⟨⟨j, h3⟩, (slotHolds_iff (slotLit?_mk h3 hj)).mpr hh⟩
  choose pick hpick using hpick
  classical
  refine ⟨(Finset.univ.image fun s : Slot φ ↦ circVtx φ s (slotVal φ σ s)) ∪
    ((Finset.univ.filter fun s : Slot φ ↦ ¬(s.2 = pick s.1)).image (clauseVtx φ)), ?_, ?_⟩
  · -- a cover: four families to check
    refine isVertexCover_ofEdgeList (forall_mem_vcEdges ?_ ?_ ?_ ?_)
    · intro s
      have hmem : ∀ s' : Slot φ, circVtx φ s' (slotVal φ σ s') ∈
          ((Finset.univ.image fun s : Slot φ ↦ circVtx φ s (slotVal φ σ s)) ∪
            ((Finset.univ.filter fun s : Slot φ ↦ ¬(s.2 = pick s.1)).image (clauseVtx φ)) :
              Finset (VcVtx φ)) :=
        fun s' ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s'))
      cases hb : slotVal φ σ s
      · refine Or.inr (Finset.mem_coe.mpr ?_)
        rw [← hb]
        exact hmem s
      · refine Or.inl (Finset.mem_coe.mpr ?_)
        rw [← hb]
        exact hmem s
    · intro u hu i
      have hval : slotVal φ σ ((slotsOf φ u)[i.1]'i.isLt)
          = slotVal φ σ ((slotsOf φ u)[(finRotate _ i).1]'(finRotate _ i).isLt) :=
        slotVal_congr ((mem_slotsOf.mp (List.getElem_mem _)).trans
          (mem_slotsOf.mp (List.getElem_mem _)).symm)
      have hmem : ∀ s : Slot φ, circVtx φ s (slotVal φ σ s) ∈
          ((Finset.univ.image fun s : Slot φ ↦ circVtx φ s (slotVal φ σ s)) ∪
            ((Finset.univ.filter fun s : Slot φ ↦ ¬(s.2 = pick s.1)).image (clauseVtx φ)) :
              Finset (VcVtx φ)) :=
        fun s ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
      cases hb : slotVal φ σ ((slotsOf φ u)[i.1]'i.isLt)
      · refine Or.inl (Finset.mem_coe.mpr ?_)
        rw [← hb]
        exact hmem _
      · refine Or.inr (Finset.mem_coe.mpr ?_)
        have h2 : slotVal φ σ ((slotsOf φ u)[(finRotate _ i).1]'(finRotate _ i).isLt) = true :=
          hval ▸ hb
        rw [← h2]
        exact hmem _
    · intro s
      have hmem : ∀ s' : Slot φ, ¬(s'.2 = pick s'.1) → clauseVtx φ s' ∈
          ((Finset.univ.image fun s : Slot φ ↦ circVtx φ s (slotVal φ σ s)) ∪
            ((Finset.univ.filter fun s : Slot φ ↦ ¬(s.2 = pick s.1)).image (clauseVtx φ)) :
              Finset (VcVtx φ)) :=
        fun s' h ↦ Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      by_cases h : s.2 = pick s.1
      · refine Or.inr (by
          refine Finset.mem_coe.mpr (hmem (s.1, finRotate 3 s.2) ?_)
          simp only []
          rw [h]
          exact fun hc ↦ fin3_rot_ne (pick s.1) (h ▸ hc))
      · exact Or.inl (Finset.mem_coe.mpr (hmem s h))
    · intro s
      by_cases h : s.2 = pick s.1
      · refine Or.inl (Finset.mem_coe.mpr ?_)
        have hs : (s.1, pick s.1) = s := Prod.ext_iff.mpr ⟨rfl, h.symm⟩
        have hh : SlotHolds φ σ s := hs ▸ hpick s.1
        rw [show slotPol φ s = slotVal φ σ s from hh.symm]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
  · -- the size: one circuit vertex per slot and two triangle vertices per clause
    have hdisj : Disjoint (Finset.univ.image fun s : Slot φ ↦ circVtx φ s (slotVal φ σ s))
        ((Finset.univ.filter fun s : Slot φ ↦ ¬(s.2 = pick s.1)).image (clauseVtx φ)) := by
      refine Finset.disjoint_left.mpr fun v hv hv' ↦ ?_
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨s', -, hc⟩ := Finset.mem_image.mp hv'
      exact circVtx_ne_clauseVtx hc.symm
    have hinj₁ : Function.Injective fun s : Slot φ ↦ circVtx φ s (slotVal φ σ s) :=
      fun a b h ↦ (circVtx_inj.mp h).1
    have hslots : (Finset.univ : Finset (Slot φ)).card = 3 * φ.length := by
      rw [Finset.card_univ]
      simp only [Fintype.card_prod, Fintype.card_fin]
      omega
    have hpickcard : (Finset.univ.filter fun s : Slot φ ↦ s.2 = pick s.1).card = φ.length := by
      have himg : (Finset.univ.filter fun s : Slot φ ↦ s.2 = pick s.1)
          = Finset.univ.image fun i : Fin φ.length ↦ (i, pick i) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.ext_iff]
        exact ⟨fun h ↦ ⟨s.1, rfl, h.symm⟩, fun ⟨i, hi, hj⟩ ↦ by subst hi; exact hj.symm⟩
      rw [himg, Finset.card_image_of_injective _ fun a b h ↦ congrArg Prod.fst h,
        Finset.card_univ, Fintype.card_fin]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Slot φ))) (fun s ↦ s.2 = pick s.1)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj₁,
      Finset.card_image_of_injective _ (fun a b h ↦ clauseVtx_inj.mp h)]
    rw [hslots] at hsplit ⊢
    rw [hpickcard] at hsplit
    omega

/-- **The theorem**: the gadget has a cover within its threshold exactly when
the formula is a yes-instance of 3SAT. -/
theorem exists_vertexCover_vcGraph_iff (φ : CNF V) :
    (∃ S : Finset (VcVtx φ), (vcGraph φ).IsVertexCover ↑S ∧ S.card ≤ vcThreshold φ) ↔
      (∀ c ∈ φ, c.length ≤ 3) ∧ φ.Satisfiable := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    by_cases hw : WidthsOk φ
    · rw [vcThreshold, if_pos hw] at hcard
      exact ⟨fun c hc ↦ (hw c hc).2, ⟨_, sat_assignOf hw hS hcard⟩⟩
    · exfalso
      rw [vcThreshold, if_neg hw] at hcard
      have hle := le_card_of_isVertexCover hS
      have hp : 0 < φ.length := by
        by_contra hc
        exact hw fun c hcm ↦ absurd hcm (by
          rw [List.length_eq_zero_iff.mp (by omega : φ.length = 0)]
          simp)
      omega
  · rintro ⟨h3, hsat⟩
    have hw : WidthsOk φ := widthsOk_of_satisfiable h3 hsat
    obtain ⟨σ, hσ⟩ := hsat
    rw [vcThreshold, if_pos hw]
    exact exists_cover_of_sat hw hσ

/-! ## The reduction -/

/-- The instance map: the gadget graph of the formula, with its threshold. -/
def sat3ToVcDeg3Map (x : SatInstance) : GraphThresholdInstance where
  V := VcVtx x.φ
  G := vcGraph x.φ
  k := vcThreshold x.φ

/-- **3SAT reduces to VERTEX COVER on graphs of maximum degree at most
three.** The degree bound holds of every output, junk included, so it is
discharged once and for all rather than being part of the equivalence. -/
def sat3ToVertexCoverDeg3 : SAT3 ⟶ᵣ VERTEX_COVER_DEG3 :=
  ⟨sat3ToVcDeg3Map, fun x ↦
    ⟨fun h ↦ ⟨degree_vcGraph_le x.φ, (exists_vertexCover_vcGraph_iff x.φ).mpr h⟩,
      fun h ↦ (exists_vertexCover_vcGraph_iff x.φ).mp h.2⟩⟩

end Hardness

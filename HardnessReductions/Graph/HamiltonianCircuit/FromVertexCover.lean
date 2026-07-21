import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import HardnessReductions.Graph.EdgeFamily
import HardnessReductions.Graph.HamiltonianCircuit
import HardnessReductions.Graph.VertexCover

/-!
# VERTEX COVER → HAMILTONIAN CIRCUIT

Garey–Johnson's Theorem 3.4. Each edge of the input graph becomes a twelve-node
*cover-testing component*; the components at a vertex `v` are strung into a
*chain*; `k` *selector* nodes are joined to both ends of every chain. A
Hamiltonian circuit must run through each chain either not at all or from end to
end, and the selectors ration the chains it may enter to `k` of them — so the
circuits correspond to the covers of size `k`.

## The component

Component `j` (the `j`-th listed edge, endpoints `endpt (j, false)` and
`endpt (j, true)`) has nodes `covNode j b r` for `b : Bool`, `r : Fin 6`:
Garey–Johnson's `(v, e, i)` with `i = r + 1`. Its fourteen edges are the two
five-rung ladders `covNode j b r — covNode j b (r + 1)` and the four crosses

```
(j, b, 0) — (j, !b, 2)        (j, b, 3) — (j, !b, 5)
```

for both `b`. The *ports* are `r = 0` and `r = 5`; every other node's
neighbours all lie inside the component, which is what makes the component
analysis local (see the mode lemma).

## Orientation

Every family is emitted in ascending order of

```
hcRank (selNode i) = 0            hcRank (covNode j b r) = 1 + 12 * j + 2 * r + b
```

so that all four faithfulness obligations discharge through `symInjOn_of_rank`.
The rank is why the crosses are written `(j, b, 0) — (j, !b, 2)` rather than
Garey–Johnson's `(j, b, 2) — (j, !b, 0)`: no rank at all can orient the latter
form, since it would have to place both `(F,2) < (T,0)` and `(T,2) < (F,0)`.
For the same reason a chain's link edges run from port `5` to port `0` of a
*later* component — occurrence lists are in listed order, and a listed edge
never joins a vertex to itself.
-/

namespace Hardness

variable {V : Type*}

/-! ## Occurrences

A *slot* is a listed edge together with a side, `false` for the first endpoint
and `true` for the second — Garey–Johnson's `(v, e)` with `v` an endpoint of
`e`. The slots of a vertex, in listed order, are its occurrence list; the chain
of that vertex threads its components in that order. -/

/-- The endpoint a slot names. -/
def endpt (es : List (V × V)) (jb : Fin es.length × Bool) : V :=
  cond jb.2 (es[jb.1]).2 (es[jb.1]).1

/-- Every slot, in listed order: edge `0` first side, edge `0` second side, edge
`1` first side, … -/
def occSlots (es : List (V × V)) : List (Fin es.length × Bool) :=
  (List.finRange es.length).flatMap fun j ↦ [(j, false), (j, true)]

theorem mem_occSlots (es : List (V × V)) (jb : Fin es.length × Bool) : jb ∈ occSlots es := by
  obtain ⟨j, b⟩ := jb
  refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
  cases b <;> simp

theorem nodup_occSlots (es : List (V × V)) : (occSlots es).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun j _ ↦ by simp, ?_⟩
  refine (List.nodup_finRange _).imp_of_mem fun _ _ hne ↦ ?_
  intro x hx hx'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all

variable [DecidableEq V]

/-- The occurrence list of a vertex: the slots naming it, in listed order. -/
def occ (es : List (V × V)) (v : V) : List (Fin es.length × Bool) :=
  (occSlots es).filter fun jb ↦ decide (endpt es jb = v)

@[simp] theorem mem_occ {es : List (V × V)} {v : V} {jb : Fin es.length × Bool} :
    jb ∈ occ es v ↔ endpt es jb = v := by
  simp [occ, mem_occSlots]

theorem nodup_occ (es : List (V × V)) (v : V) : (occ es v).Nodup :=
  (nodup_occSlots es).filter _

/-! ## The nodes -/

/-- A node of the gadget graph: one of `k` selectors, or one of the twelve nodes
of one of the `m` cover-testing components. An `abbrev`, so `DecidableEq` and
`Fintype` are found structurally. -/
abbrev HCNode (k m : ℕ) : Type := Fin k ⊕ (Fin m × Bool × Fin 6)

variable {k m : ℕ}

/-- The selector node: Garey–Johnson's `a_i`. -/
def selNode (i : Fin k) : HCNode k m := Sum.inl i

/-- The component node: Garey–Johnson's `(v, e, i)`, with `e` the `j`-th listed
edge, `v` its `b`-side endpoint, and `i = r + 1`. -/
def covNode (j : Fin m) (b : Bool) (r : Fin 6) : HCNode k m := Sum.inr (j, b, r)

/-- The component node a slot's `r`-th rung names. -/
def slotNode (jb : Fin m × Bool) (r : Fin 6) : HCNode k m := covNode jb.1 jb.2 r

@[simp] theorem selNode_inj {i i' : Fin k} : (selNode i : HCNode k m) = selNode i' ↔ i = i' := by
  simp [selNode]

@[simp] theorem covNode_inj {j j' : Fin m} {b b' : Bool} {r r' : Fin 6} :
    (covNode j b r : HCNode k m) = covNode j' b' r' ↔ j = j' ∧ b = b' ∧ r = r' := by
  simp [covNode, Prod.ext_iff]

@[simp] theorem selNode_ne_covNode {i : Fin k} {j : Fin m} {b : Bool} {r : Fin 6} :
    (selNode i : HCNode k m) ≠ covNode j b r := by simp [selNode, covNode]

@[simp] theorem covNode_ne_selNode {i : Fin k} {j : Fin m} {b : Bool} {r : Fin 6} :
    (covNode j b r : HCNode k m) ≠ selNode i := by simp [selNode, covNode]

/-- The orientation rank: selectors below every component node, components in
listed order, and inside a component the rungs in order with the `true` side
above the `false` one. Every family emits ascending pairs. -/
def hcRank : HCNode k m → ℕ
  | Sum.inl _ => 0
  | Sum.inr (j, b, r) => 1 + 12 * j.1 + 2 * r.1 + (if b then 1 else 0)

@[simp] theorem hcRank_selNode (i : Fin k) : hcRank (selNode i : HCNode k m) = 0 := rfl

@[simp] theorem hcRank_covNode (j : Fin m) (b : Bool) (r : Fin 6) :
    hcRank (covNode j b r : HCNode k m) = 1 + 12 * j.1 + 2 * r.1 + (if b then 1 else 0) := rfl

/-! ## The component families

The two families inside a component. Both are indexed by the component together
with a side and a slot number, and both ascend `hcRank`. -/

/-- The rungs: `covNode j b r — covNode j b (r + 1)` for `r < 5`, both sides. -/
def rungFam (k m : ℕ) : EdgeFamily (Fin m × Bool × Fin 5) (HCNode k m) where
  idx := List.finRange m ×ˢ ([false, true] ×ˢ List.finRange 5)
  edge := fun jbr ↦ (covNode jbr.1 jbr.2.1 jbr.2.2.castSucc, covNode jbr.1 jbr.2.1 jbr.2.2.succ)

/-- The crosses: `covNode j b 0 — covNode j !b 2` and `covNode j b 3 —
covNode j !b 5`, both sides. Garey–Johnson write the first as
`{(u, e, 3), (v, e, 1)}`; ours is the same unoriented edge, named from its
lower end so that the family ascends `hcRank`. -/
def crossFam (k m : ℕ) : EdgeFamily (Fin m × Bool × Bool) (HCNode k m) where
  idx := List.finRange m ×ˢ ([false, true] ×ˢ [false, true])
  edge := fun jbt ↦
    cond jbt.2.2 (covNode jbt.1 jbt.2.1 3, covNode jbt.1 (!jbt.2.1) 5)
      (covNode jbt.1 jbt.2.1 0, covNode jbt.1 (!jbt.2.1) 2)

theorem symInjOn_rungFam : (rungFam k m).SymInjOn := by
  refine (rungFam k m).symInjOn_of_rank hcRank (fun ⟨j, b, r⟩ _ ↦ ?_) ?_
  · simp only [rungFam, hcRank_covNode, Fin.val_castSucc, Fin.val_succ]
    omega
  · rintro ⟨j, b, r⟩ - ⟨j', b', r'⟩ - h
    simpa [rungFam, Prod.ext_iff, Fin.castSucc_inj] using h

theorem symInjOn_crossFam : (crossFam k m).SymInjOn := by
  refine (crossFam k m).symInjOn_of_rank hcRank (fun ⟨j, b, t⟩ _ ↦ ?_) ?_
  · cases b <;> cases t <;> simp [crossFam]
  · rintro ⟨j, b, t⟩ - ⟨j', b', t'⟩ - h
    cases t <;> cases t' <;> simp_all [crossFam, Prod.ext_iff]

/-! ## Consecutive pairs

A chain threads the components of one vertex in occurrence order, so its edges
are named by the *consecutive pairs* of the occurrence list. The three facts a
faithful family needs — that the entries are `Nodup`, that their components come
from the list, and how many entries a given element heads or tails — are all
proved by the same two-step induction. -/

variable {α : Type*}

/-- The consecutive pairs of a list: `[a, b, c] ↦ [(a, b), (b, c)]`. -/
def consecPairs : List α → List (α × α)
  | a :: b :: t => (a, b) :: consecPairs (b :: t)
  | _ => []

@[simp] theorem consecPairs_nil : consecPairs ([] : List α) = [] := rfl

@[simp] theorem consecPairs_singleton (a : α) : consecPairs [a] = [] := rfl

@[simp] theorem consecPairs_cons_cons (a b : α) (t : List α) :
    consecPairs (a :: b :: t) = (a, b) :: consecPairs (b :: t) := rfl

theorem mem_of_mem_consecPairs {p : α × α} :
    ∀ {l : List α}, p ∈ consecPairs l → p.1 ∈ l ∧ p.2 ∈ l := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      intro hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · exact ⟨List.mem_cons_of_mem _ (ih hp).1, List.mem_cons_of_mem _ (ih hp).2⟩

theorem nodup_consecPairs : ∀ {l : List α}, l.Nodup → (consecPairs l).Nodup := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      intro hnd
      refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih hnd.of_cons⟩
      exact (List.nodup_cons.mp hnd).1 (mem_of_mem_consecPairs hmem).1

/-! ## The chain families

The two families that leave a component. A chain runs through the occurrence
list of one vertex, so its links are the consecutive pairs of that list, joining
port `5` of one component to port `0` of the next; the two *terminal* slots of a
chain are joined to every selector. Both families range over a list `vs` of the
vertices carrying a chain — supplied by the caller, and required only to be
`Nodup` (a vertex with no occurrence contributes nothing, so `vs` may safely
list isolated vertices as well). -/

variable {es : List (V × V)} {vs : List V}

/-- The links of the chains: port `5` of each occurrence to port `0` of the
next. A chain, not a cycle — there is no wraparound edge, and that is what makes
a Hamiltonian circuit enter a chain at one end and leave at the other. -/
def linkFam (k : ℕ) (es : List (V × V)) (vs : List V) :
    EdgeFamily ((Fin es.length × Bool) × (Fin es.length × Bool)) (HCNode k es.length) where
  idx := vs.flatMap fun v ↦ consecPairs (occ es v)
  edge := fun ac ↦ (slotNode ac.1 5, slotNode ac.2 0)

/-- The two terminal slots of a vertex's chain, each tagged with the port a
selector attaches to: the first occurrence at port `0`, the last at port `5`. A
vertex occurring once contributes both ports of its single component; a vertex
with no occurrence contributes nothing. -/
def endSlots (es : List (V × V)) (v : V) : List ((Fin es.length × Bool) × Fin 6) :=
  match occ es v with
  | [] => []
  | a :: t => [(a, 0), ((a :: t).getLast (List.cons_ne_nil a t), 5)]

/-- The selector edges: every selector to both ends of every chain. The
attachment is deliberately complete bipartite — it is what lets the backward
direction count chains against selectors. -/
def selFam (k : ℕ) (es : List (V × V)) (vs : List V) :
    EdgeFamily (Fin k × ((Fin es.length × Bool) × Fin 6)) (HCNode k es.length) where
  idx := List.finRange k ×ˢ vs.flatMap (endSlots es)
  edge := fun iar ↦ (selNode iar.1, slotNode iar.2.1 iar.2.2)

theorem mem_occ_of_mem_endSlots {v : V} {p : (Fin es.length × Bool) × Fin 6}
    (h : p ∈ endSlots es v) : p.1 ∈ occ es v := by
  rcases hoc : occ es v with _ | ⟨a, t⟩
  · rw [endSlots, hoc] at h; simp at h
  · rw [endSlots, hoc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hp | hp
    · rw [hp]; exact List.mem_cons_self
    · rw [hp]; exact List.getLast_mem _

theorem nodup_endSlots (es : List (V × V)) (v : V) : (endSlots es v).Nodup := by
  rcases hoc : occ es v with _ | ⟨a, t⟩
  · rw [endSlots, hoc]; simp
  · rw [endSlots, hoc]; simp

/-- The two chain families are indexed by slots, and a slot names its vertex, so
`Nodup` across the vertex list is free. -/
theorem nodup_flatMap_slots {β : Type*} (f : V → List β) (g : β → Fin es.length × Bool)
    (hvs : vs.Nodup) (hnd : ∀ v ∈ vs, (f v).Nodup)
    (hg : ∀ v : V, ∀ p ∈ f v, g p ∈ occ es v) :
    (vs.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨hnd, hvs.imp_of_mem fun _ _ hne p hp hp' ↦ ?_⟩
  exact hne ((mem_occ.mp (hg _ p hp)).symm.trans (mem_occ.mp (hg _ p hp')))

theorem nodup_linkFam_idx (k : ℕ) (hvs : vs.Nodup) : (linkFam k es vs).idx.Nodup :=
  nodup_flatMap_slots _ Prod.fst hvs (fun v _ ↦ nodup_consecPairs (nodup_occ es v))
    fun _ _ hp ↦ (mem_of_mem_consecPairs hp).1

theorem nodup_selFam_idx (k : ℕ) (hvs : vs.Nodup) : (selFam k es vs).idx.Nodup :=
  (List.nodup_finRange k).product
    (nodup_flatMap_slots _ Prod.fst hvs (fun v _ ↦ nodup_endSlots es v)
      fun _ _ hp ↦ mem_occ_of_mem_endSlots hp)

/-- The link family joins two component nodes, so it is the one family whose
`SymInjOn` cannot go through the rank — see `Graph/EdgeFamily.lean`. It needs no
input hypothesis either: the two ports `5` and `0` differ, so the swapped case
of `Sym2.eq_iff` is impossible outright. -/
theorem symInjOn_linkFam (k : ℕ) : (linkFam k es vs).SymInjOn := by
  rintro ⟨a, c⟩ - ⟨a', c'⟩ - h
  simp only [EdgeFamily.sym, linkFam, slotNode] at h
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · simp only [covNode_inj] at h₁ h₂
    simp [Prod.ext_iff, h₁.1, h₁.2.1, h₂.1, h₂.2.1]
  · simp at h₁

theorem symInjOn_selFam (k : ℕ) : (selFam k es vs).SymInjOn := by
  refine (selFam k es vs).symInjOn_of_rank hcRank (fun ⟨i, a, r⟩ _ ↦ ?_) ?_
  · simp only [selFam, slotNode, hcRank_selNode, hcRank_covNode]
    omega
  · rintro ⟨i, a, r⟩ - ⟨i', a', r'⟩ - h
    simpa [selFam, slotNode, Prod.ext_iff, and_assoc] using h

/-! ## The gadget graph

The four families concatenated. Faithfulness — no loop, no edge named twice —
is the input to every counting argument, and the six cross-family obligations
all fall to the *ports*: as unordered pairs of rung numbers the families use
`{r, r+1}`, `{0, 2}` and `{3, 5}`, `{5, 0}`, and a selector edge is not a pair
of component nodes at all. -/

/-- The gadget's edge list. -/
def hcEdges (k : ℕ) (es : List (V × V)) (vs : List V) :
    List (HCNode k es.length × HCNode k es.length) :=
  (rungFam k es.length).list ++ (crossFam k es.length).list ++ (linkFam k es vs).list ++
    (selFam k es vs).list

/-- The gadget graph: `k` selectors and a cover-testing component per listed
edge, the components at a vertex chained in occurrence order. -/
def hcGraph (k : ℕ) (es : List (V × V)) (vs : List V) : SimpleGraph (HCNode k es.length) :=
  ofEdgeList (hcEdges k es vs)

theorem loopless_hcEdges (k : ℕ) (es : List (V × V)) (vs : List V) :
    ∀ e ∈ hcEdges k es vs, e.1 ≠ e.2 := by
  have hrung : ∀ e ∈ (rungFam k es.length).list, e.1 ≠ e.2 := by
    refine EdgeFamily.loopless_list _ fun ⟨j, b, r⟩ _ ↦ ?_
    simp [rungFam, Fin.ext_iff]
  have hcross : ∀ e ∈ (crossFam k es.length).list, e.1 ≠ e.2 := by
    refine EdgeFamily.loopless_list _ fun ⟨j, b, t⟩ _ ↦ ?_
    cases t <;> simp [crossFam]
  have hlink : ∀ e ∈ (linkFam k es vs).list, e.1 ≠ e.2 := by
    refine EdgeFamily.loopless_list _ fun ⟨a, c⟩ _ ↦ ?_
    simp [linkFam, slotNode]
  have hsel : ∀ e ∈ (selFam k es vs).list, e.1 ≠ e.2 := by
    refine EdgeFamily.loopless_list _ fun ⟨i, a, r⟩ _ ↦ ?_
    simp [selFam, slotNode]
  intro e he
  simp only [hcEdges, List.mem_append] at he
  rcases he with ((he | he) | he) | he
  exacts [hrung e he, hcross e he, hlink e he, hsel e he]

theorem nodup_hcEdgeSyms (k : ℕ) (es : List (V × V)) {vs : List V} (hvs : vs.Nodup) :
    (edgeSyms (hcEdges k es vs)).Nodup := by
  have hrc : ∀ s ∈ edgeSyms (rungFam k es.length).list,
      s ∉ edgeSyms (crossFam k es.length).list := by
    refine EdgeFamily.disjoint_edgeSyms _ _ ?_
    rintro ⟨j, b, r⟩ - ⟨j', b', t⟩ -
    cases t <;> fin_cases r <;> simp [EdgeFamily.sym, rungFam, crossFam]
  have hrl : ∀ s ∈ edgeSyms (rungFam k es.length).list,
      s ∉ edgeSyms (linkFam k es vs).list := by
    refine EdgeFamily.disjoint_edgeSyms _ _ ?_
    rintro ⟨j, b, r⟩ - ⟨a, c⟩ -
    fin_cases r <;> simp [EdgeFamily.sym, rungFam, linkFam, slotNode]
  have hcl : ∀ s ∈ edgeSyms (crossFam k es.length).list,
      s ∉ edgeSyms (linkFam k es vs).list := by
    refine EdgeFamily.disjoint_edgeSyms _ _ ?_
    rintro ⟨j, b, t⟩ - ⟨a, c⟩ -
    cases t <;> simp [EdgeFamily.sym, crossFam, linkFam, slotNode]
  have hsel : ∀ s ∈ edgeSyms ((rungFam k es.length).list ++ (crossFam k es.length).list ++
      (linkFam k es vs).list), s ∉ edgeSyms (selFam k es vs).list := by
    intro s hs hs'
    rw [EdgeFamily.edgeSyms_list, List.mem_map] at hs'
    obtain ⟨⟨i, a, r⟩, -, rfl⟩ := hs'
    simp only [edgeSyms_append, List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · rw [EdgeFamily.edgeSyms_list, List.mem_map] at hs
      obtain ⟨⟨j, b, r'⟩, -, h⟩ := hs
      simp [EdgeFamily.sym, rungFam, selFam, slotNode] at h
    · rw [EdgeFamily.edgeSyms_list, List.mem_map] at hs
      obtain ⟨⟨j, b, t⟩, -, h⟩ := hs
      cases t <;> simp [EdgeFamily.sym, crossFam, selFam, slotNode] at h
    · rw [EdgeFamily.edgeSyms_list, List.mem_map] at hs
      obtain ⟨⟨a', c'⟩, -, h⟩ := hs
      simp [EdgeFamily.sym, linkFam, selFam, slotNode] at h
  have hbool : ([false, true] : List Bool).Nodup := by decide
  refine nodup_edgeSyms_append (nodup_edgeSyms_append (nodup_edgeSyms_append
    ((rungFam k es.length).nodup_edgeSyms_list
      ((List.nodup_finRange _).product (hbool.product (List.nodup_finRange _)))
      symInjOn_rungFam)
    ((crossFam k es.length).nodup_edgeSyms_list
      ((List.nodup_finRange _).product (hbool.product hbool)) symInjOn_crossFam) hrc)
    ((linkFam k es vs).nodup_edgeSyms_list (nodup_linkFam_idx k hvs) (symInjOn_linkFam k)) ?_)
    ((selFam k es vs).nodup_edgeSyms_list (nodup_selFam_idx k hvs) (symInjOn_selFam k)) hsel
  intro s hs
  rw [edgeSyms_append, List.mem_append] at hs
  rcases hs with hs | hs
  · exact hrl s hs
  · exact hcl s hs

end Hardness

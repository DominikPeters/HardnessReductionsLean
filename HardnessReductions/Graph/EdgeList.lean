import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Graphs presented by an explicit edge list

Every gadget graph in this library is built the same way: name the vertices,
write down a list of vertex pairs, and let `SimpleGraph.fromRel` make a graph of
it. This file names that construction once, together with the three things every
client then wants — an adjacency lemma, a decidability instance, and a degree
bound.

A *list* rather than a relation, for three reasons: it is what the size-model
discipline counts, it makes adjacency decidable by plain membership, and it is
the shape the certificate has to reproduce. `fromRel` is forgiving about how the
list is written — a pair may be repeated, oriented either way, or be a loop, and
none of it changes the graph. That forgiveness is what lets a construction emit
one entry per gadget slot without checking for collisions (the circuits of
`VertexCover/BoundedDegree/FromSat3.lean` collapse to a single edge when a
variable occurs once, and nothing has to notice).

## Degrees

`degree_ofEdgeList_le` is the counting half, and it is deliberately stated
against `countP` rather than against a named neighbour set: the far endpoint of
a gadget edge is often not a nameable function of the near one (the predecessor
of a slot in a cyclic circuit, say), while *counting* the entries that touch a
vertex is always a `countP` computation over the families the list is
concatenated from. The slack in the bound — a repeated entry, or a loop, is
counted although it contributes no neighbour — is exactly the slack a
degree-bounded construction can afford.
-/

namespace Hardness

variable {W : Type*}

/-- The graph presented by an explicit list of vertex pairs: two *distinct*
vertices are adjacent when the pair joining them occurs in the list, in either
orientation. -/
def ofEdgeList (l : List (W × W)) : SimpleGraph W :=
  SimpleGraph.fromRel fun u w ↦ (u, w) ∈ l

/-- Adjacency in a list-presented graph, unfolded once and for all. -/
theorem ofEdgeList_adj (l : List (W × W)) (u w : W) :
    (ofEdgeList l).Adj u w ↔ u ≠ w ∧ ((u, w) ∈ l ∨ (w, u) ∈ l) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Building an adjacency: exhibit the entry in its stated orientation. -/
theorem adj_of_mem_ofEdgeList {l : List (W × W)} {u w : W} (hne : u ≠ w)
    (h : (u, w) ∈ l) : (ofEdgeList l).Adj u w :=
  (ofEdgeList_adj l u w).mpr ⟨hne, Or.inl h⟩

/-- Adjacency is a membership test on a list of vertex pairs, so it is
decidable. Not by the default route: list membership is decided through
`LawfulBEq`, which instance search will not reach for a pair of gadget vertices
even though `DecidableEq` is right there. Deciding the equivalent bounded
existential instead needs only the decidable equality. -/
instance edgeListDecidableRel [DecidableEq W] (l : List (W × W)) :
    DecidableRel (fun u w : W ↦ (u, w) ∈ l) := fun u w ↦
  decidable_of_iff (∃ p ∈ l, p = (u, w))
    ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun h ↦ ⟨(u, w), h, rfl⟩⟩

instance [DecidableEq W] (l : List (W × W)) : DecidableRel (ofEdgeList l).Adj := by
  unfold ofEdgeList
  infer_instance

/-! ## Vertex covers

A cover of a list-presented graph is exactly a set meeting every entry — the
convenient statement in both directions, since a construction verifies its
cover family by family and a proof consumes it entry by entry. The `≠` side
condition on the consuming direction is what a loop entry costs; a gadget that
emits none never notices it. -/

/-- Meeting every entry of the list is enough to cover the graph. -/
theorem isVertexCover_ofEdgeList {l : List (W × W)} {c : Set W}
    (h : ∀ p ∈ l, p.1 ∈ c ∨ p.2 ∈ c) : (ofEdgeList l).IsVertexCover c := by
  intro u w hadj
  rcases ((ofEdgeList_adj l u w).mp hadj).2 with hp | hp
  · exact h _ hp
  · exact (h _ hp).symm

/-- A cover of the graph meets every entry of the list — every entry that is
not a loop, the graph having no loops to meet. -/
theorem mem_or_mem_of_isVertexCover {l : List (W × W)} {c : Set W}
    (hc : (ofEdgeList l).IsVertexCover c) {u w : W} (hp : (u, w) ∈ l) (hne : u ≠ w) :
    u ∈ c ∨ w ∈ c :=
  hc (adj_of_mem_ofEdgeList hne hp)

/-! ## Degrees -/

/-- Every neighbour of `v` is the far endpoint of an entry touching `v`. -/
theorem neighborFinset_ofEdgeList_subset [Fintype W] [DecidableEq W]
    (l : List (W × W)) (v : W) :
    (ofEdgeList l).neighborFinset v ⊆
      ((l.filter fun p ↦ decide (p.1 = v ∨ p.2 = v)).map
        fun p ↦ if p.1 = v then p.2 else p.1).toFinset := by
  intro w hw
  rw [SimpleGraph.mem_neighborFinset, ofEdgeList_adj] at hw
  obtain ⟨hne, hor⟩ := hw
  rw [List.mem_toFinset, List.mem_map]
  rcases hor with h | h
  · exact ⟨(v, w), List.mem_filter.mpr ⟨h, by simp⟩, by simp⟩
  · refine ⟨(w, v), List.mem_filter.mpr ⟨h, by simp⟩, ?_⟩
    change (if w = v then v else w) = w
    rw [if_neg fun hc ↦ hne hc.symm]

/-- **The degree bound**: a vertex has at most as many neighbours as there are
entries touching it. The inequality is the point — a repeated entry, a reversed
duplicate and a loop are all counted, and none of them contributes a
neighbour. -/
theorem degree_ofEdgeList_le [Fintype W] [DecidableEq W] (l : List (W × W)) (v : W) :
    (ofEdgeList l).degree v ≤ l.countP fun p ↦ decide (p.1 = v ∨ p.2 = v) := by
  refine le_trans (Finset.card_le_card (neighborFinset_ofEdgeList_subset l v)) ?_
  refine le_trans (List.toFinset_card_le _) ?_
  rw [List.length_map, ← List.countP_eq_length_filter]

/-! ## Counting entries

The three list lemmas a degree computation needs: the families of an edge list
are concatenated, each family is a `map` or a `flatMap` over an index list, and
the count of a family that misses `v` entirely is zero. -/

/-- `countP` distributes over `flatMap`. -/
theorem countP_flatMap {α β : Type*} (p : β → Bool) (l : List α) (f : α → List β) :
    (l.flatMap f).countP p = (l.map fun a ↦ (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]

end Hardness

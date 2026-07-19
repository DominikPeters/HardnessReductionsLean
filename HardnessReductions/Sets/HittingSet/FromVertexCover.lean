import HardnessReductions.Graph.VertexCover.FromSat
import HardnessReductions.Sets.HittingSet

/-!
# Vertex Cover → Hitting Set

The reduction is a change of vocabulary and nothing more: a vertex cover *is* a
hitting set of the edge system. Take the ground set to be the vertices, the
family to have one set per edge — its two endpoints — and keep the threshold.
Hitting every such set means meeting every edge.

Nothing is renamed and no cardinality argument is needed: both problems ask for
a `Finset V` of size `≤ k`, so the two existentials are over the very same
sets and the reduction is `exists_congr` on the condition. Contrast
`Sets/SetCover/FromVertexCover.lean`, the *other* way of turning a graph into a
set system (elements are edges, sets are vertex stars), which does have to
transport selections back and forth along `vertexIdx`/`vertexAt`.
-/

namespace Hardness

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The family of the produced HITTING SET instance: one set per edge of `G` —
the two endpoints of that edge — listed in the order of `G.edgeFinset.toList`.
Noncomputable because listing a `Finset` in some order requires choice; the
`Code` certificate operates on concretely encoded instances instead. -/
noncomputable def edgeEndsFamily : List (Finset V) :=
  G.edgeFinset.toList.map Sym2.toFinset

/-- A member of the edge family is the endpoint set of an edge. -/
theorem mem_edgeEndsFamily {S : Finset V} :
    S ∈ edgeEndsFamily G ↔ ∃ e ∈ G.edgeSet, Sym2.toFinset e = S := by
  rw [edgeEndsFamily, List.mem_map]
  exact exists_congr fun e ↦ and_congr_left' (by
    rw [Finset.mem_toList, mem_edgeFinset])

/-- **The mathematical content of the reduction**: a set of vertices covers
every edge exactly when it hits every endpoint set. -/
theorem isVertexCover_iff_hits_edgeEnds (c : Finset V) :
    G.IsVertexCover ↑c ↔ ∀ S ∈ edgeEndsFamily G, ∃ v ∈ c, v ∈ S := by
  rw [isVertexCover_iff_forall_edge]
  constructor
  · rintro h S hS
    obtain ⟨e, he, rfl⟩ := (mem_edgeEndsFamily G).mp hS
    obtain ⟨v, hv, hve⟩ := h e he
    exact ⟨v, hv, Sym2.mem_toFinset.mpr hve⟩
  · intro h e he
    obtain ⟨v, hv, hve⟩ := h _ ((mem_edgeEndsFamily G).mpr ⟨e, he, rfl⟩)
    exact ⟨v, hv, Sym2.mem_toFinset.mp hve⟩

/-- The same, indexed by family *position* — the form the problem statement
takes. -/
theorem isVertexCover_iff_hits_edgeEndsFamily (c : Finset V) :
    G.IsVertexCover ↑c ↔
      ∀ i : Fin (edgeEndsFamily G).length, ∃ v ∈ c, v ∈ (edgeEndsFamily G)[i.1]'i.isLt :=
  (isVertexCover_iff_hits_edgeEnds G c).trans
    (forall_getElem_iff_forall_mem (edgeEndsFamily G) _).symm

/-- VERTEX COVER reduces to HITTING SET: hit the edges by their endpoints. -/
noncomputable def vertexCoverToHittingSet : VERTEX_COVER ⟶ᵣ HITTING_SET where
  map x := { U := x.V, family := edgeEndsFamily x.G, k := x.k }
  correct x :=
    exists_congr fun c ↦ and_congr_left' (isVertexCover_iff_hits_edgeEndsFamily x.G c)

/-- SAT reduces to HITTING SET, through vertex cover. -/
noncomputable def satToHittingSet : SAT ⟶ᵣ HITTING_SET :=
  satToVertexCover.comp vertexCoverToHittingSet

end Hardness

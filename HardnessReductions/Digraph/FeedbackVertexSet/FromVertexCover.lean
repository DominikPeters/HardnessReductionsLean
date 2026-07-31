import HardnessReductions.Digraph.FeedbackVertexSet
import HardnessReductions.Graph.VertexCover

/-!
# Vertex Cover → Feedback Vertex Set

Karp's transformation, and the cheapest in the catalog: orient every edge both
ways and keep the threshold. The vertex set, the threshold, and even the
witness set are unchanged — only the question is.

What makes it work is that bidirection turns each edge into a two-cycle and
creates no other cycle: after deleting `S`, an arc survives only between two
vertices outside `S` that were adjacent in `G`, and any such arc immediately
gives a two-step cycle. So the remainder is acyclic exactly when it has no
arcs at all, which is exactly the statement that `S` covers every edge.

Both directions of the core lemma spend one tool from
`Digraph/Acyclicity.lean` and nothing else: `acyclic_of_isEmpty_adj` (the
vacuous rank certificate) forward, an explicit two-step `TransGen` loop
backward.
-/

namespace Hardness

variable {V : Type*} (G : SimpleGraph V) (S : Set V)

/-- The mathematical content: after bidirecting `G`, removing `S` leaves an
acyclic digraph exactly when `S` is a vertex cover of `G`.

Note this is an equivalence of *predicates on the same set*, with no
size argument on either side — which is why the reduction can keep the
threshold and the witness untouched. -/
theorem isVertexCover_iff_acyclic_deleteVerts :
    G.IsVertexCover S ↔
      Digraph.Acyclic (Digraph.deleteVerts (Digraph.ofSimpleGraph G) S) := by
  constructor
  · intro hc
    refine Digraph.acyclic_of_isEmpty_adj fun a b ⟨ha, hb, hab⟩ ↦ ?_
    rcases hc hab with h | h
    · exact ha h
    · exact hb h
  · intro h a b hab
    by_contra hc
    push Not at hc
    exact h a (Relation.TransGen.tail
      (Relation.TransGen.single (show (Digraph.deleteVerts (Digraph.ofSimpleGraph G) S).Adj a b
        from ⟨hc.1, hc.2, hab⟩))
      (show (Digraph.deleteVerts (Digraph.ofSimpleGraph G) S).Adj b a
        from ⟨hc.2, hc.1, hab.symm⟩))

/-- `G` has a vertex cover of size at most `k` iff its bidirection has a
feedback vertex set of size at most `k` — the same sets on both sides. -/
theorem exists_vertexCover_iff_exists_feedbackVertexSet (k : ℕ) :
    (∃ s : Finset V, G.IsVertexCover ↑s ∧ s.card ≤ k) ↔
      ∃ S : Finset V,
        Digraph.Acyclic (Digraph.deleteVerts (Digraph.ofSimpleGraph G) ↑S) ∧ S.card ≤ k :=
  exists_congr fun s ↦ and_congr_left' (isVertexCover_iff_acyclic_deleteVerts G ↑s)

/-- VERTEX COVER reduces to FEEDBACK VERTEX SET by orienting every edge both
ways (Karp). The vertex set and the threshold are carried over unchanged, and
so is the witness: a set of vertices is a cover of `G` exactly when its removal
leaves the bidirection acyclic. -/
def vertexCoverToFeedbackVertexSet : VERTEX_COVER ⟶ᵣ FEEDBACK_VERTEX_SET where
  map x :=
    { V := x.V
      D := Digraph.ofSimpleGraph x.G
      k := x.k }
  correct x := exists_vertexCover_iff_exists_feedbackVertexSet x.G x.k

end Hardness

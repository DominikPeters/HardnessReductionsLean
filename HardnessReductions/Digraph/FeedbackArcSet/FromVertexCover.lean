import HardnessReductions.Digraph.FeedbackArcSet
import HardnessReductions.Graph.VertexCover

/-!
# Vertex Cover → Feedback Arc Set

Karp's construction: split every vertex `v` into an in-node `(v, false)` and an
out-node `(v, true)`, joined by an *internal* arc `(v, false) → (v, true)`, and
send every edge of `G` to a pair of arcs `(u, true) → (v, false)` and
`(v, true) → (u, false)`. Vertices are the tagged tuples `V × Bool`, per the
fresh-names convention. The threshold is carried over unchanged.

Cutting the internal arc of `v` is how the construction spends a budget unit on
"choosing `v` for the cover", and the two directions are exactly the two halves
of that reading.

Backward (a cover gives a feedback arc set) is a **rank certificate**: delete
the internal arcs of the covered vertices, and rank the four kinds of node

| node | `v` covered | `v` uncovered |
| --- | --- | --- |
| in-node `(v, false)` | 4 | 2 |
| out-node `(v, true)` | 0 | 3 |

Every surviving arc ascends: a surviving internal arc belongs to an uncovered
vertex (`2 < 3`); an edge arc out of a covered vertex starts at `0`; and an
edge arc out of an *uncovered* vertex must, by the covering property, end at a
covered one (`3 < 4`). That last case is the only place the cover hypothesis
is used.

Forward (a feedback arc set gives a cover) takes the vertex of each cut arc's
*first* endpoint — uniformly, since both arc shapes put the relevant vertex
first. If an edge `{u, v}` were left uncovered, all four arcs of the square

`(u, false) → (u, true) → (v, false) → (v, true) → (u, false)`

would survive, and the square is a cycle. This is what Karp's construction
emits both orientations of an edge for.
-/

namespace Hardness

variable {V : Type*} (G : SimpleGraph V)

/-- Adjacency of the vertex-splitting gadget: each vertex's in-node points at
its out-node, and each *ordered* adjacent pair `(u, v)` contributes an arc from
`u`'s out-node to `v`'s in-node. -/
def splitAdj : V × Bool → V × Bool → Prop
  | (u, false), (v, true) => u = v
  | (u, true), (v, false) => G.Adj u v
  | _, _ => False

/-- The vertex-splitting gadget digraph. -/
def splitDigraph : Digraph (V × Bool) := ⟨splitAdj G⟩

@[simp]
theorem splitDigraph_adj_in_out (u v : V) :
    (splitDigraph G).Adj (u, false) (v, true) ↔ u = v := Iff.rfl

@[simp]
theorem splitDigraph_adj_out_in (u v : V) :
    (splitDigraph G).Adj (u, true) (v, false) ↔ G.Adj u v := Iff.rfl

@[simp]
theorem splitDigraph_not_adj_in_in (u v : V) :
    ¬ (splitDigraph G).Adj (u, false) (v, false) := id

@[simp]
theorem splitDigraph_not_adj_out_out (u v : V) :
    ¬ (splitDigraph G).Adj (u, true) (v, true) := id

/-- Gadget adjacency is decidable — required by the instance fields of the
produced `DigraphThresholdInstance`. -/
instance splitDigraphDecidableAdj [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (splitDigraph G).Adj := fun a b ↦
  match a, b with
  | (u, false), (v, true) => inferInstanceAs (Decidable (u = v))
  | (u, true), (v, false) => inferInstanceAs (Decidable (G.Adj u v))
  | (_, false), (_, false) => inferInstanceAs (Decidable False)
  | (_, true), (_, true) => inferInstanceAs (Decidable False)

/-- The internal arc of a vertex: the one a feedback arc set cuts to pay for
covering that vertex. -/
def internalArc (v : V) : (V × Bool) × (V × Bool) := ((v, false), (v, true))

/-- The mathematical content of the reduction: `G` has a vertex cover of size
at most `k` iff its vertex-splitting gadget has a feedback arc set of size at
most `k`. -/
theorem exists_vertexCover_iff_exists_feedbackArcSet (k : ℕ) :
    (∃ s : Finset V, G.IsVertexCover ↑s ∧ s.card ≤ k) ↔
      ∃ F : Finset ((V × Bool) × (V × Bool)), (∀ p ∈ F, (splitDigraph G).Adj p.1 p.2) ∧
        Digraph.Acyclic (Digraph.deleteArcs (splitDigraph G) ↑F) ∧ F.card ≤ k := by
  classical
  constructor
  · rintro ⟨s, hs, hcard⟩
    refine ⟨s.image (internalArc (V := V)), ?_, ?_, Finset.card_image_le.trans hcard⟩
    · intro p hp
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
      exact rfl
    · -- the rank table: in-nodes 4/2, out-nodes 0/3, covered/uncovered
      refine Digraph.acyclic_of_rank
        (fun p ↦ match p with
          | (v, false) => if v ∈ s then 4 else 2
          | (v, true) => if v ∈ s then 0 else 3) ?_
      rintro ⟨u, bu⟩ ⟨v, bv⟩ ⟨hadj, hnot⟩
      cases bu <;> cases bv
      · exact absurd hadj (by simp)
      · -- a surviving internal arc: its vertex is uncovered, `2 < 3`
        obtain rfl : u = v := hadj
        have hu : u ∉ s := fun h ↦ hnot (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem (internalArc (V := V)) h))
        simp [hu]
      · -- an edge arc: covered tail ranks `0`, otherwise the head is covered
        have hadj' : G.Adj u v := hadj
        by_cases hu : u ∈ s
        · simp only [if_pos hu]
          split_ifs <;> omega
        · have hv : v ∈ s := by
            rcases hs hadj' with h | h
            · exact absurd (Finset.mem_coe.mp h) hu
            · exact Finset.mem_coe.mp h
          simp [hu, hv]
      · exact absurd hadj (by simp)
  · rintro ⟨F, harc, hacyc, hcard⟩
    refine ⟨F.image (fun p ↦ p.1.1), ?_, Finset.card_image_le.trans hcard⟩
    intro a b hab
    by_contra hc
    push Not at hc
    obtain ⟨ha, hb⟩ := hc
    -- neither endpoint is the first-endpoint vertex of a cut arc, so all four
    -- arcs of the square survive
    have key : ∀ p : (V × Bool) × (V × Bool), p ∈ F → p.1.1 ∈ F.image (fun q ↦ q.1.1) :=
      fun p hp ↦ Finset.mem_image_of_mem _ hp
    have h1 : ((a, false), (a, true)) ∉ (↑F : Set ((V × Bool) × (V × Bool))) :=
      fun h ↦ ha (Finset.mem_coe.mpr (key _ (Finset.mem_coe.mp h)))
    have h2 : ((a, true), (b, false)) ∉ (↑F : Set ((V × Bool) × (V × Bool))) :=
      fun h ↦ ha (Finset.mem_coe.mpr (key _ (Finset.mem_coe.mp h)))
    have h3 : ((b, false), (b, true)) ∉ (↑F : Set ((V × Bool) × (V × Bool))) :=
      fun h ↦ hb (Finset.mem_coe.mpr (key _ (Finset.mem_coe.mp h)))
    have h4 : ((b, true), (a, false)) ∉ (↑F : Set ((V × Bool) × (V × Bool))) :=
      fun h ↦ hb (Finset.mem_coe.mpr (key _ (Finset.mem_coe.mp h)))
    have s1 : (Digraph.deleteArcs (splitDigraph G) ↑F).Adj (a, false) (a, true) := ⟨rfl, h1⟩
    have s2 : (Digraph.deleteArcs (splitDigraph G) ↑F).Adj (a, true) (b, false) := ⟨hab, h2⟩
    have s3 : (Digraph.deleteArcs (splitDigraph G) ↑F).Adj (b, false) (b, true) := ⟨rfl, h3⟩
    have s4 : (Digraph.deleteArcs (splitDigraph G) ↑F).Adj (b, true) (a, false) := ⟨hab.symm, h4⟩
    exact hacyc (a, false) ((((Relation.TransGen.single s1).tail s2).tail s3).tail s4)

/-- VERTEX COVER reduces to FEEDBACK ARC SET by splitting every vertex into an
in-node and an out-node joined by an internal arc, and routing every edge from
out-node to in-node in both directions (Karp). The threshold is unchanged:
cutting a vertex's internal arc is what it costs to cover that vertex. -/
def vertexCoverToFeedbackArcSet : VERTEX_COVER ⟶ᵣ FEEDBACK_ARC_SET where
  map x :=
    { V := x.V × Bool
      D := splitDigraph x.G
      k := x.k }
  correct x := exists_vertexCover_iff_exists_feedbackArcSet x.G x.k

end Hardness

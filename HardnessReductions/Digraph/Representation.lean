import HardnessReductions.Digraph.Encoding
import HardnessReductions.Digraph.FeedbackVertexSet.FromVertexCover.Certified
import HardnessReductions.Digraph.FeedbackArcSet.FromVertexCover.Adequacy
import HardnessReductions.Graph.Representation

/-!
# Representation: the bundled digraph problems are their concrete encodings

The domain's half of the standing obligation: each concrete problem is
*defined* as the pullback of its bundled problem along `decodeDigraph`, and
this file proves that the pullback loses no instance and invents none, so that
certified conclusions about concrete instances transfer to the bundled
problems by composition.

* `encodeDigraph` numbers the vertices (`Fintype.equivFin`), lists every arc as
  an *ordered* index pair, and passes the threshold through.
* `encodeDigraph_adj` is the round trip, in the adjacency-correspondence form
  the entries' renaming-invariance lemmas consume. It is shorter than its
  graph counterpart for a structural reason: the decoder reads ordered pairs,
  so there is no orientation case split and no distinctness side condition.
* `<problem>ToConcrete` and `concreteTo<Problem>` are the representation pair
  per entry; the decode direction is definitional.

`encodeDigraph` is noncomputable and deliberately not a `Code` program, for the
same reason as `encodeGraph`: a bundled instance carries an arbitrary
`Fintype`, which is not `Ty`-data, so encoding is not a computational step of
any pipeline but the statement that the concrete side speaks about all
digraphs.
-/

namespace Hardness
namespace Cert

/-! ## The encoding map -/

/-- Encode a bundled digraph instance concretely: number the vertices by
`Fintype.equivFin`, list every arc as an ordered pair of numbers, pass the
threshold through. Vertex labels are irrelevant under the decoding — only the
length of the list matters — so the list is a run of zeros. -/
noncomputable def encodeDigraph (x : DigraphThresholdInstance) : DigraphTy.denote :=
  (List.replicate (Fintype.card x.V) 0,
    ((Finset.univ.filter fun p : x.V × x.V ↦ x.D.Adj p.1 p.2).toList.map
        (fun p ↦ ((Fintype.equivFin x.V p.1 : ℕ), (Fintype.equivFin x.V p.2 : ℕ))),
      x.k))

theorem length_encodeDigraph_verts (x : DigraphThresholdInstance) :
    (encodeDigraph x).1.length = Fintype.card x.V := by
  simp [encodeDigraph]

/-- The vertex bijection underlying the encoding: `Fintype.equivFin`'s
numbering, read as positions of the encoded vertex list. -/
noncomputable def encodeDigraphEquiv (x : DigraphThresholdInstance) :
    x.V ≃ Fin (encodeDigraph x).1.length :=
  (Fintype.equivFin x.V).trans (finCongr (length_encodeDigraph_verts x).symm)

@[simp] theorem encodeDigraphEquiv_val (x : DigraphThresholdInstance) (v : x.V) :
    (encodeDigraphEquiv x v : ℕ) = (Fintype.equivFin x.V v : ℕ) := rfl

/-- Membership in the encoded arc list: exactly the images of the arcs. -/
theorem mem_encodeDigraph_arcs (x : DigraphThresholdInstance) (a b : ℕ) :
    (a, b) ∈ (encodeDigraph x).2.1 ↔
      ∃ u v : x.V, x.D.Adj u v ∧
        (Fintype.equivFin x.V u : ℕ) = a ∧ (Fintype.equivFin x.V v : ℕ) = b := by
  simp only [encodeDigraph, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq, Prod.exists]

/-- **The round trip**: adjacency of the bundled digraph is adjacency of the
decoded encoding, across `encodeDigraphEquiv`. This is the hypothesis the
renaming-invariance lemmas of the domain consume. -/
theorem encodeDigraph_adj (x : DigraphThresholdInstance) (u v : x.V) :
    x.D.Adj u v ↔ (decodeDigraph (encodeDigraph x)).D.Adj
      (encodeDigraphEquiv x u) (encodeDigraphEquiv x v) := by
  rw [decodeDigraph_adj, mem_encodeDigraph_arcs]
  constructor
  · exact fun h ↦ ⟨u, v, h, rfl, rfl⟩
  · rintro ⟨u', v', hadj, hu, hv⟩
    obtain rfl : u' = u := (Fintype.equivFin x.V).injective (Fin.val_injective hu)
    obtain rfl : v' = v := (Fintype.equivFin x.V).injective (Fin.val_injective hv)
    exact hadj

/-! ## The representation pairs -/

/-- FEEDBACK VERTEX SET is faithfully represented by its concrete encoding. -/
noncomputable def feedbackVertexSetToConcrete :
    FEEDBACK_VERTEX_SET ⟶ᵣ Concrete.FEEDBACK_VERTEX_SET :=
  ⟨encodeDigraph, fun x ↦
    exists_feedbackVertexSet_iff_of_equiv (encodeDigraphEquiv x) (encodeDigraph_adj x) x.k⟩

/-- Concrete FEEDBACK VERTEX SET interprets back: definitional. -/
def concreteToFeedbackVertexSet : Concrete.FEEDBACK_VERTEX_SET ⟶ᵣ FEEDBACK_VERTEX_SET :=
  ⟨decodeDigraph, fun _ ↦ Iff.rfl⟩

/-- FEEDBACK ARC SET is faithfully represented by its concrete encoding. -/
noncomputable def feedbackArcSetToConcrete :
    FEEDBACK_ARC_SET ⟶ᵣ Concrete.FEEDBACK_ARC_SET :=
  ⟨encodeDigraph, fun x ↦
    exists_feedbackArcSet_iff_of_equiv (encodeDigraphEquiv x) (encodeDigraph_adj x) x.k⟩

/-- Concrete FEEDBACK ARC SET interprets back: definitional. -/
def concreteToFeedbackArcSet : Concrete.FEEDBACK_ARC_SET ⟶ᵣ FEEDBACK_ARC_SET :=
  ⟨decodeDigraph, fun _ ↦ Iff.rfl⟩

/-- Encode a thresholdless digraph via the shared encoding, supplying `0` for
the unused threshold. -/
noncomputable def encodeDigraphInstance (x : DigraphInstance) : DigraphTy.denote :=
  encodeDigraph (x.withThreshold 0)

/-- DIRECTED HAMILTONIAN CIRCUIT is faithfully represented by its concrete encoding. -/
noncomputable def directedHamiltonianCircuitToConcrete :
    DIRECTED_HAMILTONIAN_CIRCUIT ⟶ᵣ Concrete.DIRECTED_HAMILTONIAN_CIRCUIT :=
  ⟨encodeDigraphInstance, fun x ↦ digraphHamiltonian_iff_of_equiv
    (encodeDigraphEquiv (x.withThreshold 0)) (encodeDigraph_adj (x.withThreshold 0))⟩

/-- Concrete DIRECTED HAMILTONIAN CIRCUIT interprets back by forgetting the threshold. -/
def concreteToDirectedHamiltonianCircuit :
    Concrete.DIRECTED_HAMILTONIAN_CIRCUIT ⟶ᵣ DIRECTED_HAMILTONIAN_CIRCUIT :=
  ⟨fun y ↦ (decodeDigraph y).forgetThreshold, fun _ ↦ Iff.rfl⟩

/-! ## The loop, closed across two domains

The representation pairs of different domains compose, so a certificate is
enough to recover a reduction between bundled problems of *different* domains:
these two go from a graph problem to a digraph problem with nothing but the
graph domain's encode direction, the certified program, and this domain's
decode direction in between. -/

noncomputable example : VERTEX_COVER ⟶ᵣ FEEDBACK_VERTEX_SET :=
  vertexCoverToConcrete.comp (vcToFvsCertified.toReduction.comp concreteToFeedbackVertexSet)

noncomputable example : VERTEX_COVER ⟶ᵣ FEEDBACK_ARC_SET :=
  vertexCoverToConcrete.comp (vcToFasCertified.toReduction.comp concreteToFeedbackArcSet)

end Cert
end Hardness

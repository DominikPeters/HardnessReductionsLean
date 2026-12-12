import HardnessReductions.Cert.Bridge
import HardnessReductions.Digraph.FeedbackVertexSet
import HardnessReductions.Digraph.FeedbackArcSet
import HardnessReductions.Digraph.DirectedHamiltonianCircuit

/-!
# Concrete encoding of digraph instances

A concrete digraph instance is `(vertices, (arcs, k))` — the
same shape as a concrete graph instance, and deliberately the *same* `Ty`, so
that a program feeding a digraph problem from a graph problem needs no
conversion step between the two encodings. Thresholdless problems ignore `k`.

## Decoding discipline

What differs from `decodeGraph` is the reading, not the shape. Vertices are
again the positions of the explicit vertex list, and arcs are again index
pairs, but the pairs are read as **ordered**: `(i, j)` is an arc from `i` to
`j` and says nothing about `j → i`. Two consequences, both of which a program
emitting arcs has to respect:

* there is no symmetrization, so a program copying a graph's adjacencies into
  a digraph must emit each edge in both orientations itself;
* a diagonal pair `(i, i)` in range decodes to a **self-loop** rather than to
  nothing. Loops are legitimate digraphs here (`Digraph/Defs.lean`), which is
  what keeps decoding total with no rule beyond the range check — but it also
  means a program that copies raw index pairs from a graph instance must drop
  the diagonal itself, since the graph decoder ignores diagonal pairs and the
  digraph decoder does not.

Out-of-range pairs contribute nothing, as everywhere.
-/

namespace Hardness
namespace Cert

/-- Concrete digraph-with-threshold instances: `(vertices, (arcs, k))`. The
same `Ty` as `GraphTy`; the decoders differ, not the data. -/
abbrev DigraphTy : Ty := .pair (.list .nat) (.pair (.list (.pair .nat .nat)) .nat)

/-- Decode a concrete digraph instance `(vs, (as, k))`. Vertices are the
positions of `vs`, arcs are the *ordered* in-range index pairs; out-of-range
pairs are ignored and diagonal ones become self-loops, so decoding is
total. -/
def decodeDigraph (x : DigraphTy.denote) : DigraphThresholdInstance where
  V := Fin x.1.length
  D := ⟨fun i j ↦ (i.val, j.val) ∈ x.2.1⟩
  k := x.2.2

/-- Adjacency in a decoded digraph: membership of the ordered index pair. No
`fromRel` to unfold and no distinctness side condition — the whole difference
between this domain's decoder and the graph domain's. -/
@[simp]
theorem decodeDigraph_adj (x : DigraphTy.denote) (i j : (decodeDigraph x).V) :
    (decodeDigraph x).D.Adj i j ↔ (i.val, j.val) ∈ x.2.1 := Iff.rfl

namespace Concrete

/-- FEEDBACK VERTEX SET on concrete digraph instances. -/
def FEEDBACK_VERTEX_SET : Problem DigraphTy.denote :=
  Hardness.FEEDBACK_VERTEX_SET.comap decodeDigraph

/-- FEEDBACK ARC SET on concrete digraph instances. Both feedback problems
decode through `decodeDigraph`: they ask different questions of one
Garey–Johnson instance, so they share one encoding. -/
def FEEDBACK_ARC_SET : Problem DigraphTy.denote :=
  Hardness.FEEDBACK_ARC_SET.comap decodeDigraph

/-- DIRECTED HAMILTONIAN CIRCUIT on concrete digraph instances. The threshold
coordinate is ignored; the ordered arcs, including loops, are read as usual. -/
def DIRECTED_HAMILTONIAN_CIRCUIT : Problem DigraphTy.denote :=
  Hardness.DIRECTED_HAMILTONIAN_CIRCUIT.comap fun y ↦ (decodeDigraph y).forgetThreshold

end Concrete

end Cert
end Hardness

import HardnessReductions.Cert.Language
import HardnessReductions.Graph.Clique
import HardnessReductions.Graph.IndepSet
import HardnessReductions.Graph.VertexCover

/-!
# Concrete encoding of graph instances

A concrete graph-with-threshold instance is `(vertices, (edges, k))` with an
explicit vertex list (the size-model discipline: isolated vertices count).

## Decoding discipline

Decoding must be **total**: every value of the concrete type means *some*
instance, so no well-formedness side conditions infect the reduction
statements. This forces a design decision, because ill-formed inputs
(duplicate vertex labels, out-of-range edges) have to mean something. We take
the vertices of a concrete instance `(vs, (es, k))` to be the *positions* of
the explicit vertex list (`Fin vs.length`) — so the list length is the domain
size, as the size-model discipline demands — and edges to be index pairs;
out-of-range or diagonal index pairs contribute no adjacencies. With entries
of `vs` mere labels, `Fintype.card = vs.length` holds by construction, which
is exactly what makes the arithmetic of programs like `isToVcCode` (which
computes `vs.length - k`) honest.
-/

namespace Hardness
namespace Cert

/-- Concrete graph-with-threshold instances: `(vertices, (edges, k))`. -/
def GraphTy : Ty := .pair (.list .nat) (.pair (.list (.pair .nat .nat)) .nat)

/-- The vertex list of a concrete graph instance. -/
def gVertices : Code GraphTy (.list .nat) := .fst

/-- The edge list of a concrete graph instance. -/
def gEdges : Code GraphTy (.list (.pair .nat .nat)) := .comp .snd .fst

/-- The threshold of a concrete graph instance. -/
def gThreshold : Code GraphTy .nat := .comp .snd .snd

/-- The number of vertices of a concrete graph instance. -/
def gNumVertices : Code GraphTy .nat := .comp gVertices .listLen

/-- Decode a concrete graph instance `(vs, (es, k))`. Vertices are the
positions of `vs` (entries are mere labels; the list supplies the domain size),
edges are index pairs; junk (out-of-range, diagonal) pairs are ignored, so
decoding is total. -/
def decodeGraph (x : GraphTy.denote) : GraphThresholdInstance where
  V := Fin x.1.length
  G := SimpleGraph.fromRel fun i j ↦ (i.val, j.val) ∈ x.2.1
  k := x.2.2

namespace Concrete

/-- CLIQUE on concrete graph instances. -/
def CLIQUE : Problem GraphTy.denote :=
  Hardness.CLIQUE.comap decodeGraph

/-- INDEPENDENT SET on concrete graph instances. -/
def INDEPENDENT_SET : Problem GraphTy.denote :=
  Hardness.INDEPENDENT_SET.comap decodeGraph

/-- VERTEX COVER on concrete graph instances. -/
def VERTEX_COVER : Problem GraphTy.denote :=
  Hardness.VERTEX_COVER.comap decodeGraph

end Concrete

end Cert
end Hardness

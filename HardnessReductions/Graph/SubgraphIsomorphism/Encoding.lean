import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.SubgraphIsomorphism

/-!
# Concrete encoding of graph-pair instances

SUBGRAPH ISOMORPHISM asks a question about *two* graphs, so its instances are
not the shared `GraphTy` of the single-graph entries; the encoding lives here
rather than in `Graph/Encoding.lean` for the reason `Logic/Sat/Encoding.lean`
does — the instance type belongs to one problem family.

A concrete graph-pair instance is just a pair of concrete graph instances, so
nothing new has to be decided about junk: each half decodes by `decodeGraph`,
whose threshold coordinate both halves ignore (the junk-tolerance convention
already used by HAMILTONIAN CIRCUIT), and every lemma of the single-graph
toolkit — `decodeGraph_adj`, `goodEdges`, `positions` — applies to each half
unchanged.
-/

namespace Hardness
namespace Cert

/-- Concrete graph-pair instances: a host encoding and a pattern encoding. -/
abbrev GraphPairTy : Ty := .pair GraphTy GraphTy

/-- Decode a concrete graph-pair instance: decode each half and forget its
threshold coordinate. -/
def decodeGraphPair (y : GraphPairTy.denote) : GraphPairInstance where
  host := (decodeGraph y.1).forgetThreshold
  pattern := (decodeGraph y.2).forgetThreshold

namespace Concrete

/-- SUBGRAPH ISOMORPHISM on concrete graph-pair instances. -/
def SUBGRAPH_ISOMORPHISM : Problem GraphPairTy.denote :=
  Hardness.SUBGRAPH_ISOMORPHISM.comap decodeGraphPair

/-- Unfolding of `Concrete.SUBGRAPH_ISOMORPHISM`: an injective, edge-preserving
map from the positions of the pattern's vertex list to those of the host's. -/
theorem subgraphIso_iff (y : GraphPairTy.denote) :
    SUBGRAPH_ISOMORPHISM y ↔
      ∃ f : Fin y.2.1.length → Fin y.1.1.length, Function.Injective f ∧
        ∀ u v : Fin y.2.1.length,
          (decodeGraph y.2).G.Adj u v → (decodeGraph y.1).G.Adj (f u) (f v) :=
  Iff.rfl

end Concrete

end Cert
end Hardness

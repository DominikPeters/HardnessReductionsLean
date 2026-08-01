import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Graph instances

The shared instance types of the graph problems: a bundled finite graph with
decidable adjacency, with a numeric threshold (`CLIQUE`, `INDEPENDENT_SET`,
`VERTEX_COVER`) or without one (`HAMILTONIAN_CIRCUIT`). We use mathlib's
`SimpleGraph` so that correctness proofs can lean on the existing clique /
independent set / vertex cover / Hamiltonicity API.

The two types are kept apart rather than having the thresholdless problems
ignore a junk `k`: the *mathematical* layer should state exactly the
Garey–Johnson instance. Junk-tolerance is a convention of the concrete layer,
where a graph problem without a threshold still decodes from the shared
`GraphTy` and ignores that coordinate; it is not a licence for junk fields in
abstract statements.
-/

namespace Hardness

/-- An instance of a graph problem with a numeric threshold: a finite graph with
decidable equality and adjacency, together with a natural number `k`. -/
structure GraphThresholdInstance : Type 1 where
  /-- The vertex type. -/
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  /-- The graph. -/
  G : SimpleGraph V
  [decAdj : DecidableRel G.Adj]
  /-- The threshold. -/
  k : ℕ

attribute [instance] GraphThresholdInstance.fintypeV GraphThresholdInstance.decEqV
  GraphThresholdInstance.decAdj

/-- An instance of a graph problem without a threshold: a finite graph with
decidable equality and adjacency. The instance type of `HAMILTONIAN_CIRCUIT`
(and, later, of HAMILTONIAN PATH). -/
structure GraphInstance : Type 1 where
  /-- The vertex type. -/
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  /-- The graph. -/
  G : SimpleGraph V
  [decAdj : DecidableRel G.Adj]

attribute [instance] GraphInstance.fintypeV GraphInstance.decEqV GraphInstance.decAdj

/-- An instance of a graph problem posed about *two* graphs, a host and a
pattern: the instance type of `SUBGRAPH_ISOMORPHISM`. Both halves are ordinary
thresholdless graph instances, so their `Fintype` / `DecidableEq` / decidable
adjacency travel with them and nothing has to be re-registered here. -/
structure GraphPairInstance : Type 1 where
  /-- The graph searched in. -/
  host : GraphInstance
  /-- The graph searched for. -/
  pattern : GraphInstance

/-- Forget a threshold. The concrete layer has one encoding of a graph, whose
threshold coordinate a thresholdless problem simply ignores, so the decoder for
`HAMILTONIAN_CIRCUIT` is `decodeGraph` composed with this. -/
def GraphThresholdInstance.forgetThreshold (x : GraphThresholdInstance) : GraphInstance where
  V := x.V
  G := x.G

/-- Supply a threshold. Used the other way round, to encode a thresholdless
instance through the graph encoding; the value is junk, and the round-trip
theorem is what says so. -/
def GraphInstance.withThreshold (x : GraphInstance) (k : ℕ) : GraphThresholdInstance where
  V := x.V
  G := x.G
  k := k

end Hardness

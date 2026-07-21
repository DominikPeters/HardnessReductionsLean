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

end Hardness

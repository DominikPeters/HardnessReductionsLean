import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Graph instances with a threshold

The shared instance type of the graph problems (`CLIQUE`, `INDEPENDENT_SET`,
`VERTEX_COVER`): a bundled finite graph with decidable adjacency, together
with a numeric threshold `k`. We use mathlib's `SimpleGraph` so that
correctness proofs can lean on the existing clique / independent set / vertex
cover API.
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

end Hardness

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import HardnessReductions.Core

/-!
# Graph decision problems

Instances are bundled finite graphs with decidable adjacency, together with a
numeric threshold `k`. We use mathlib's `SimpleGraph` so that correctness proofs
can lean on the existing clique / independent set / vertex cover API.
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

/-- CLIQUE: does `G` contain `k` pairwise-adjacent vertices? -/
def CLIQUE : Problem GraphThresholdInstance :=
  fun x ↦ ∃ s : Finset x.V, x.G.IsClique ↑s ∧ x.k ≤ s.card

/-- INDEPENDENT SET: does `G` contain `k` pairwise-nonadjacent vertices? -/
def INDEPENDENT_SET : Problem GraphThresholdInstance :=
  fun x ↦ ∃ s : Finset x.V, x.G.IsIndepSet ↑s ∧ x.k ≤ s.card

/-- VERTEX COVER: is there a set of at most `k` vertices meeting every edge? -/
def VERTEX_COVER : Problem GraphThresholdInstance :=
  fun x ↦ ∃ s : Finset x.V, x.G.IsVertexCover ↑s ∧ s.card ≤ x.k

end Hardness

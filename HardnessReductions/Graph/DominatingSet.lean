import HardnessReductions.Core
import HardnessReductions.Graph.Defs

/-!
# DOMINATING SET

Is there a set of at most `k` vertices such that every vertex either belongs
to the set or is adjacent to a member?

Mathlib has no dominating-set theory, so the predicate is defined here.

Hardness proof (in `DominatingSet/`): from VERTEX COVER
(`FromVertexCover.lean`, the edge-vertex gadget with the isolated-vertex
correction `k ↦ k + #isolated`; certified in
`FromVertexCover/Certified.lean`, where the argument is redone directly on
concrete graphs because duplicate edges rule out transporting it).
-/

namespace Hardness

/-- A set of vertices dominating the graph: every vertex is in the set or
adjacent to a member. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ v, ∃ u ∈ s, u = v ∨ G.Adj u v

/-- DOMINATING SET: is there a set of at most `k` vertices dominating the
graph? -/
def DOMINATING_SET : Problem GraphThresholdInstance :=
  fun x ↦ ∃ s : Finset x.V, IsDominatingSet x.G s ∧ s.card ≤ x.k

end Hardness

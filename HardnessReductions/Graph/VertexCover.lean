import Mathlib.Combinatorics.SimpleGraph.VertexCover
import HardnessReductions.Core
import HardnessReductions.Graph.Defs

/-!
# VERTEX COVER

Is there a set of at most `k` vertices meeting every edge?

Hardness proofs (in `VertexCover/`): from INDEPENDENT SET
(`FromIndepSet.lean`, `k ↦ n - k`; certified in
`FromIndepSet/Certified.lean`) and from SAT (`FromSat.lean`, by composition;
certified in `FromSat/Certified.lean`).
-/

namespace Hardness

/-- VERTEX COVER: is there a set of at most `k` vertices meeting every edge? -/
def VERTEX_COVER : Problem GraphThresholdInstance :=
  fun x ↦ ∃ s : Finset x.V, x.G.IsVertexCover ↑s ∧ s.card ≤ x.k

end Hardness

import Mathlib.Combinatorics.SimpleGraph.Clique
import HardnessReductions.Core
import HardnessReductions.Graph.Defs

/-!
# INDEPENDENT SET

Does the graph contain `k` pairwise-nonadjacent vertices?

Hardness proofs (in `IndepSet/`): from CLIQUE (`FromClique.lean`,
complementation; certified in `Graph/Clique/FromIndepSet/Certified.lean`,
where one program serves both directions), from VERTEX COVER
(`FromVertexCover.lean`, `k ↦ n - k`; certified in
`FromVertexCover/Certified.lean`, branchlessly), and from SAT
(`FromSat.lean`, by composition; certified in `FromSat/Certified.lean`).
-/

namespace Hardness

/-- INDEPENDENT SET: does `G` contain `k` pairwise-nonadjacent vertices? -/
def INDEPENDENT_SET : Problem GraphThresholdInstance :=
  fun x ↦ ∃ s : Finset x.V, x.G.IsIndepSet ↑s ∧ x.k ≤ s.card

end Hardness

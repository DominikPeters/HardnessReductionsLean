import Mathlib.Combinatorics.SimpleGraph.Clique
import HardnessReductions.Core
import HardnessReductions.Graph.Defs

/-!
# INDEPENDENT SET

Does the graph contain `k` pairwise-nonadjacent vertices?

Hardness proofs (in `IndepSet/`): from CLIQUE (`FromClique.lean`,
complementation; certified in `Graph/Clique/FromIndepSet/Certified.lean`,
where one program serves both directions), from VERTEX COVER
(`FromVertexCover.lean`, `k ↦ n - k`), and from SAT (`FromSat.lean`, by
composition).
-/

namespace Hardness

/-- INDEPENDENT SET: does `G` contain `k` pairwise-nonadjacent vertices? -/
def INDEPENDENT_SET : Problem GraphThresholdInstance :=
  fun x ↦ ∃ s : Finset x.V, x.G.IsIndepSet ↑s ∧ x.k ≤ s.card

end Hardness

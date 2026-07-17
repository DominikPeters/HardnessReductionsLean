import Mathlib.Combinatorics.SimpleGraph.Clique
import HardnessReductions.Core
import HardnessReductions.Graph.Defs

/-!
# CLIQUE

Does the graph contain `k` pairwise-adjacent vertices?

Hardness proofs (in `Clique/`): from SAT (`FromSat.lean`, the occurrence
graph; certified in `FromSat/Code.lean` and `FromSat/Adequacy.lean`), from
INDEPENDENT SET (`FromIndepSet.lean`, complementation; certified in
`FromIndepSet/Certified.lean`), and from VERTEX COVER
(`FromVertexCover.lean`, by composition).
-/

namespace Hardness

/-- CLIQUE: does `G` contain `k` pairwise-adjacent vertices? -/
def CLIQUE : Problem GraphThresholdInstance :=
  fun x ↦ ∃ s : Finset x.V, x.G.IsClique ↑s ∧ x.k ≤ s.card

end Hardness

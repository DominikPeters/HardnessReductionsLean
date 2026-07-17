import HardnessReductions.Graph.Clique.FromIndepSet
import HardnessReductions.Graph.IndepSet.FromVertexCover

/-!
# Vertex Cover → Clique

By composition through INDEPENDENT SET — the payoff of the reduction graph:
once the edges exist, further hardness transfers are one-liners.
-/

namespace Hardness

/-- VERTEX COVER reduces to CLIQUE (via INDEPENDENT SET). -/
def vertexCoverToClique : VERTEX_COVER ⟶ᵣ CLIQUE :=
  vertexCoverToIndepSet.comp indepSetToClique

end Hardness

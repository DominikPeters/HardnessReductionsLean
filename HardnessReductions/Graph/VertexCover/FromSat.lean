import HardnessReductions.Graph.IndepSet.FromSat
import HardnessReductions.Graph.VertexCover.FromIndepSet

/-!
# SAT → Vertex Cover

By composition through CLIQUE and INDEPENDENT SET — the payoff of the
reduction graph: once the edges exist, further hardness transfers are
one-liners.
-/

namespace Hardness

/-- SAT reduces to VERTEX COVER (via CLIQUE and INDEPENDENT SET). -/
def satToVertexCover : SAT ⟶ᵣ VERTEX_COVER :=
  satToIndepSet.comp indepSetToVertexCover

end Hardness

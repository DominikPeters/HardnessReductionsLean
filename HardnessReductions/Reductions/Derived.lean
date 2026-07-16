import HardnessReductions.Reductions.CliqueIndepSet
import HardnessReductions.Reductions.IndepSetVertexCover
import HardnessReductions.Reductions.VertexCoverIndepSet
import HardnessReductions.Reductions.SatClique

/-!
# Derived reductions

Compositions of the base reductions — the payoff of the reduction graph:
once the edges exist, further hardness transfers are one-liners.
-/

namespace Hardness

/-- VERTEX COVER reduces to CLIQUE (via INDEPENDENT SET). -/
def vertexCoverToClique : VERTEX_COVER ⟶ᵣ CLIQUE :=
  vertexCoverToIndepSet.comp indepSetToClique

/-- SAT reduces to INDEPENDENT SET (via CLIQUE). -/
def satToIndepSet : SAT ⟶ᵣ INDEPENDENT_SET :=
  satToClique.comp cliqueToIndepSet

/-- SAT reduces to VERTEX COVER (via CLIQUE and INDEPENDENT SET). -/
def satToVertexCover : SAT ⟶ᵣ VERTEX_COVER :=
  satToIndepSet.comp indepSetToVertexCover

end Hardness

import HardnessReductions.Graph.Clique.FromSat
import HardnessReductions.Graph.IndepSet.FromClique

/-!
# SAT → Independent Set

By composition through CLIQUE — the payoff of the reduction graph: once the
edges exist, further hardness transfers are one-liners.
-/

namespace Hardness

/-- SAT reduces to INDEPENDENT SET (via CLIQUE). -/
def satToIndepSet : SAT ⟶ᵣ INDEPENDENT_SET :=
  satToClique.comp cliqueToIndepSet

end Hardness

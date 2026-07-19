import HardnessReductions.Graph.Clique.FromSat
import HardnessReductions.Graph.IndepSet.FromClique
import HardnessReductions.Sets.SetPacking.FromIndepSet

/-!
# Clique → Set Packing

By composition: complement the graph (`Graph/IndepSet/FromClique.lean`), then
pack the vertex stars (`FromIndepSet.lean`). Unfolded, the composite is Karp's
original SET PACKING reduction — the ground set is the set of *non*-edges of
the input graph, and the set of a vertex `v` collects the non-edges incident to
`v`, so that `k` mutually disjoint sets are `k` pairwise-adjacent vertices.
-/

namespace Hardness

/-- CLIQUE reduces to SET PACKING, through complementation. -/
noncomputable def cliqueToSetPacking : CLIQUE ⟶ᵣ SET_PACKING :=
  cliqueToIndepSet.comp indepSetToSetPacking

/-- SAT reduces to SET PACKING, through the occurrence graph. -/
noncomputable def satToSetPacking : SAT ⟶ᵣ SET_PACKING :=
  satToClique.comp cliqueToSetPacking

end Hardness

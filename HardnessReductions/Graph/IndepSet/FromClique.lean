import HardnessReductions.Graph.Clique
import HardnessReductions.Graph.IndepSet

/-!
# Clique → Independent Set

The textbook complement-graph reduction: the instance map sends `(G, k)` to
`(Gᶜ, k)`; correctness is immediate from mathlib's `isIndepSet_compl`. The
reverse direction is `Graph/Clique/FromIndepSet.lean`. Certified in
`Graph/Clique/FromIndepSet/Certified.lean` (one program serves both
directions).
-/

namespace Hardness

open SimpleGraph

/-- Complementation, unbundled: `G` has `k` pairwise-adjacent vertices iff
`Gᶜ` has `k` pairwise-nonadjacent ones. -/
theorem exists_clique_iff_exists_indepSet_compl {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (∃ s : Finset V, G.IsClique ↑s ∧ k ≤ s.card) ↔
      ∃ s : Finset V, Gᶜ.IsIndepSet ↑s ∧ k ≤ s.card :=
  exists_congr fun _ ↦ and_congr_left' (isIndepSet_compl G).symm

/-- CLIQUE reduces to INDEPENDENT SET by complementing the graph. -/
def cliqueToIndepSet : CLIQUE ⟶ᵣ INDEPENDENT_SET where
  map x := { V := x.V, G := x.Gᶜ, k := x.k }
  correct x := exists_clique_iff_exists_indepSet_compl x.G x.k

end Hardness

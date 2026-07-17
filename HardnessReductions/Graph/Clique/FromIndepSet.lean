import HardnessReductions.Graph.Clique
import HardnessReductions.Graph.IndepSet

/-!
# Independent Set → Clique

The textbook complement-graph reduction: the instance map sends `(G, k)` to
`(Gᶜ, k)`; correctness is immediate from mathlib's `isClique_compl`. The
reverse direction is `Graph/IndepSet/FromClique.lean`. Certified in
`FromIndepSet/Certified.lean` (one program serves both directions).
-/

namespace Hardness

open SimpleGraph

/-- Complementation, unbundled: `G` has `k` pairwise-nonadjacent vertices iff
`Gᶜ` has `k` pairwise-adjacent ones. -/
theorem exists_indepSet_iff_exists_clique_compl {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (∃ s : Finset V, G.IsIndepSet ↑s ∧ k ≤ s.card) ↔
      ∃ s : Finset V, Gᶜ.IsClique ↑s ∧ k ≤ s.card :=
  exists_congr fun _ ↦ and_congr_left' (isClique_compl G).symm

/-- INDEPENDENT SET reduces to CLIQUE by complementing the graph. -/
def indepSetToClique : INDEPENDENT_SET ⟶ᵣ CLIQUE where
  map x := { V := x.V, G := x.Gᶜ, k := x.k }
  correct x := exists_indepSet_iff_exists_clique_compl x.G x.k

end Hardness

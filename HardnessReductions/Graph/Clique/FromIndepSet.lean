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

/-- INDEPENDENT SET reduces to CLIQUE by complementing the graph. -/
def indepSetToClique : INDEPENDENT_SET ⟶ᵣ CLIQUE where
  map x := { V := x.V, G := x.Gᶜ, k := x.k }
  correct x := by
    constructor
    · rintro ⟨s, hs, hk⟩
      exact ⟨s, (isClique_compl x.G).mpr hs, hk⟩
    · rintro ⟨s, hs, hk⟩
      exact ⟨s, (isClique_compl x.G).mp hs, hk⟩

end Hardness

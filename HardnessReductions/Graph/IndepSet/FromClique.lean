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

/-- CLIQUE reduces to INDEPENDENT SET by complementing the graph. -/
def cliqueToIndepSet : CLIQUE ⟶ᵣ INDEPENDENT_SET where
  map x := { V := x.V, G := x.Gᶜ, k := x.k }
  correct x := by
    constructor
    · rintro ⟨s, hs, hk⟩
      exact ⟨s, (isIndepSet_compl x.G).mpr hs, hk⟩
    · rintro ⟨s, hs, hk⟩
      exact ⟨s, (isIndepSet_compl x.G).mp hs, hk⟩

end Hardness

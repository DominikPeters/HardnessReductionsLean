import HardnessReductions.Problems.Graph

/-!
# Clique ↔ Independent Set

The textbook complement-graph reductions, in both directions. The instance map
sends `(G, k)` to `(Gᶜ, k)`; correctness is immediate from mathlib's
`isClique_compl` / `isIndepSet_compl`.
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

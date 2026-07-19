import HardnessReductions.Graph.IndepSet
import HardnessReductions.Sets.SetPacking
import HardnessReductions.Sets.StarSystem

/-!
# Independent Set → Set Packing

The packing reading of the vertex-star system (`Sets/StarSystem.lean`): the
ground set is the edge set of `G`, the family has one star per vertex, and the
threshold is unchanged. Two distinct vertices are non-adjacent exactly when
their stars are disjoint (`disjoint_vertexStar_iff`), so an independent set of
size `k` is a packing of size `k` and conversely.

The one thing this reading needs that the covering reading
(`Sets/SetCover/FromVertexCover.lean`) does not is *injectivity* of the two
transfer maps: the threshold is a lower bound on cardinality here, so
`Finset.card_image_le` points the wrong way and the images must be shown to
lose nothing.
-/

namespace Hardness

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The mathematical content of the reduction**: `G` has `k` pairwise
non-adjacent vertices iff `k` of the vertex stars are pairwise disjoint. -/
theorem exists_indepSet_iff_exists_star_packing (k : ℕ) :
    (∃ s : Finset V, G.IsIndepSet ↑s ∧ k ≤ s.card) ↔
      ∃ t : Finset (Fin (vertexStarFamily G).length),
        (∀ i ∈ t, ∀ j ∈ t, i ≠ j →
            Disjoint ((vertexStarFamily G)[i.1]'i.isLt)
              ((vertexStarFamily G)[j.1]'j.isLt)) ∧ k ≤ t.card := by
  constructor
  · rintro ⟨s, hs, hcard⟩
    refine ⟨s.image (vertexIdx G), ?_, ?_⟩
    · intro i hi j hj hij
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have hab : a ≠ b := fun h ↦ hij (congrArg (vertexIdx G) h)
      rw [vertexStarFamily_getElem, vertexStarFamily_getElem, vertexAt_vertexIdx,
        vertexAt_vertexIdx, disjoint_vertexStar_iff G hab]
      exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
    · rwa [Finset.card_image_of_injective _ (vertexIdx_injective G)]
  · rintro ⟨t, ht, hcard⟩
    refine ⟨t.image (vertexAt G), ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hij : i ≠ j := fun h ↦ hab (congrArg (vertexAt G) h)
      have hd := ht i hi j hj hij
      rw [vertexStarFamily_getElem, vertexStarFamily_getElem,
        disjoint_vertexStar_iff G hab] at hd
      exact hd
    · rwa [Finset.card_image_of_injective _ (vertexAt_injective G)]

/-- INDEPENDENT SET reduces to SET PACKING: pack the vertex stars. -/
noncomputable def indepSetToSetPacking : INDEPENDENT_SET ⟶ᵣ SET_PACKING where
  map x := { U := ↥x.G.edgeSet, family := vertexStarFamily x.G, k := x.k }
  correct x := exists_indepSet_iff_exists_star_packing x.G x.k

end Hardness

import HardnessReductions.Graph.VertexCover
import HardnessReductions.Sets.SetCover
import HardnessReductions.Sets.StarSystem

/-!
# Vertex Cover → Set Cover

The textbook generalization: covering the edges of a graph by vertex stars.
The ground set is the edge set of `G`, the family is the star system
(`Sets/StarSystem.lean`), and the threshold is unchanged.

A set of at most `k` vertices covers every edge iff the corresponding at most
`k` stars cover the ground set. Vertex selections and index selections are
transferred via images under `vertexIdx` and `vertexAt`; both cardinality
bounds follow from `Finset.card_image_le`, so no injectivity argument is
needed here (the packing reading of the same construction,
`Sets/SetPacking/FromIndepSet.lean`, does need one).
-/

namespace Hardness

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The mathematical content: a set of at most `k` vertices covers every edge
iff at most `k` of the vertex stars cover the edge type. -/
theorem exists_vertexCover_iff_exists_star_cover (k : ℕ) :
    (∃ c : Finset V, G.IsVertexCover ↑c ∧ c.card ≤ k) ↔
      ∃ s : Finset (Fin (vertexStarFamily G).length),
        (∀ u : ↥G.edgeSet, ∃ i ∈ s, u ∈ (vertexStarFamily G)[i.1]'i.isLt) ∧
          s.card ≤ k := by
  constructor
  · rintro ⟨c, hc, hcard⟩
    refine ⟨c.image (vertexIdx G), fun u ↦ ?_, Finset.card_image_le.trans hcard⟩
    obtain ⟨v, hv, hve⟩ := isVertexCover_iff_forall_edge.mp hc u.val u.property
    refine ⟨vertexIdx G v, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hv), ?_⟩
    rw [vertexStarFamily_getElem, vertexAt_vertexIdx]
    exact (mem_vertexStar G).mpr hve
  · rintro ⟨s, hcov, hcard⟩
    refine ⟨s.image (vertexAt G), ?_, Finset.card_image_le.trans hcard⟩
    intro a b hadj
    obtain ⟨i, hi, hmem⟩ := hcov ⟨s(a, b), G.mem_edgeSet.mpr hadj⟩
    rw [vertexStarFamily_getElem] at hmem
    have hv : vertexAt G i ∈ s(a, b) := (mem_vertexStar G).mp hmem
    have hc : vertexAt G i ∈ ↑(s.image (vertexAt G)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)
    rcases Sym2.mem_iff.mp hv with h | h
    · exact Or.inl (h ▸ hc)
    · exact Or.inr (h ▸ hc)

/-- VERTEX COVER reduces to SET COVER: cover the edges by vertex stars. -/
noncomputable def vertexCoverToSetCover : VERTEX_COVER ⟶ᵣ SET_COVER where
  map x := { U := ↥x.G.edgeSet, family := vertexStarFamily x.G, k := x.k }
  correct x := exists_vertexCover_iff_exists_star_cover x.G x.k

end Hardness

import Mathlib.Data.Finset.Sym
import HardnessReductions.Problems.Graph
import HardnessReductions.Problems.SetCover

/-!
# Vertex Cover → Set Cover

The textbook generalization: covering the edges of a graph by vertex stars.
The ground set is the edge set of `G` (as a subtype, so it is a genuine
finite type), the family has one set per vertex — the *star* of `v`, i.e. the
edges incident to `v` — listed in the order of `Finset.univ.toList`, and the
threshold is unchanged.

A set of at most `k` vertices covers every edge iff the corresponding at most
`k` stars cover the ground set. Vertex selections and index selections are
transferred via images under `vertexIdx` (position in `Finset.univ.toList`)
and `vertexAt` (vertex at a position); both cardinality bounds follow from
`Finset.card_image_le`, so no injectivity argument is needed.
-/

namespace Hardness

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The star of a vertex `v`: the edges of `G` incident to `v`, as a finite
set of elements of the edge type `↥G.edgeSet`. -/
def vertexStar (v : V) : Finset ↥G.edgeSet :=
  Finset.univ.filter fun e ↦ v ∈ (e : Sym2 V)

@[simp]
theorem mem_vertexStar {v : V} {e : ↥G.edgeSet} :
    e ∈ vertexStar G v ↔ v ∈ (e : Sym2 V) := by
  simp [vertexStar]

/-- The family of the produced SET COVER instance: the stars of the vertices,
listed in the order of `Finset.univ.toList` (so every vertex contributes an
item, including isolated ones). Noncomputable because listing an abstract
`Fintype` in some order requires choice; the eventual `Code` certificate will
operate on concretely encoded instances instead. -/
noncomputable def vertexStarFamily : List (Finset ↥G.edgeSet) :=
  Finset.univ.toList.map (vertexStar G)

/-- The position of a vertex in the star family. -/
noncomputable def vertexIdx (v : V) : Fin (vertexStarFamily G).length :=
  ⟨Finset.univ.toList.idxOf v, by
    simpa [vertexStarFamily] using
      List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v))⟩

/-- The vertex whose star sits at a given position of the star family. -/
noncomputable def vertexAt (i : Fin (vertexStarFamily G).length) : V :=
  Finset.univ.toList[i.1]'(by simpa [vertexStarFamily] using i.isLt)

@[simp]
theorem vertexStarFamily_getElem (i : Fin (vertexStarFamily G).length) :
    (vertexStarFamily G)[i.1]'i.isLt = vertexStar G (vertexAt G i) := by
  simp [vertexStarFamily, vertexAt]

@[simp]
theorem vertexAt_vertexIdx (v : V) : vertexAt G (vertexIdx G v) = v := by
  simp [vertexAt, vertexIdx]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A vertex cover contains, for every edge, a vertex incident to it. -/
theorem exists_mem_of_isVertexCover {c : Set V} (hc : G.IsVertexCover c)
    (e : Sym2 V) : e ∈ G.edgeSet → ∃ v ∈ c, v ∈ e := by
  induction e with
  | _ a b =>
    intro he
    rcases hc (G.mem_edgeSet.mp he) with h | h
    · exact ⟨a, h, Sym2.mem_mk_left a b⟩
    · exact ⟨b, h, Sym2.mem_mk_right a b⟩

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
    obtain ⟨v, hv, hve⟩ := exists_mem_of_isVertexCover G hc u.val u.property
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

import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.VertexCover.FromIndepSet

/-!
# Independent Set → Vertex Cover, certified

The instance map of `indepSetToVertexCover` as a program of the builder
language, and the bridged reduction on concrete instances. The polynomial
cost and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness reuses the abstract lemma
`exists_indepSet_iff_exists_vertexCover` unchanged.
-/

namespace Hardness
namespace Cert

/-- The Independent Set → Vertex Cover instance map, as a certified program:
if `k ≤ n` replace the threshold by `n - k`, else emit a fixed no-instance. -/
def isToVcCode : Code GraphTy GraphTy :=
  .branch (.comp (.pair gThreshold gNumVertices) .natLe)
    (.pair gVertices (.pair gEdges (.comp (.pair gNumVertices gThreshold) .natSub)))
    (.const GraphTy ([0, 1], ([(0, 1)], 0)))

/-- Three vertices (the entries `5, 7, 9` are ignored labels — vertices are
the *positions* of the list), one edge between positions `0` and `1`;
threshold `2` becomes `3 - 2 = 1`. -/
example :
    Code.eval isToVcCode ([5, 7, 9], ([(0, 1)], 2)) = ([5, 7, 9], ([(0, 1)], 1)) := by
  rfl

/-- A threshold exceeding the vertex count takes the out-of-range branch to
the fixed no-instance. -/
example :
    Code.eval isToVcCode ([5, 7, 9], ([(0, 1)], 4)) = ([0, 1], ([(0, 1)], 0)) := by
  rfl

/-- The decoded fixed no-instance really is a no-instance: the graph
`([0,1], ([(0,1)], 0))` has an edge but threshold `0`. -/
theorem not_concrete_vertexCover_noInstance :
    ¬ Concrete.VERTEX_COVER ([0, 1], ([(0, 1)], 0)) := by
  rintro ⟨s, hs, hcard⟩
  have hs' : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  subst hs'
  rw [Finset.coe_empty, SimpleGraph.isVertexCover_empty] at hs
  have hadj : (decodeGraph ([0, 1], ([(0, 1)], 0))).G.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    simp [decodeGraph, SimpleGraph.fromRel_adj]
  rw [hs] at hadj
  simp at hadj

/-- **The bridged reduction**: the program `isToVcCode` is a correct
INDEPENDENT SET → VERTEX COVER reduction on concrete instances. Its polynomial
cost and size bounds come from the generic theorem; its correctness reuses the
abstract lemma `exists_indepSet_iff_exists_vertexCover` unchanged. -/
def isToVcCertified :
    CertifiedReduction Concrete.INDEPENDENT_SET Concrete.VERTEX_COVER where
  code := isToVcCode
  correct := by
    rintro ⟨vs, es, k⟩
    by_cases h : k ≤ vs.length
    · -- main branch: the program outputs `(vs, (es, vs.length - k))`
      have heval : isToVcCode.eval (vs, es, k) = (vs, (es, vs.length - k)) := by
        simp [isToVcCode, Code.eval, gVertices, gEdges, gThreshold, gNumVertices, h]
      rw [heval]
      have habs := exists_indepSet_iff_exists_vertexCover
        (SimpleGraph.fromRel fun i j : Fin vs.length ↦ (i.val, j.val) ∈ es) k
        (by simpa using h)
      rw [Fintype.card_fin] at habs
      exact habs
    · -- out-of-range branch: the program outputs the fixed no-instance
      have heval : isToVcCode.eval (vs, es, k) = ([0, 1], ([(0, 1)], 0)) := by
        simp [isToVcCode, Code.eval, gVertices, gEdges, gThreshold, gNumVertices, h]
      rw [heval]
      constructor
      · rintro ⟨s, -, hk⟩
        have hk' : k ≤ s.card := hk
        have hle := Finset.card_le_univ s
        have hcard : Fintype.card (decodeGraph (vs, es, k)).V = vs.length :=
          Fintype.card_fin _
        have hle' : s.card ≤ vs.length := hcard ▸ hle
        exact absurd (hk'.trans hle') h
      · intro hvc
        exact absurd hvc not_concrete_vertexCover_noInstance

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.INDEPENDENT_SET ⟶ᵣ Concrete.VERTEX_COVER :=
  isToVcCertified.toReduction

end Cert
end Hardness

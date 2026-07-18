import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.IndepSet.FromVertexCover

/-!
# Vertex Cover → Independent Set, certified

The instance map of `vertexCoverToIndepSet` as a program of the builder
language, and the bridged reduction on concrete instances. The polynomial
cost and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness reuses the abstract lemma
`exists_vertexCover_iff_exists_indepSet` unchanged.

With this edge in place the certified reduction graph closes up the same way
the abstract one does; the derived certified compositions are one-liners, filed
under their own targets (`IndepSet/FromSat/`, `VertexCover/FromSat/`,
`Clique/FromVertexCover/`).
-/

namespace Hardness
namespace Cert

/-- The Vertex Cover → Independent Set instance map, as a certified program:
keep the vertex and edge lists, replace the threshold `k` by `n - k`. In
pleasant contrast to `isToVcCode`, this program is *branchless* — no case
split on `k ≤ n` and no fixed no-instance — because `ℕ` truncated subtraction
happens to be correct for out-of-range thresholds as well (see
`Graph/IndepSet/FromVertexCover.lean` for why). -/
def vcToIsCode : Code GraphTy GraphTy :=
  .pair gVertices (.pair gEdges (.comp (.pair gNumVertices gThreshold) .natSub))

/-- Three vertices (the entries `5, 7, 9` are ignored labels — vertices are
the *positions* of the list), one edge between positions `0` and `1`;
threshold `2` becomes `3 - 2 = 1`. -/
example :
    Code.eval vcToIsCode ([5, 7, 9], ([(0, 1)], 2)) = ([5, 7, 9], ([(0, 1)], 1)) := by
  rfl

/-- A threshold exceeding the vertex count needs no special branch: truncated
subtraction gives `3 - 4 = 0`. -/
example :
    Code.eval vcToIsCode ([5, 7, 9], ([(0, 1)], 4)) = ([5, 7, 9], ([(0, 1)], 0)) := by
  rfl

/-- **The bridged reduction**: the program `vcToIsCode` is a correct
VERTEX COVER → INDEPENDENT SET reduction on concrete instances. Its polynomial
cost and size bounds come from the generic theorem; its correctness reuses the
abstract lemma `exists_vertexCover_iff_exists_indepSet` unchanged — no case
split, matching the branchless program. -/
def vcToIsCertified :
    CertifiedReduction Concrete.VERTEX_COVER Concrete.INDEPENDENT_SET where
  code := vcToIsCode
  correct := by
    rintro ⟨vs, es, k⟩
    have heval : vcToIsCode.eval (vs, es, k) = (vs, (es, vs.length - k)) := rfl
    rw [heval]
    have habs := exists_vertexCover_iff_exists_indepSet
      (SimpleGraph.fromRel fun i j : Fin vs.length ↦ (i.val, j.val) ∈ es) k
    rw [Fintype.card_fin] at habs
    exact habs

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.VERTEX_COVER ⟶ᵣ Concrete.INDEPENDENT_SET :=
  vcToIsCertified.toReduction

end Cert
end Hardness

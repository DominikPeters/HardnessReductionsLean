import HardnessReductions.Digraph.Encoding
import HardnessReductions.Graph.Encoding

/-!
# Bidirection of encoded undirected graphs

A graph edge becomes two ordered arcs. The graph decoder ignores diagonals,
while the digraph decoder interprets them as self-loops. The shared sanitizer
removes diagonal and out-of-range pairs before emitting both orientations.
Vertex positions and the threshold pass through unchanged.
-/

namespace Hardness
namespace Cert

/-- The instance map as a program: vertex list and threshold pass through, the
sanitized edge list is emitted in both orientations. -/
def bidirectGraphCode : Code GraphTy DigraphTy :=
  .pair gVertices (.pair (Code.append goodEdges (.comp goodEdges (.listMap Code.swap))) gThreshold)

/-- A single edge becomes a two-cycle. -/
example : bidirectGraphCode.eval ([5, 7], ([(0, 1)], 1)) = ([5, 7], ([(0, 1), (1, 0)], 1)) := by rfl

/-- Junk is dropped before bidirection: an out-of-range pair and a diagonal
pair emit nothing — the latter is what stops a self-loop being invented. -/
example : bidirectGraphCode.eval ([5, 7], ([(0, 0), (0, 5)], 1)) = ([5, 7], ([], 1)) := by rfl

/-- Membership in the emitted arc list: a sanitized edge in either
orientation. -/
theorem mem_bidirectGraphCode_arcs (x : GraphTy.denote) (i j : ℕ) :
    (i, j) ∈ (bidirectGraphCode.eval x).2.1 ↔
      (i, j) ∈ goodEdges.eval x ∨ (j, i) ∈ goodEdges.eval x := by
  have h : (bidirectGraphCode.eval x).2.1 =
      goodEdges.eval x ++ (goodEdges.eval x).map (fun p ↦ (p.2, p.1)) := rfl
  rw [h, List.mem_append, List.mem_map]
  refine or_congr Iff.rfl ⟨?_, fun h ↦ ⟨(j, i), h, rfl⟩⟩
  rintro ⟨⟨a, b⟩, hmem, hb⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hb
  exact hmem

/-- **Adequacy**: the decoded output digraph is the bidirection of the decoded
input graph. Both live on `Fin x.1.length`, since the vertex list passes
through untouched. -/
theorem decodeDigraph_bidirectGraphCode_D (x : GraphTy.denote) :
    (decodeDigraph (bidirectGraphCode.eval x)).D = Digraph.ofSimpleGraph (decodeGraph x).G :=
  Digraph.ext (funext fun i ↦ funext fun j ↦ propext
    ((mem_bidirectGraphCode_arcs x i.val j.val).trans (mem_goodEdges_or_iff x i j)))

end Cert
end Hardness

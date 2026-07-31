import HardnessReductions.Digraph.Encoding
import HardnessReductions.Digraph.FeedbackVertexSet.FromVertexCover
import HardnessReductions.Graph.Encoding

/-!
# Certificate: Vertex Cover → Feedback Vertex Set

The program is the bidirection of the edge list: keep the vertex list and the
threshold, and emit each sanitized edge in both orientations.

Sanitizing is **forced** here, not hygiene. The two decoders disagree about
junk in exactly one place: `decodeGraph` ignores a diagonal index pair, while
`decodeDigraph` reads one as a self-loop. Copying the raw edge list would
therefore turn an input whose decoded graph has no loop into a digraph that
has one, and a loop is a cycle — the reduction would be wrong on junk inputs,
not merely untidy. `goodEdges` drops exactly the pairs the graph decoder
ignores, which is exactly what makes the two readings agree.

Duplicates in the emitted list are harmless: decoding asks only for
membership.
-/

namespace Hardness
namespace Cert

/-- The instance map as a program: vertex list and threshold pass through, the
sanitized edge list is emitted in both orientations. -/
def vcToFvsCode : Code GraphTy DigraphTy :=
  .pair gVertices (.pair (Code.append goodEdges (.comp goodEdges (.listMap Code.swap))) gThreshold)

/-- A single edge becomes a two-cycle. -/
example : vcToFvsCode.eval ([5, 7], ([(0, 1)], 1)) = ([5, 7], ([(0, 1), (1, 0)], 1)) := by rfl

/-- Junk is dropped before bidirection: an out-of-range pair and a diagonal
pair emit nothing — the latter is what stops a self-loop being invented. -/
example : vcToFvsCode.eval ([5, 7], ([(0, 0), (0, 5)], 1)) = ([5, 7], ([], 1)) := by rfl

/-- Membership in the emitted arc list: a sanitized edge in either
orientation. -/
theorem mem_vcToFvsCode_arcs (x : GraphTy.denote) (i j : ℕ) :
    (i, j) ∈ (vcToFvsCode.eval x).2.1 ↔
      (i, j) ∈ goodEdges.eval x ∨ (j, i) ∈ goodEdges.eval x := by
  have h : (vcToFvsCode.eval x).2.1 =
      goodEdges.eval x ++ (goodEdges.eval x).map (fun p ↦ (p.2, p.1)) := rfl
  rw [h, List.mem_append, List.mem_map]
  refine or_congr Iff.rfl ⟨?_, fun h ↦ ⟨(j, i), h, rfl⟩⟩
  rintro ⟨⟨a, b⟩, hmem, hb⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hb
  exact hmem

/-- **Adequacy**: the decoded output digraph is the bidirection of the decoded
input graph. Both live on `Fin x.1.length`, since the vertex list passes
through untouched. -/
theorem decodeDigraph_vcToFvsCode_D (x : GraphTy.denote) :
    (decodeDigraph (vcToFvsCode.eval x)).D = Digraph.ofSimpleGraph (decodeGraph x).G :=
  Digraph.ext (funext fun i ↦ funext fun j ↦ propext
    ((mem_vcToFvsCode_arcs x i.val j.val).trans (mem_goodEdges_or_iff x i j)))

/-- The program is a correct reduction: after rewriting the decoded digraph as
the bidirection, this is the mathematical content of the reduction, with no
concrete-layer residue. -/
theorem vcToFvsCode_correct (x : GraphTy.denote) :
    Concrete.VERTEX_COVER x ↔ Concrete.FEEDBACK_VERTEX_SET (vcToFvsCode.eval x) := by
  have key := exists_vertexCover_iff_exists_feedbackVertexSet (decodeGraph x).G x.2.2
  rw [← decodeDigraph_vcToFvsCode_D] at key
  exact key

/-- VERTEX COVER → FEEDBACK VERTEX SET, certified. -/
def vcToFvsCertified : CertifiedReduction Concrete.VERTEX_COVER Concrete.FEEDBACK_VERTEX_SET :=
  ⟨vcToFvsCode, vcToFvsCode_correct⟩

end Cert
end Hardness

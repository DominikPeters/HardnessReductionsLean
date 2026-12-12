import HardnessReductions.Digraph.Bidirection
import HardnessReductions.Digraph.FeedbackVertexSet.FromVertexCover

/-!
# Certificate: Vertex Cover → Feedback Vertex Set

The program is the shared bidirection of the sanitized edge list. A
surviving undirected edge would give a directed two-cycle, which is what
forces a feedback vertex set to meet every original edge.
-/

namespace Hardness
namespace Cert

/-- The instance map for VERTEX COVER to FEEDBACK VERTEX SET is bidirection. -/
def vcToFvsCode : Code GraphTy DigraphTy := bidirectGraphCode

/-- Membership in the bidirected list used by the feedback reduction. -/
theorem mem_vcToFvsCode_arcs (x : GraphTy.denote) (i j : ℕ) :
    (i, j) ∈ (vcToFvsCode.eval x).2.1 ↔
      (i, j) ∈ goodEdges.eval x ∨ (j, i) ∈ goodEdges.eval x :=
  mem_bidirectGraphCode_arcs x i j

/-- The feedback reduction decodes to the bidirected input. -/
theorem decodeDigraph_vcToFvsCode_D (x : GraphTy.denote) :
    (decodeDigraph (vcToFvsCode.eval x)).D = Digraph.ofSimpleGraph (decodeGraph x).G :=
  decodeDigraph_bidirectGraphCode_D x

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

import HardnessReductions.Cert.Numbering
import HardnessReductions.Digraph.FeedbackArcSet.FromVertexCover
import HardnessReductions.Digraph.FeedbackArcSet.FromVertexCover.Code

/-!
# Adequacy: the program computes Karp's vertex splitting

The gadget of `FromVertexCover.lean` lives on the tagged pairs
`(v, b) : V × Bool`; the program of `Code.lean` emits numbers. The bridge is
the block numbering `Numbering.fin n |>.prod Numbering.bool`, under which a
tag `(i, b)` is the position `2i + b` — the interleaved layout the doubled
vertex list realizes.

With the numbering in hand the adequacy statement is the usual one: the
decoded output digraph is the gadget, transported along the numbering's
bijection onto positions. The proof is four cases on the two tag bits, and in
each the arithmetic is settled by parity — an internal arc runs from an even
position to the next odd one and an edge arc the other way round, so the two
families cannot be confused, and no list order is load-bearing.

Correctness is then the mathematical lemma composed with the entry's renaming
invariance, with no concrete-layer residue.
-/

namespace Hardness
namespace Cert

/-- The numbering of the gadget's nodes: vertex position as the high digit,
in/out tag as the low one, so `(i, b) ↦ 2i + b`. -/
def splitNumbering (x : GraphTy.denote) : Numbering ((decodeGraph x).V × Bool) :=
  (Numbering.fin x.1.length).prod Numbering.bool

/-- The numbering has as many positions as the output instance has vertices. -/
theorem splitNumbering_size (x : GraphTy.denote) :
    (splitNumbering x).size = (vcToFasCode.eval x).1.length := by
  rw [length_vcToFasCode_verts]
  rfl

/-- The gadget's nodes, as positions of the output instance. The codomain is
spelled `Fin …` rather than `(decodeDigraph …).V`, which is the same type: the
`Fin.val` coercion is found by the elaborator only through the former, and
every use of the numbering is a statement about positions. -/
noncomputable def splitEquiv (x : GraphTy.denote) :
    ((decodeGraph x).V × Bool) ≃ Fin (vcToFasCode.eval x).1.length :=
  (splitNumbering x).equivFin.trans (finCongr (splitNumbering_size x))

@[simp]
theorem splitEquiv_val (x : GraphTy.denote) (p : (decodeGraph x).V × Bool) :
    ((splitEquiv x p : Fin (vcToFasCode.eval x).1.length) : ℕ)
      = p.1.val * 2 + p.2.toNat := rfl

/-- **Adequacy**: the decoded output digraph is the vertex-splitting gadget of
the decoded input graph, along the numbering. -/
theorem splitEquiv_adj (x : GraphTy.denote) (p q : (decodeGraph x).V × Bool) :
    (splitDigraph (decodeGraph x).G).Adj p q ↔
      (decodeDigraph (vcToFasCode.eval x)).D.Adj (splitEquiv x p) (splitEquiv x q) := by
  obtain ⟨i, bp⟩ := p
  obtain ⟨j, bq⟩ := q
  rw [decodeDigraph_adj, splitEquiv_val, splitEquiv_val, mem_vcToFasCode_arcs]
  -- the tag bits have to be reduced *after* the case split, or the parity
  -- arithmetic below sees `Bool.toNat b` as an opaque atom
  cases bp <;> cases bq <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  · -- in-node to in-node: no arc, and no emitted pair has both ends even
    refine iff_of_false (splitDigraph_not_adj_in_in _ _ _) ?_
    rintro (⟨i', -, h1, h2⟩ | ⟨c, d, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) <;> omega
  · -- the internal arc of a vertex
    rw [splitDigraph_adj_in_out]
    constructor
    · rintro rfl
      exact Or.inl ⟨i.val, i.isLt, rfl, rfl⟩
    · rintro (⟨i', -, h1, h2⟩ | ⟨c, d, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · exact Fin.val_injective (by omega)
      · omega
      · omega
  · -- an edge arc, in one of its two orientations
    rw [splitDigraph_adj_out_in, ← mem_goodEdges_or_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr ⟨i.val, j.val, h, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨j.val, i.val, h, Or.inr ⟨rfl, rfl⟩⟩
    · rintro (⟨i', -, h1, h2⟩ | ⟨c, d, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · omega
      · refine Or.inl ?_
        obtain rfl : c = i.val := by omega
        obtain rfl : d = j.val := by omega
        exact hq
      · refine Or.inr ?_
        obtain rfl : d = i.val := by omega
        obtain rfl : c = j.val := by omega
        exact hq
  · -- out-node to out-node: no arc, and no emitted pair has both ends odd
    refine iff_of_false (splitDigraph_not_adj_out_out _ _ _) ?_
    rintro (⟨i', -, h1, h2⟩ | ⟨c, d, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) <;> omega

/-- The program is a correct reduction. -/
theorem vcToFasCode_correct (x : GraphTy.denote) :
    Concrete.VERTEX_COVER x ↔ Concrete.FEEDBACK_ARC_SET (vcToFasCode.eval x) :=
  (exists_vertexCover_iff_exists_feedbackArcSet (decodeGraph x).G x.2.2).trans
    (exists_feedbackArcSet_iff_of_equiv (splitEquiv x) (splitEquiv_adj x) x.2.2)

/-- VERTEX COVER → FEEDBACK ARC SET, certified. -/
def vcToFasCertified : CertifiedReduction Concrete.VERTEX_COVER Concrete.FEEDBACK_ARC_SET :=
  ⟨vcToFasCode, vcToFasCode_correct⟩

end Cert
end Hardness

import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.CliqueCover.FromColorability
import HardnessReductions.Graph.Colorability3.FromSat.Adequacy

/-!
# K-Colorability → Clique cover, certified

The cheapest certificate in the catalog: the instance map is complementation,
and `complementCode` is already in the shared graph toolkit with its decoding
lemma proved (`decodeGraph_complementCode_G`, first written for
INDEPENDENT SET ↔ CLIQUE). Nothing about the numbering, the vertex list or the
threshold has to be re-established — the vertex list passes through untouched,
so both decoded graphs live on the same `Fin`, and the threshold passes through
too. What is left is the abstract lemma, applied.
-/

namespace Hardness
namespace Cert

open SimpleGraph

/-- **K-COLORABILITY reduces to CLIQUE COVER, certifiedly.** -/
def colorabilityToCliqueCoverCertified :
    CertifiedReduction Concrete.GRAPH_COLORABILITY Concrete.GRAPH_CLIQUE_COVER where
  code := complementCode
  correct x := by
    change (decodeGraph x).G.Colorable (decodeGraph x).k ↔
      CliqueCoverable (decodeGraph (complementCode.eval x)).G
        (decodeGraph (complementCode.eval x)).k
    rw [decodeGraph_complementCode_G]
    exact colorable_iff_cliqueCoverable_compl _ _

/-- `K₃` asking for three colours: complementing leaves three isolated
vertices, which three singleton cliques cover — and `K₃` does need all three
colours. -/
example : colorabilityToCliqueCoverCertified.code.eval
    ([0, 0, 0], ([(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)], 3)) =
    ([0, 0, 0], ([], 3)) := by
  rfl

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.GRAPH_COLORABILITY ⟶ᵣ Concrete.GRAPH_CLIQUE_COVER :=
  colorabilityToCliqueCoverCertified.toReduction

/-- 3-COLORABILITY reduces to CLIQUE COVER, certifiedly, through the palette
weakening. -/
def threeColorToCliqueCoverCertified :
    CertifiedReduction Concrete.GRAPH_3_COLORABILITY Concrete.GRAPH_CLIQUE_COVER :=
  threeColorToColorabilityCertified.comp colorabilityToCliqueCoverCertified

/-- SAT reduces to CLIQUE COVER, certifiedly. -/
def satToCliqueCoverCertified :
    CertifiedReduction Concrete.SAT Concrete.GRAPH_CLIQUE_COVER :=
  satToColorabilityCertified.comp colorabilityToCliqueCoverCertified

example : Concrete.SAT ⟶ᵣ Concrete.GRAPH_CLIQUE_COVER :=
  satToCliqueCoverCertified.toReduction

end Cert
end Hardness

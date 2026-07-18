import HardnessReductions.Graph.IndepSet.FromVertexCover.Certified
import HardnessReductions.Graph.Clique.FromIndepSet.Certified

/-!
# Vertex Cover → Clique, certified

The certified counterpart of `vertexCoverToClique`: the certified threshold
complementation VERTEX COVER → INDEPENDENT SET followed by the certified graph
complementation INDEPENDENT SET → CLIQUE.
-/

namespace Hardness
namespace Cert

/-- VERTEX COVER reduces to CLIQUE on concrete instances, certified (via
INDEPENDENT SET) — the certified counterpart of `vertexCoverToClique`. -/
def vcToCliqueCertified : CertifiedReduction Concrete.VERTEX_COVER Concrete.CLIQUE :=
  vcToIsCertified.comp isToCliqueCertified

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.VERTEX_COVER ⟶ᵣ Concrete.CLIQUE :=
  vcToCliqueCertified.toReduction

end Cert
end Hardness

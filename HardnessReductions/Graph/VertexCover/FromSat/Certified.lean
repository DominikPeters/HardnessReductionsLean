import HardnessReductions.Graph.IndepSet.FromSat.Certified
import HardnessReductions.Graph.VertexCover.FromIndepSet.Certified

/-!
# SAT → Vertex Cover, certified

The certified counterpart of `satToVertexCover`: SAT → CLIQUE → INDEPENDENT
SET → VERTEX COVER, all three edges certified, composed into a single program.
-/

namespace Hardness
namespace Cert

/-- SAT reduces to VERTEX COVER on concrete instances, certified (via CLIQUE
and INDEPENDENT SET) — the certified counterpart of `satToVertexCover`. -/
def satToVcCertified : CertifiedReduction Concrete.SAT Concrete.VERTEX_COVER :=
  satToIsCertified.comp isToVcCertified

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.SAT ⟶ᵣ Concrete.VERTEX_COVER :=
  satToVcCertified.toReduction

end Cert
end Hardness

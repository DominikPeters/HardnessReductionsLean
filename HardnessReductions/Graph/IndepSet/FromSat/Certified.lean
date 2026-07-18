import HardnessReductions.Graph.Clique.FromSat.Adequacy
import HardnessReductions.Graph.Clique.FromIndepSet.Certified

/-!
# SAT → Independent Set, certified

The certified counterpart of `satToIndepSet`: composing the certified
SAT → CLIQUE reduction with the certified complementation CLIQUE →
INDEPENDENT SET. Certified reductions compose, and the certificate of the
composite is the composite program, so this is a one-liner carrying polynomial
cost and size bounds with it.
-/

namespace Hardness
namespace Cert

/-- SAT reduces to INDEPENDENT SET on concrete instances, certified (via
CLIQUE) — the certified counterpart of `satToIndepSet`. -/
def satToIsCertified : CertifiedReduction Concrete.SAT Concrete.INDEPENDENT_SET :=
  satToCliqueCertified.comp cliqueToIsCertified

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.SAT ⟶ᵣ Concrete.INDEPENDENT_SET :=
  satToIsCertified.toReduction

end Cert
end Hardness

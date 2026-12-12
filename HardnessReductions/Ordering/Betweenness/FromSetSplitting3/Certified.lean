import HardnessReductions.Logic.Nae3Sat.FromSetSplitting3.Certified
import HardnessReductions.Ordering.Betweenness.FromNae3Sat.Adequacy
import HardnessReductions.Ordering.Betweenness.FromSetSplitting3

/-!
# SET SPLITTING on 3-sets → BETWEENNESS, certified

Compose the positive-clause reader with the certified NAE3SAT gadget.
The bounds on the composite come from `Code.cost_size_le_polyBound`.
-/

namespace Hardness
namespace Cert

/-- The certified reduction via NAE3SAT. -/
def setSplitting3ToBetweennessCertified :
    CertifiedReduction Concrete.SET_SPLITTING3 Concrete.BETWEENNESS :=
  setSplitting3ToNae3SatCertified.comp nae3SatToBetweennessCertified

example : Concrete.SET_SPLITTING3 ⟶ᵣ Concrete.BETWEENNESS :=
  setSplitting3ToBetweennessCertified.toReduction

end Cert
end Hardness

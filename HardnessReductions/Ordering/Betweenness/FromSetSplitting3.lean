import HardnessReductions.Logic.Nae3Sat.FromSetSplitting3
import HardnessReductions.Ordering.Betweenness.FromNae3Sat

/-!
# SET SPLITTING on 3-sets → BETWEENNESS

Read each set as an all-positive clause and apply Opatrný's gadget.
A set of cardinality other than three gives a clause of that width, hence
a degenerate triple rather than a truncation to three elements.
-/

namespace Hardness

/-- BETWEENNESS from SET SPLITTING on 3-sets, through positive NAE clauses. -/
noncomputable def setSplitting3ToBetweenness : SET_SPLITTING3 ⟶ᵣ BETWEENNESS :=
  setSplitting3ToNae3Sat.comp nae3SatToBetweenness

end Hardness

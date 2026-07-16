import HardnessReductions.Problems.Sat

/-!
# 3-SAT

The bounded-width variant of CNF satisfiability: every clause may contain at
most three literals.
-/

namespace Hardness

/-- 3SAT, in the "promise-free" formulation: an instance is a yes-instance iff
every clause of the formula has at most three literals *and* the formula is
satisfiable. The width condition is conjoined into the predicate rather than
imposed on the instance type, so `SAT3` is a problem over arbitrary
`SatInstance`s (an instance with a wide clause is simply a no-instance). -/
def SAT3 : Problem SatInstance := fun x ↦ (∀ c ∈ x.φ, c.length ≤ 3) ∧ x.φ.Satisfiable

end Hardness

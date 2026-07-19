import HardnessReductions.Cert.Bridge
import HardnessReductions.Numbers.Encoding
import HardnessReductions.Numbers.Knapsack.FromSubsetSum

/-!
# Subset Sum → Knapsack, certified

The instance map of `subsetSumToKnapsack` as a program of the builder
language, and the bridged reduction on concrete instances. The polynomial cost
and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness reuses the abstract lemma
`exists_subsetSum_iff_exists_knapsack` unchanged.

This is the cheapest certificate in the library, and it is worth saying why:
the program has no branch, because the reduction has no ill-formed case to
guard against. Both encodings are junk-free (`Numbers/Encoding.lean`), so
*every* concrete input is a meaningful instance, and the map is a single
duplication of each number into a `(size, value)` pair. Compare
`Partition/FromSubsetSum/Certified.lean`, whose branch exists solely to catch
targets exceeding the total.
-/

namespace Hardness
namespace Cert

/-! ## The program -/

/-- The Subset Sum → Knapsack instance map as a program: duplicate every
number into a `(size, value)` pair, and take the target for both the capacity
and the goal. -/
def ssToKnapsackCode : Code SubsetSumTy KnapsackTy :=
  .pair (.pair (.comp ssNums (.listMap (.pair .id .id))) ssTarget) ssTarget

/-- Each number becomes an item of that size and that value; the target
becomes both thresholds. -/
example : ssToKnapsackCode.eval ([2, 3, 4], 5) = (([(2, 2), (3, 3), (4, 4)], 5), 5) := by
  rfl

/-- Nothing is guarded against: the empty list, and a target no selection can
reach, are transformed just the same (and stay no-instances). -/
example : ssToKnapsackCode.eval ([], 7) = (([], 7), 7) := by rfl

/-- Correctness of `ssToKnapsackCode` on concrete instances, stated over
unbundled data (the decoded fields are defeq to the pair components). -/
theorem ssToKnapsackCode_correct (nums : List ℕ) (t : ℕ) :
    Concrete.SUBSET_SUM (nums, t) ↔
      Concrete.KNAPSACK (ssToKnapsackCode.eval (nums, t)) :=
  exists_subsetSum_iff_exists_knapsack nums t

/-- **The bridged reduction**: the program `ssToKnapsackCode` is a correct
SUBSET SUM → KNAPSACK reduction on concrete instances. -/
def ssToKnapsackCertified :
    CertifiedReduction Concrete.SUBSET_SUM Concrete.KNAPSACK where
  code := ssToKnapsackCode
  correct x := ssToKnapsackCode_correct x.1 x.2

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.SUBSET_SUM ⟶ᵣ Concrete.KNAPSACK :=
  ssToKnapsackCertified.toReduction

end Cert
end Hardness

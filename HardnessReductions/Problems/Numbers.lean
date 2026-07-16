import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import HardnessReductions.Core

/-!
# Numerical decision problems

SUBSET SUM and PARTITION. Instances carry an explicit list of numbers, in
keeping with the size-model discipline (every item is represented, and
duplicates are distinct items). Selections are therefore formulated as finsets
of *indices* into the list, never as sublists or subsets of values.
-/

namespace Hardness

/-- An instance of SUBSET SUM: a list of natural numbers together with a
target value. Duplicate entries of `nums` are distinct items. -/
structure SubsetSumInstance : Type where
  /-- The available numbers. -/
  nums : List ℕ
  /-- The target value. -/
  target : ℕ

/-- SUBSET SUM: is there a set of indices whose entries sum to the target? -/
def SUBSET_SUM : Problem SubsetSumInstance :=
  fun x ↦ ∃ s : Finset (Fin x.nums.length), ∑ i ∈ s, x.nums[i.1] = x.target

/-- An instance of PARTITION: a list of natural numbers to be split into two
halves of equal sum. Duplicate entries of `nums` are distinct items. -/
structure PartitionInstance : Type where
  /-- The numbers to be split. -/
  nums : List ℕ

/-- PARTITION: can the indices be split into two parts of equal sum?
Formulated as: is there a set of indices whose entries sum to half the
total (the complementary set then sums to the other half)? -/
def PARTITION : Problem PartitionInstance :=
  fun x ↦ ∃ s : Finset (Fin x.nums.length), 2 * ∑ i ∈ s, x.nums[i.1] = x.nums.sum

/-- An index-selected sum is at most the sum of the whole list. -/
theorem sum_getElem_le_sum (l : List ℕ) (s : Finset (Fin l.length)) :
    ∑ i ∈ s, l[i.1] ≤ l.sum :=
  le_of_le_of_eq (Finset.sum_le_sum_of_subset (Finset.subset_univ s))
    (Fin.sum_univ_getElem l)

end Hardness

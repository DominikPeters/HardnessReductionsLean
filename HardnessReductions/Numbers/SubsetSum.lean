import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import HardnessReductions.Core

/-!
# SUBSET SUM

Is there a subset of the given numbers summing to the target? The instance
carries an explicit list of numbers, in keeping with the size-model
discipline (every item is represented, and duplicates are distinct items).
Selections are therefore formulated as finsets of *indices* into the list,
never as sublists or subsets of values.

Hardness proof (in `SubsetSum/`): from VERTEX COVER (`FromVertexCover.lean`,
the base-4 digit construction).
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

/-- An index-selected sum is at most the sum of the whole list. -/
theorem sum_getElem_le_sum (l : List ℕ) (s : Finset (Fin l.length)) :
    ∑ i ∈ s, l[i.1] ≤ l.sum :=
  le_of_le_of_eq (Finset.sum_le_sum_of_subset (Finset.subset_univ s))
    (Fin.sum_univ_getElem l)

end Hardness

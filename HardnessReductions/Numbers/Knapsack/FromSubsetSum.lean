import HardnessReductions.Numbers.SubsetSum
import HardnessReductions.Numbers.Knapsack

/-!
# SUBSET SUM → KNAPSACK

Give every number both roles: it is the size of its item and also its value.
A selection then has one total, which the capacity bounds from above and the
goal from below; setting both to the target makes the two bounds meet, and
"total size at most `t` and total value at least `t`" says exactly "total
`t`".

The construction is the smallest illustration of a recurring pattern: a
minimization threshold and a maximization threshold on the *same* quantity
pin it down. Nothing else in the reduction does any work — the entire
mathematical content is `sum_fst_eq_sum_snd_sizeValue`, which says the two
totals of a selection coincide.

The reindexing that the proof does have to do is not the construction's, it is
the size model's: `sizeValue` is built with `List.map`, so its length is only
*propositionally* the original's, and selections transport along `finCongr`.
-/

namespace Hardness

/-- The items built from a list of numbers: each number becomes an item whose
size and value are both that number. -/
def sizeValue (nums : List ℕ) : List (ℕ × ℕ) := nums.map fun n ↦ (n, n)

/-- The items are as many as the numbers. Propositional, not definitional —
which is why selections have to transport (`finCongr`) rather than simply be
reused. -/
theorem length_sizeValue (nums : List ℕ) : (sizeValue nums).length = nums.length :=
  List.length_map ..

/-- Each item carries its number in both coordinates. -/
theorem getElem_sizeValue (nums : List ℕ) (i : ℕ) (hi : i < (sizeValue nums).length) :
    (sizeValue nums)[i]'hi
      = (nums[i]'(by rwa [length_sizeValue] at hi), nums[i]'(by rwa [length_sizeValue] at hi)) :=
  List.getElem_map ..

/-- **Size and value agree**: a selection's total size is its total value. This
is the whole content of the reduction — the capacity then bounds from above
exactly what the goal bounds from below. -/
theorem sum_fst_eq_sum_snd_sizeValue (nums : List ℕ)
    (s : Finset (Fin (sizeValue nums).length)) :
    (∑ i ∈ s, ((sizeValue nums)[i.1]'i.isLt).1)
      = ∑ i ∈ s, ((sizeValue nums)[i.1]'i.isLt).2 :=
  Finset.sum_congr rfl fun i _ ↦ by rw [getElem_sizeValue]

/-- A selection of numbers, transported to the items, keeps its total. -/
theorem sum_fst_sizeValue_map (nums : List ℕ) (s : Finset (Fin nums.length)) :
    (∑ i ∈ s.map (finCongr (length_sizeValue nums)).symm.toEmbedding,
        ((sizeValue nums)[i.1]'i.isLt).1) = ∑ i ∈ s, nums[i.1]'i.isLt := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [getElem_sizeValue]; rfl

/-- A selection of items, transported to the numbers, keeps its total. -/
theorem sum_getElem_sizeValue_map (nums : List ℕ)
    (s : Finset (Fin (sizeValue nums).length)) :
    (∑ i ∈ s.map (finCongr (length_sizeValue nums)).toEmbedding, nums[i.1]'i.isLt)
      = ∑ i ∈ s, ((sizeValue nums)[i.1]'i.isLt).1 := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [getElem_sizeValue]; rfl

/-- **Correctness of the reduction**, over unbundled data: the numbers admit a
subset summing to `t` exactly when the built items admit a selection of size at
most `t` and value at least `t`. Forward, the subset serves as the selection;
backward, the two thresholds squeeze the single total onto `t`. -/
theorem exists_subsetSum_iff_exists_knapsack (nums : List ℕ) (t : ℕ) :
    (∃ s : Finset (Fin nums.length), ∑ i ∈ s, nums[i.1]'i.isLt = t) ↔
      ∃ s : Finset (Fin (sizeValue nums).length),
        (∑ i ∈ s, ((sizeValue nums)[i.1]'i.isLt).1) ≤ t ∧
          t ≤ ∑ i ∈ s, ((sizeValue nums)[i.1]'i.isLt).2 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map (finCongr (length_sizeValue nums)).symm.toEmbedding, ?_, ?_⟩
    · rw [sum_fst_sizeValue_map, hs]
    · rw [← sum_fst_eq_sum_snd_sizeValue, sum_fst_sizeValue_map, hs]
  · rintro ⟨s, hle, hge⟩
    refine ⟨s.map (finCongr (length_sizeValue nums)).toEmbedding, ?_⟩
    rw [sum_getElem_sizeValue_map]
    rw [← sum_fst_eq_sum_snd_sizeValue] at hge
    omega

/-- The KNAPSACK instance built from a SUBSET SUM instance: every number
becomes an item of that size and that value, and both thresholds are the
target. -/
def subsetSumToKnapsackInstance (x : NumberTargetInstance) : KnapsackInstance where
  items := sizeValue x.nums
  capacity := x.target
  goal := x.target

/-- SUBSET SUM reduces to KNAPSACK: sizes and values are both the given
numbers, and the capacity and the goal are both the target. -/
def subsetSumToKnapsack : SUBSET_SUM ⟶ᵣ KNAPSACK :=
  ⟨subsetSumToKnapsackInstance, fun x ↦
    exists_subsetSum_iff_exists_knapsack x.nums x.target⟩

end Hardness

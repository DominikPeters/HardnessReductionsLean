import HardnessReductions.Numbers.Partition
import HardnessReductions.Numbers.SubsetSum

/-!
# Subset Sum → Partition

The classic padding reduction. Given `(nums, t)` with total `S := nums.sum`
and a valid target `t ≤ S`, adjoin the two padding elements `S + 1 - t` and
`t + 1`. The padded list has total `2 * S + 2`, so an equal split must put
exactly `S + 1` into each half. The two padding elements together sum to
`S + 2 > S + 1`, while the original elements only reach `S < S + 1`, so each
half contains exactly one padding element; the half containing `S + 1 - t`
consists otherwise of original elements summing to exactly `t`.

Invalid targets `t > S` are trivial no-instances of SUBSET SUM (any selection
sums to at most `S`) and are sent to a fixed no-instance of PARTITION (a list
with odd total).

Index bookkeeping: selections from `a :: b :: l` are finsets over
`Fin (l.length + 2)`; we split their sums by membership of the indices `0`
and `1` (`sum_split_zero_one`), the remaining indices `i.succ.succ`
corresponding bijectively to indices `i` of `l`.
-/

namespace Hardness

/-- A fixed no-instance of PARTITION: a single `1` cannot be split evenly. -/
def partitionNoInstance : PartitionInstance := { nums := [1] }

theorem not_partition_partitionNoInstance : ¬ PARTITION partitionNoInstance := by
  rintro ⟨s, hs⟩
  have hsum : partitionNoInstance.nums.sum = 1 := rfl
  omega

/-- Splitting an index-sum over `Fin (n + 1)` into the contribution of the
index `0` and the contributions of the successor indices. -/
theorem sum_split_zero {n : ℕ} (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℕ) :
    ∑ i ∈ s, f i =
      (if 0 ∈ s then f 0 else 0) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ s), f i.succ := by
  rw [← Fintype.sum_ite_mem s f, Fin.sum_univ_succ, Finset.sum_filter]

/-- Splitting an index-sum over `Fin (n + 2)` into the contributions of the
indices `0` and `1` and the contributions of the doubly-successor indices. -/
theorem sum_split_zero_one {n : ℕ} (s : Finset (Fin (n + 2))) (f : Fin (n + 2) → ℕ) :
    ∑ i ∈ s, f i =
      ((if 0 ∈ s then f 0 else 0) + (if 1 ∈ s then f 1 else 0)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.succ.succ ∈ s), f i.succ.succ := by
  rw [sum_split_zero s f,
    sum_split_zero (Finset.univ.filter fun i ↦ i.succ ∈ s) (fun i ↦ f i.succ)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_zero_eq_one,
    Nat.add_assoc]

/-- The mathematical content of the reduction, valid case `t ≤ l.sum`: some
set of indices of `l` sums to `t` iff the padded list
`(l.sum + 1 - t) :: (t + 1) :: l` splits into two halves of equal sum. -/
theorem exists_subsetSum_iff_exists_partition (l : List ℕ) (t : ℕ) (ht : t ≤ l.sum) :
    (∃ s : Finset (Fin l.length), ∑ i ∈ s, l[i.1] = t) ↔
      ∃ s : Finset (Fin (l.length + 2)),
        2 * ∑ i ∈ s, ((l.sum + 1 - t) :: (t + 1) :: l)[i.1] =
          ((l.sum + 1 - t) :: (t + 1) :: l).sum := by
  constructor
  · -- Pad the selection with the element `l.sum + 1 - t` (at index `0`).
    rintro ⟨s, hs⟩
    have h0 : (0 : Fin (l.length + 2)) ∈ insert 0 (s.image fun j ↦ j.succ.succ) :=
      Finset.mem_insert_self _ _
    have h1 : (1 : Fin (l.length + 2)) ∉ insert 0 (s.image fun j ↦ j.succ.succ) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [← Fin.succ_zero_eq_one] at h
        exact Fin.succ_ne_zero _ h
      · obtain ⟨j, _, hji⟩ := Finset.mem_image.mp h
        rw [← Fin.succ_zero_eq_one] at hji
        exact Fin.succ_ne_zero _ (Fin.succ_inj.mp hji)
    have hfilter : (Finset.univ.filter
        fun i : Fin l.length ↦ i.succ.succ ∈ insert 0 (s.image fun j ↦ j.succ.succ)) = s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · rintro (h | ⟨j, hj, hji⟩)
        · exact absurd h (Fin.succ_ne_zero _)
        · obtain rfl : j = i := Fin.succ_inj.mp (Fin.succ_inj.mp hji)
          exact hj
      · intro hi
        exact Or.inr ⟨i, hi, rfl⟩
    refine ⟨insert 0 (s.image fun j ↦ j.succ.succ), ?_⟩
    rw [sum_split_zero_one, if_pos h0, if_neg h1, hfilter]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.sum_cons]
    omega
  · -- Read off the original elements of the half containing `l.sum + 1 - t`.
    rintro ⟨s, hs⟩
    rw [sum_split_zero_one] at hs
    simp only [Fin.val_zero, Fin.val_one, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.sum_cons] at hs
    have hle := sum_getElem_le_sum l (Finset.univ.filter fun i : Fin l.length ↦ i.succ.succ ∈ s)
    by_cases h0 : (0 : Fin (l.length + 2)) ∈ s
    · by_cases h1 : (1 : Fin (l.length + 2)) ∈ s
      · -- Both padding elements in one half: it exceeds `l.sum + 1`.
        rw [if_pos h0, if_pos h1] at hs
        exact absurd hs (by omega)
      · -- The half contains `l.sum + 1 - t`: its original part sums to `t`.
        rw [if_pos h0, if_neg h1] at hs
        exact ⟨Finset.univ.filter fun i : Fin l.length ↦ i.succ.succ ∈ s, by omega⟩
    · by_cases h1 : (1 : Fin (l.length + 2)) ∈ s
      · -- The half contains `t + 1`: take the complementary original part.
        rw [if_neg h0, if_pos h1] at hs
        have hcompl := Finset.sum_compl_add_sum
          (Finset.univ.filter fun i : Fin l.length ↦ i.succ.succ ∈ s)
          fun i : Fin l.length ↦ l[i.1]
        rw [Fin.sum_univ_getElem] at hcompl
        exact ⟨(Finset.univ.filter fun i : Fin l.length ↦ i.succ.succ ∈ s)ᶜ, by omega⟩
      · -- No padding element: the half reaches at most `l.sum < l.sum + 1`.
        rw [if_neg h0, if_neg h1] at hs
        exact absurd hs (by omega)

/-- SUBSET SUM reduces to PARTITION by adjoining the two padding elements
`sum + 1 - target` and `target + 1`. Invalid targets `target > sum` (trivial
no-instances, where the truncated subtraction would be wrong) are sent to a
fixed no-instance. -/
def subsetSumToPartition : SUBSET_SUM ⟶ᵣ PARTITION where
  map x :=
    if x.target ≤ x.nums.sum then
      { nums := (x.nums.sum + 1 - x.target) :: (x.target + 1) :: x.nums }
    else
      partitionNoInstance
  correct x := by
    by_cases h : x.target ≤ x.nums.sum
    · rw [if_pos h]
      exact exists_subsetSum_iff_exists_partition x.nums x.target h
    · rw [if_neg h]
      constructor
      · rintro ⟨s, hs⟩
        have hle := sum_getElem_le_sum x.nums s
        omega
      · intro hp
        exact absurd hp not_partition_partitionNoInstance

end Hardness

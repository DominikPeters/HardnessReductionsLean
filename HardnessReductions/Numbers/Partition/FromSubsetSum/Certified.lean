import HardnessReductions.Cert.Bridge
import HardnessReductions.Numbers.Encoding
import HardnessReductions.Numbers.Partition.FromSubsetSum

/-!
# Subset Sum → Partition, certified

The instance map of `subsetSumToPartition` as a program of the builder
language, and the bridged reduction on concrete instances. The polynomial
cost and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness reuses the abstract lemma
`exists_subsetSum_iff_exists_partition` unchanged.

The concrete encodings, decoders, and accessor programs live in
`Numbers/Encoding.lean`; they are junk-free, so — unlike for graphs — no
convention for ill-formed inputs appears anywhere in this file.
-/

namespace Hardness
namespace Cert

/-! ## The program -/

/-- The Subset Sum → Partition instance map as a program: for a valid target
(`target ≤ total`) adjoin the two padding elements `total + 1 - target` and
`target + 1`; an invalid target takes the branch to `[1]`, the encoding of
the fixed no-instance `partitionNoInstance`. -/
def subsetSumToPartitionCode : Code NumberTargetTy PartitionTy :=
  .branch (.comp (.pair ntTarget ntTotal) .natLe)
    (Code.cons
      (.comp (.pair (.comp (.pair ntTotal (.const .nat 1)) .natAdd) ntTarget) .natSub)
      (Code.cons (.comp (.pair ntTarget (.const .nat 1)) .natAdd) ntNums))
    (.const PartitionTy [1])

/-- Total `9`, valid target `5`: the padding elements `9 + 1 - 5 = 5` and
`5 + 1 = 6` are adjoined in front of the numbers. -/
example : subsetSumToPartitionCode.eval ([2, 3, 4], 5) = [5, 6, 2, 3, 4] := by rfl

/-- The empty list with target `0` (a yes-instance) pads to `[1, 1]`. -/
example : subsetSumToPartitionCode.eval ([], 0) = [1, 1] := by rfl

/-- An invalid target `7 > 1 + 2` takes the branch to the fixed no-instance. -/
example : subsetSumToPartitionCode.eval ([1, 2], 7) = [1] := by rfl

/-- Correctness of `subsetSumToPartitionCode` on concrete instances, stated
over unbundled data (the decoded fields are defeq to the pair components). -/
theorem subsetSumToPartitionCode_correct (nums : List ℕ) (t : ℕ) :
    Concrete.SUBSET_SUM (nums, t) ↔
      Concrete.PARTITION (subsetSumToPartitionCode.eval (nums, t)) := by
  by_cases h : t ≤ nums.sum
  · -- valid target: the program adjoins the two padding elements
    have heval : subsetSumToPartitionCode.eval (nums, t) =
        (nums.sum + 1 - t) :: (t + 1) :: nums := by
      simp [subsetSumToPartitionCode, Code.cons, ntNums, ntTarget, ntTotal, Code.eval, h]
    rw [heval]
    exact exists_subsetSum_iff_exists_partition nums t h
  · -- invalid target: the program emits the fixed no-instance
    have heval : subsetSumToPartitionCode.eval (nums, t) = [1] := by
      simp [subsetSumToPartitionCode, Code.cons, ntNums, ntTarget, ntTotal, Code.eval, h]
    rw [heval]
    constructor
    · intro hx
      obtain ⟨s, hs⟩ : ∃ s : Finset (Fin nums.length), ∑ i ∈ s, nums[i.1] = t := hx
      have hle := sum_getElem_le_sum nums s
      omega
    · intro hp
      exact absurd hp not_partition_partitionNoInstance

/-- **The bridged reduction**: the program `subsetSumToPartitionCode` is a
correct SUBSET SUM → PARTITION reduction on concrete instances. Its
polynomial cost and size bounds come from the generic theorem; its
correctness reuses the abstract lemma `exists_subsetSum_iff_exists_partition`
unchanged. -/
def subsetSumToPartitionCertified :
    CertifiedReduction Concrete.SUBSET_SUM Concrete.PARTITION where
  code := subsetSumToPartitionCode
  correct x := subsetSumToPartitionCode_correct x.1 x.2

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.SUBSET_SUM ⟶ᵣ Concrete.PARTITION :=
  subsetSumToPartitionCertified.toReduction

end Cert
end Hardness

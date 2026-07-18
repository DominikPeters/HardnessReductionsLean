import HardnessReductions.Cert.Bridge
import HardnessReductions.Numbers.SubsetSum
import HardnessReductions.Numbers.Partition
import HardnessReductions.Numbers.Partition.FromSubsetSum

/-!
# Subset Sum → Partition, certified

The instance map of `subsetSumToPartition` as a program of the builder
language, and the bridged reduction on concrete instances. The polynomial
cost and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness reuses the abstract lemma
`exists_subsetSum_iff_exists_partition` unchanged.

Unlike graphs, the encodings here are pleasantly junk-free: *every* pair of a
number list and a target is a SUBSET SUM instance, and *every* number list is
a PARTITION instance, so the decoders are plain repackagings and no
convention for ill-formed inputs is needed.
-/

namespace Hardness
namespace Cert

/-! ## Encodings -/

/-- Concrete SUBSET SUM instances: `(nums, target)`. Junk-free: every value
of this type is a meaningful instance. -/
def SubsetSumTy : Ty := .pair (.list .nat) .nat

/-- Decode a concrete SUBSET SUM instance. Total, and junk-free: a plain
repackaging. -/
def decodeSubsetSum (x : SubsetSumTy.denote) : SubsetSumInstance := ⟨x.1, x.2⟩

/-- Concrete PARTITION instances: the explicit list of numbers. Junk-free:
every value of this type is a meaningful instance. -/
def PartitionTy : Ty := .list .nat

/-- Decode a concrete PARTITION instance. Total, and junk-free: a plain
repackaging. -/
def decodePartition (x : PartitionTy.denote) : PartitionInstance := ⟨x⟩

namespace Concrete

/-- SUBSET SUM on concrete instances. -/
def SUBSET_SUM : Problem SubsetSumTy.denote :=
  Hardness.SUBSET_SUM.comap decodeSubsetSum

/-- PARTITION on concrete instances. -/
def PARTITION : Problem PartitionTy.denote :=
  Hardness.PARTITION.comap decodePartition

end Concrete

/-! ## The program -/

/-- The numbers of a concrete SUBSET SUM instance. -/
def ssNums : Code SubsetSumTy (.list .nat) := .fst

/-- The target of a concrete SUBSET SUM instance. -/
def ssTarget : Code SubsetSumTy .nat := .snd

/-- The total of the numbers, via the aggregate combinator `listSum`. -/
def ssTotal : Code SubsetSumTy .nat := .comp ssNums .listSum

/-- Derived cons: prepend the result of one program to a computed list, via
`listSingle` and `listAppend`. -/
def codeCons {σ τ : Ty} (a : Code σ τ) (l : Code σ (.list τ)) : Code σ (.list τ) :=
  .comp (.pair (.comp a .listSingle) l) .listAppend

/-- The Subset Sum → Partition instance map as a program: for a valid target
(`target ≤ total`) adjoin the two padding elements `total + 1 - target` and
`target + 1`; an invalid target takes the branch to `[1]`, the encoding of
the fixed no-instance `partitionNoInstance`. -/
def subsetSumToPartitionCode : Code SubsetSumTy PartitionTy :=
  .branch (.comp (.pair ssTarget ssTotal) .natLe)
    (codeCons
      (.comp (.pair (.comp (.pair ssTotal (.const .nat 1)) .natAdd) ssTarget) .natSub)
      (codeCons (.comp (.pair ssTarget (.const .nat 1)) .natAdd) ssNums))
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
      simp [subsetSumToPartitionCode, codeCons, ssNums, ssTarget, ssTotal, Code.eval, h]
    rw [heval]
    exact exists_subsetSum_iff_exists_partition nums t h
  · -- invalid target: the program emits the fixed no-instance
    have heval : subsetSumToPartitionCode.eval (nums, t) = [1] := by
      simp [subsetSumToPartitionCode, codeCons, ssNums, ssTarget, ssTotal, Code.eval, h]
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

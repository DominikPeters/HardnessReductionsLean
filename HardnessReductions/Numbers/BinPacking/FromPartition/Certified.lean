import HardnessReductions.Cert.Bridge
import HardnessReductions.Numbers.Encoding
import HardnessReductions.Numbers.BinPacking.FromPartition

/-!
# Partition → Bin Packing, certified

The instance map of `partitionToBinPacking` as a program of the builder
language, and the bridged reduction on concrete instances. The polynomial cost
and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness reuses the abstract lemma
`exists_partition_iff_exists_packing` unchanged.

The program is a single pass and a single aggregate: `Code.listMap` doubles
every size and `Code.listSum` computes the capacity. Doubling is what stands
in for halving the total, and this file is where that choice is forced —
the language has no division, and by the standing rule it never will acquire
one for a client that can avoid it.
-/

namespace Hardness
namespace Cert

/-! ## The program -/

/-- The Partition → Bin Packing instance map as a program: double every number,
take the total as the capacity, and ask for two bins. -/
def partitionToBinPackingCode : Code PartitionTy BinPackingTy :=
  .pair (.listMap (.comp (.pair (.const .nat 2) .id) .natMul))
    (.pair .listSum (.const .nat 2))

/-- The numbers `[3, 1, 2]` (total `6`) become items `[6, 2, 4]` in two bins of
capacity `6`. -/
example : partitionToBinPackingCode.eval [3, 1, 2] = ([6, 2, 4], (6, 2)) := by rfl

/-- An odd total is carried through unchanged: `[1, 2]` becomes items `[2, 4]`
in two bins of capacity `3`, which no assignment fills — a no-instance, as the
source is. -/
example : partitionToBinPackingCode.eval [1, 2] = ([2, 4], (3, 2)) := by rfl

/-- Correctness of `partitionToBinPackingCode` on concrete instances, stated
over unbundled data (the decoded fields are defeq to the components). -/
theorem partitionToBinPackingCode_correct (nums : List ℕ) :
    Concrete.PARTITION nums ↔
      Concrete.BIN_PACKING (partitionToBinPackingCode.eval nums) :=
  partitionToBinPacking.correct { nums := nums }

/-- **The bridged reduction**: the program `partitionToBinPackingCode` is a
correct PARTITION → BIN PACKING reduction on concrete instances. -/
def partitionToBinPackingCertified :
    CertifiedReduction Concrete.PARTITION Concrete.BIN_PACKING where
  code := partitionToBinPackingCode
  correct := partitionToBinPackingCode_correct

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.PARTITION ⟶ᵣ Concrete.BIN_PACKING :=
  partitionToBinPackingCertified.toReduction

end Cert
end Hardness

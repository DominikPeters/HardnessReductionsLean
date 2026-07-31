import HardnessReductions.Numbers.Encoding
import HardnessReductions.Numbers.BinPacking.FromPartition.Certified
import HardnessReductions.Scheduling.Encoding
import HardnessReductions.Scheduling.MultiprocessorScheduling.FromBinPacking

/-!
# Bin Packing → Multiprocessor Scheduling, certified

The instance map of `binPackingToMultiprocessorScheduling` as a program of the
builder language, and the bridged reduction on concrete instances. The
polynomial cost and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness reuses the abstract lemma
`exists_isPacking_iff_exists_isSchedule` unchanged.

The program is the smallest in the catalog that is not a plain re-pairing: it
swaps the capacity and the bin count into the scheduling order, and branches on
`bins = 0` to emit unit lengths there. That branch is the whole of the
degenerate-case argument the reduction file explains, and it is a program
because `Code.natEq` decides it.
-/

namespace Hardness
namespace Cert

/-! ## The program -/

/-- The Bin Packing → Multiprocessor Scheduling instance map as a program: the
sizes become the lengths (unit lengths when there are no bins), the bins become
the processors, the capacity becomes the deadline. -/
def bpToMpsCode : Code BinPackingTy MultiprocessorTy :=
  .pair
    (.branch (.comp (.pair bpBins (.const .nat 0)) .natEq)
      (.comp bpSizes (.listMap (.const .nat 1)))
      bpSizes)
    (.pair bpBins bpCapacity)

/-- Three items in two bins of capacity `7`: the data crosses over, reordered. -/
example : bpToMpsCode.eval ([4, 3, 5], (7, 2)) = ([4, 3, 5], (2, 7)) := by rfl

/-- With no bins the lengths are emitted as `1`s, so an item makes the emitted
instance unschedulable — matching the source, where an item cannot be placed. -/
example : bpToMpsCode.eval ([0, 0], (7, 0)) = ([1, 1], (0, 7)) := by rfl

/-- The decoded emitted instance is the abstract instance map's value. -/
theorem decodeMultiprocessor_bpToMpsCode (y : BinPackingTy.denote) :
    decodeMultiprocessor (bpToMpsCode.eval y)
      = binPackingToMultiprocessorScheduling.map (decodeBinPacking y) := by
  by_cases hb : y.2.2 = 0
  · simp [bpToMpsCode, bpSizes, bpBins, bpCapacity, decodeMultiprocessor,
      decodeBinPacking, binPackingToMultiprocessorScheduling, Code.eval, hb]
  · simp [bpToMpsCode, bpSizes, bpBins, bpCapacity, decodeMultiprocessor,
      decodeBinPacking, binPackingToMultiprocessorScheduling, Code.eval, hb]

/-- Correctness of `bpToMpsCode` on concrete instances. -/
theorem bpToMpsCode_correct (y : BinPackingTy.denote) :
    Concrete.BIN_PACKING y ↔ Concrete.MULTIPROCESSOR_SCHEDULING (bpToMpsCode.eval y) := by
  change BIN_PACKING (decodeBinPacking y) ↔
    MULTIPROCESSOR_SCHEDULING (decodeMultiprocessor (bpToMpsCode.eval y))
  rw [decodeMultiprocessor_bpToMpsCode]
  exact binPackingToMultiprocessorScheduling.correct _

/-- **The bridged reduction**: the program `bpToMpsCode` is a correct
BIN PACKING → MULTIPROCESSOR SCHEDULING reduction on concrete instances. -/
def bpToMpsCertified :
    CertifiedReduction Concrete.BIN_PACKING Concrete.MULTIPROCESSOR_SCHEDULING where
  code := bpToMpsCode
  correct := bpToMpsCode_correct

/-- The certified PARTITION → MULTIPROCESSOR SCHEDULING reduction, the composite
program. -/
def partitionToMpsCertified :
    CertifiedReduction Concrete.PARTITION Concrete.MULTIPROCESSOR_SCHEDULING :=
  partitionToBinPackingCertified.comp bpToMpsCertified

end Cert
end Hardness

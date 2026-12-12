import HardnessReductions.Numbers.Encoding
import HardnessReductions.Numbers.BinPacking.FromPartition.Certified
import HardnessReductions.Numbers.BinPacking.FromPartition3.Adequacy
import HardnessReductions.Scheduling.Encoding
import HardnessReductions.Scheduling.MultiprocessorScheduling.FromBinPacking

/-!
# Bin Packing → Multiprocessor Scheduling, certified

The instance map of `binPackingToMultiprocessorScheduling` as a program of the
builder language, and the bridged reduction on concrete instances. The
polynomial cost and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness reuses the abstract lemma
`exists_isPacking_iff_exists_isSchedule` unchanged.

Both programs swap the capacity and bin count into the scheduling order. With
zero bins they emit unit lengths, as required by the degenerate case.
`Code.natEq` tests zero in binary and `Code.isNil` tests the unary numeral.
The 3-PARTITION chain stays unary throughout.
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

/-! ## The unary program -/

/-- The same map in unary: an empty bin numeral triggers unit lengths.
Otherwise every numeral passes through unchanged. -/
def bpToMpsUnaryCode : Code BinPackingUnaryTy MultiprocessorUnaryTy :=
  .pair
    (.branch (Code.isNil bpuBins)
      (.comp bpuSizes (.listMap (unaryConst 1)))
      bpuSizes)
    (.pair bpuBins bpuCapacity)

/-- A single `false` still counts as one bin. -/
example : bpToMpsUnaryCode.eval ([[], [false]], ([true, true], [false]))
    = ([[], [false]], ([false], [true, true])) := rfl

/-- Even a size-zero item must be placed, so with no bins it gets unit length. -/
example : bpToMpsUnaryCode.eval ([[]], ([true], [])) = ([[true]], ([], [true])) := rfl

/-- What the program emits, with the branch test read as a numerical equality. -/
theorem bpToMpsUnaryCode_eval (y : BinPackingUnaryTy.denote) :
    bpToMpsUnaryCode.eval y =
      ((if unaryVal y.2.2 = 0 then y.1.map (fun _ ↦ [true]) else y.1), (y.2.2, y.2.1)) := by
  change ((if decide (unaryVal y.2.2 = 0) = true then _ else _), _) = _
  simp only [decide_eq_true_eq]
  rfl

/-- Decoding the unary output recovers the very same abstract map as in the
binary certificate, including its unit lengths when there are no bins. -/
theorem decodeMultiprocessorUnary_bpToMpsUnaryCode (y : BinPackingUnaryTy.denote) :
    decodeMultiprocessorUnary (bpToMpsUnaryCode.eval y)
      = binPackingToMultiprocessorScheduling.map (decodeBinPackingUnary y) := by
  rw [bpToMpsUnaryCode_eval]
  simp only [decodeMultiprocessorUnary, decodeBinPackingUnary,
    binPackingToMultiprocessorScheduling, apply_ite (List.map unaryVal), List.map_map]
  rfl

/-- Correctness of the unary program on all concrete inputs. -/
theorem bpToMpsUnaryCode_correct (y : BinPackingUnaryTy.denote) :
    Concrete.BIN_PACKING_UNARY y ↔
      Concrete.MULTIPROCESSOR_SCHEDULING_UNARY (bpToMpsUnaryCode.eval y) := by
  change BIN_PACKING (decodeBinPackingUnary y) ↔
    MULTIPROCESSOR_SCHEDULING (decodeMultiprocessorUnary (bpToMpsUnaryCode.eval y))
  rw [decodeMultiprocessorUnary_bpToMpsUnaryCode]
  exact binPackingToMultiprocessorScheduling.correct _

/-- BIN PACKING reduces to MULTIPROCESSOR SCHEDULING, unary at both ends. -/
def bpToMpsUnaryCertified :
    CertifiedReduction Concrete.BIN_PACKING_UNARY
      Concrete.MULTIPROCESSOR_SCHEDULING_UNARY where
  code := bpToMpsUnaryCode
  correct := bpToMpsUnaryCode_correct

/-! ## The chains, composed -/

/-- Windowed 3-PARTITION reduces to MULTIPROCESSOR SCHEDULING through BIN
PACKING, with every number in unary at both steps. -/
def threePartitionToMpsCertified :
    CertifiedReduction Concrete.THREE_PARTITION_UNARY_WINDOW
      Concrete.MULTIPROCESSOR_SCHEDULING_UNARY :=
  threePartitionToBinPackingCertified.comp bpToMpsUnaryCertified

/-- The same chain from 3-DIMENSIONAL MATCHING, through 4-PARTITION,
3-PARTITION and BIN PACKING. -/
def matching3DToMpsCertified :
    CertifiedReduction Concrete.MATCHING_3D Concrete.MULTIPROCESSOR_SCHEDULING_UNARY :=
  matching3DToBinPackingCertified.comp bpToMpsUnaryCertified

end Cert
end Hardness

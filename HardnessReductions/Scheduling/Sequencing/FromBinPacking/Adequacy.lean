import HardnessReductions.Cert.Bridge
import HardnessReductions.Scheduling.Sequencing.FromBinPacking.Code
import HardnessReductions.Numbers.BinPacking.FromPartition3.Adequacy

/-!
# Bin Packing → Sequencing, certified

The bridged reduction, unary at both ends, and the chains it completes.

Adequacy is a list identity: the decoded task list is the abstract
construction's, block by block. The item block is a `listMapEnv` over the sizes,
so its decoding is a `List.map_map` away; the enforcer block is a map over the
filtered indices `1, …, m - 1`, so its decoding needs `filter_pos_range` and the
observation that `unaryOfBounded`'s truncation is inert at an index below the bin
count. No gadget object has to be realized as a *position* of the emitted list —
the tasks are read off in the order they are emitted — so the block-numbering
layer never appears; what plays its part is the entry's `sequencing_iff_of_enum`,
already crossed on the abstract side.

Composing with `BinPacking/FromPartition3.lean` gives **Garey–Johnson's own
statement**: SEQUENCING WITH RELEASE TIMES AND DEADLINES is NP-complete in the
strong sense, hard from 3-PARTITION inside its window, with a program at every
step.
-/

namespace Hardness
namespace Cert

/-- **Adequacy**: the decoded emitted instance is the abstract instance map's
value. -/
theorem decodeSequencingUnary_code (y : BinPackingUnaryTy.denote) :
    decodeSequencingUnary (SqCode.code.eval y)
      = binPackingToSequencing.map (decodeBinPackingUnary y) := by
  have hbins : (decodeBinPackingUnary y).bins = unaryVal y.2.2 := rfl
  by_cases hb : y.2.2 = []
  · -- no bins: unit lengths due at once
    have heval : SqCode.code.eval y = SqCode.unitTasks.eval y := by
      change (if (Code.isNil bpuBins).eval y = true then _ else _) = _
      rw [if_pos ((isNil_eval_true bpuBins y).mpr hb)]
    have hzero : (decodeBinPackingUnary y).bins = 0 := by
      rw [hbins, hb]; rfl
    have hunit : SqCode.unitTasks.eval y
        = y.1.map fun _ ↦ (([true] : List Bool), (([] : List Bool), ([] : List Bool))) := rfl
    change decodeSequencingUnary (SqCode.code.eval y)
      = (if (decodeBinPackingUnary y).bins = 0 then
          ⟨(decodeBinPackingUnary y).sizes.map fun _ ↦ (1, 0, 0)⟩
        else ⟨seqTasks (decodeBinPackingUnary y)⟩)
    rw [heval, hunit, if_pos hzero]
    change (⟨(y.1.map fun _ ↦ (([true] : List Bool), (([] : List Bool), ([] : List Bool)))).map
      fun t ↦ (unaryVal t.1, unaryVal t.2.1, unaryVal t.2.2)⟩ : SequencingInstance) = _
    change (⟨_⟩ : SequencingInstance) = ⟨(y.1.map unaryVal).map fun _ ↦ (1, 0, 0)⟩
    rw [List.map_map, List.map_map]
    exact congrArg SequencingInstance.mk (List.map_congr_left fun a _ ↦ rfl)
  · -- the blocked instance
    have heval : SqCode.code.eval y
        = SqCode.itemTasks.eval y ++ SqCode.enforcerTasks.eval y := by
      change (if (Code.isNil bpuBins).eval y = true then _ else _) = _
      rw [if_neg fun hc ↦ hb ((isNil_eval_true bpuBins y).mp hc)]
      rfl
    have hnz : (decodeBinPackingUnary y).bins ≠ 0 := by
      rw [hbins]
      exact fun hc ↦ hb (List.eq_nil_of_length_eq_zero hc)
    change decodeSequencingUnary (SqCode.code.eval y)
      = (if (decodeBinPackingUnary y).bins = 0 then
          ⟨(decodeBinPackingUnary y).sizes.map fun _ ↦ (1, 0, 0)⟩
        else ⟨seqTasks (decodeBinPackingUnary y)⟩)
    rw [if_neg hnz]
    change (⟨(SqCode.code.eval y).map
      fun t ↦ (unaryVal t.1, unaryVal t.2.1, unaryVal t.2.2)⟩ : SequencingInstance) = _
    rw [heval, List.map_append, SqCode.decode_itemTasks, SqCode.decode_enforcerTasks]
    change (⟨_ ++ _⟩ : SequencingInstance)
      = ⟨(y.1.map unaryVal).map (fun a ↦ (a, 0,
            unaryVal y.2.2 * (unaryVal y.2.1 + 1) - 1))
          ++ (List.range (unaryVal y.2.2 - 1)).map fun j ↦
              (1, (j + 1) * (unaryVal y.2.1 + 1) - 1, (j + 1) * (unaryVal y.2.1 + 1))⟩
    rw [List.map_map]
    exact congrArg SequencingInstance.mk
      (congrArg (· ++ (List.range (unaryVal y.2.2 - 1)).map fun j ↦
          (1, (j + 1) * (unaryVal y.2.1 + 1) - 1, (j + 1) * (unaryVal y.2.1 + 1)))
        (List.map_congr_left fun a _ ↦ rfl))

/-- **The bridged reduction**: BIN PACKING reduces to SEQUENCING WITH RELEASE
TIMES AND DEADLINES, certified against the unary avatars of both. -/
def binPackingToSequencingCertified :
    CertifiedReduction Concrete.BIN_PACKING_UNARY Concrete.SEQUENCING_UNARY where
  code := SqCode.code
  correct y := by
    change BIN_PACKING (decodeBinPackingUnary y)
      ↔ SEQUENCING (decodeSequencingUnary (SqCode.code.eval y))
    rw [decodeSequencingUnary_code]
    exact binPackingToSequencing.correct _

/-! ## Crossing to the binary avatar -/

/-- Read every unary number of a sequencing instance off as a binary one. -/
def sequencingUnaryToBinaryCode : Code SequencingUnaryTy SequencingTy :=
  .listMap (.pair (.comp .fst unaryToNat)
    (.pair (.comp (.comp .snd .fst) unaryToNat) (.comp (.comp .snd .snd) unaryToNat)))

theorem decodeSequencing_sequencingUnaryToBinaryCode (y : SequencingUnaryTy.denote) :
    decodeSequencing (sequencingUnaryToBinaryCode.eval y) = decodeSequencingUnary y :=
  rfl

/-- **The crossing that is a program**: the unary avatar of SEQUENCING reduces to
the binary one, certified. -/
def sequencingUnaryToBinaryCertified :
    CertifiedReduction Concrete.SEQUENCING_UNARY Concrete.SEQUENCING where
  code := sequencingUnaryToBinaryCode
  correct _ := Iff.rfl

/-! ## The chains, composed -/

/-- **Garey–Johnson's statement**: 3-PARTITION inside its window reduces to
SEQUENCING WITH RELEASE TIMES AND DEADLINES, unary at both ends — SS1 is
NP-complete in the strong sense, certified end to end. -/
def threePartitionToSequencingCertified :
    CertifiedReduction Concrete.THREE_PARTITION_UNARY_WINDOW Concrete.SEQUENCING_UNARY :=
  threePartitionToBinPackingCertified.comp binPackingToSequencingCertified

/-- The same chain from 3-DIMENSIONAL MATCHING, through 4-PARTITION,
3-PARTITION and BIN PACKING. -/
def matching3DToSequencingCertified :
    CertifiedReduction Concrete.MATCHING_3D Concrete.SEQUENCING_UNARY :=
  matching3DToBinPackingCertified.comp binPackingToSequencingCertified

end Cert
end Hardness

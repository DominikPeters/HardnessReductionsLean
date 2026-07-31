import HardnessReductions.Cert.Bridge
import HardnessReductions.Numbers.BinPacking.FromPartition3.Code
import HardnessReductions.Numbers.Partition3.FromPartition4.Adequacy

/-!
# 3-Partition → Bin Packing, certified

The bridged reduction: the program of `FromPartition3/Code.lean` is a correct
3-PARTITION → BIN PACKING reduction on concrete *unary* instances, which is the
formal content of BIN PACKING being **strongly** NP-hard — hard even when every
number in the instance is written in unary, hence polynomially bounded in the
input's length.

Adequacy is short here because the reduction renames nothing: no gadget object
has to be realized as a position of an emitted list, so the block-numbering
layer never appears. All that is needed is that the decoded emitted instance is
the abstract map's value, which comes down to the two computations of the
program — the branch test deciding the window (`windowTest_eval`) and the bin
count being `n/3` (`binCountU_eval`).

Hardness of the binary avatar follows by composing with the unary → binary
crossing, which is a program (`binPackingUnaryToBinaryCode`); the reverse
crossing is not, and that asymmetry is the theorem `no_binary_to_unary`.
-/

namespace Hardness
namespace Cert

/-- **Adequacy**: the decoded emitted instance is the abstract instance map's
value. -/
theorem decodeBinPackingUnary_code (x : NumberTargetUnaryTy.denote) :
    decodeBinPackingUnary (BpCode.code.eval x)
      = threePartitionToBinPacking.map (decodeNumberTargetUnary x) := by
  change decodeBinPackingUnary (BpCode.code.eval x)
    = (if ThreePartitionWindow (decodeNumberTargetUnary x) then
        (⟨(decodeNumberTargetUnary x).nums, (decodeNumberTargetUnary x).target,
          (decodeNumberTargetUnary x).nums.length / 3⟩ : BinPackingInstance)
      else binPackingNoInstance)
  by_cases hw : ThreePartitionWindow (decodeNumberTargetUnary x)
  · have heval : BpCode.code.eval x = (x.1, (x.2, BpCode.binCountU.eval x)) := by
      change (if BpCode.windowTest.eval x = true then _ else _) = _
      rw [if_pos ((BpCode.windowTest_eval x).mpr hw)]
      rfl
    rw [heval, if_pos hw]
    change (⟨x.1.map unaryVal, unaryVal x.2,
      unaryVal (BpCode.binCountU.eval x)⟩ : BinPackingInstance) = _
    rw [BpCode.binCountU_eval]
    change _ = (⟨x.1.map unaryVal, unaryVal x.2, (x.1.map unaryVal).length / 3⟩ :
      BinPackingInstance)
    rw [List.length_map]
  · have heval : BpCode.code.eval x = BpCode.noInstance := by
      change (if BpCode.windowTest.eval x = true then _ else _) = _
      rw [if_neg fun hc ↦ hw ((BpCode.windowTest_eval x).mp hc)]
      rfl
    rw [heval, if_neg hw]
    rfl

/-- **The bridged reduction**: 3-PARTITION inside the Garey–Johnson window
reduces to BIN PACKING, certified against the unary avatars of both — the formal
content of "BIN PACKING is NP-complete in the strong sense". -/
def threePartitionToBinPackingCertified :
    CertifiedReduction Concrete.THREE_PARTITION_UNARY_WINDOW
      Concrete.BIN_PACKING_UNARY where
  code := BpCode.code
  correct x := by
    change (THREE_PARTITION.restrict ThreePartitionWindow) (decodeNumberTargetUnary x)
      ↔ BIN_PACKING (decodeBinPackingUnary (BpCode.code.eval x))
    rw [decodeBinPackingUnary_code]
    exact threePartitionToBinPacking.correct _

/-! ## Crossing to the binary avatar -/

/-- Read every unary number of a bin-packing instance off as a binary one. -/
def binPackingUnaryToBinaryCode : Code BinPackingUnaryTy BinPackingTy :=
  .pair (.comp .fst (.listMap unaryToNat))
    (.pair (.comp (.comp .snd .fst) unaryToNat) (.comp (.comp .snd .snd) unaryToNat))

theorem decodeBinPacking_binPackingUnaryToBinaryCode (y : BinPackingUnaryTy.denote) :
    decodeBinPacking (binPackingUnaryToBinaryCode.eval y) = decodeBinPackingUnary y :=
  rfl

/-- **The crossing that is a program**: the unary avatar of BIN PACKING reduces
to the binary one, certified. Strong hardness therefore implies ordinary
hardness, and 3-PARTITION → BIN PACKING holds in the binary encoding too. -/
def binPackingUnaryToBinaryCertified :
    CertifiedReduction Concrete.BIN_PACKING_UNARY Concrete.BIN_PACKING where
  code := binPackingUnaryToBinaryCode
  correct _ := Iff.rfl

/-- The certified 3-PARTITION → BIN PACKING reduction into the *binary* avatar,
the composite program. -/
def threePartitionToBinPackingBinaryCertified :
    CertifiedReduction Concrete.THREE_PARTITION_UNARY_WINDOW Concrete.BIN_PACKING :=
  threePartitionToBinPackingCertified.comp binPackingUnaryToBinaryCertified

/-- **The chain, composed**: 3-DIMENSIONAL MATCHING reduces to BIN PACKING on
unary instances, with a program at every step — through 4-PARTITION and
3-PARTITION, both inside their windows. Strong NP-hardness of BIN PACKING,
certified end to end. -/
def matching3DToBinPackingCertified :
    CertifiedReduction Concrete.MATCHING_3D Concrete.BIN_PACKING_UNARY :=
  matching3DToThreePartitionCertified.comp threePartitionToBinPackingCertified

end Cert
end Hardness

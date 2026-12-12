import HardnessReductions.Numbers.Representation
import HardnessReductions.Scheduling.MultiprocessorScheduling.FromBinPacking.Certified
import HardnessReductions.Scheduling.Sequencing.FromBinPacking.Adequacy

/-!
# Representation: the bundled scheduling problems are their concrete encodings

The `Scheduling/` instalment of the representation theorems, and a degenerate
one for the same reason the number domain's are
(`Numbers/Representation.lean` explains it at length): a scheduling instance is
a list of numbers, or of triples of numbers, which is already first-order data,
so there is no carrier type to name and encoding is repackaging. In the binary
encodings both round trips are `rfl`, and stating them is the point — the
encoding is a bijection, so a degenerate decoder has nowhere to hide. The unary
avatars keep only the round trip through a bundled instance, decoding reading
lengths and forgetting entries.
-/

namespace Hardness
namespace Cert

/-- Encode a bundled MULTIPROCESSOR SCHEDULING instance: repackage the lengths,
the processor count and the deadline. -/
def encodeMultiprocessor (x : MultiprocessorInstance) : MultiprocessorTy.denote :=
  (x.lengths, (x.procs, x.deadline))

/-- **The round trip**: decoding the encoding returns the very same instance. -/
theorem decodeMultiprocessor_encodeMultiprocessor (x : MultiprocessorInstance) :
    decodeMultiprocessor (encodeMultiprocessor x) = x := rfl

/-- The other round trip: the encoding is a bijection here too. -/
theorem encodeMultiprocessor_decodeMultiprocessor (y : MultiprocessorTy.denote) :
    encodeMultiprocessor (decodeMultiprocessor y) = y := rfl

/-- MULTIPROCESSOR SCHEDULING is faithfully represented by its concrete
encoding. -/
def multiprocessorToConcrete :
    MULTIPROCESSOR_SCHEDULING ⟶ᵣ Concrete.MULTIPROCESSOR_SCHEDULING :=
  ⟨encodeMultiprocessor, fun _ ↦ Iff.rfl⟩

/-- Concrete MULTIPROCESSOR SCHEDULING interprets back: definitional. -/
def concreteToMultiprocessor :
    Concrete.MULTIPROCESSOR_SCHEDULING ⟶ᵣ MULTIPROCESSOR_SCHEDULING :=
  ⟨decodeMultiprocessor, fun _ ↦ Iff.rfl⟩

/-! ### The unary avatar -/

/-- Encode a bundled MULTIPROCESSOR SCHEDULING instance in unary. -/
def encodeMultiprocessorUnary (x : MultiprocessorInstance) :
    MultiprocessorUnaryTy.denote :=
  (x.lengths.map encodeUnary, (encodeUnary x.procs, encodeUnary x.deadline))

/-- **The round trip**: decoding the unary encoding returns the very same
instance. The reverse composite normalizes the entries of every numeral to
`true` rather than preserving them. -/
theorem decodeMultiprocessorUnary_encodeMultiprocessorUnary
    (x : MultiprocessorInstance) :
    decodeMultiprocessorUnary (encodeMultiprocessorUnary x) = x := by
  unfold decodeMultiprocessorUnary encodeMultiprocessorUnary
  rw [List.map_map]
  have h : (unaryVal ∘ encodeUnary) = id := funext fun n ↦ unaryVal_encodeUnary n
  rw [h, List.map_id, unaryVal_encodeUnary, unaryVal_encodeUnary]

/-- MULTIPROCESSOR SCHEDULING is faithfully represented by its concrete
*unary* encoding. -/
def multiprocessorToConcreteUnary :
    MULTIPROCESSOR_SCHEDULING ⟶ᵣ Concrete.MULTIPROCESSOR_SCHEDULING_UNARY :=
  ⟨encodeMultiprocessorUnary, fun x ↦ by
    change _ ↔ MULTIPROCESSOR_SCHEDULING
      (decodeMultiprocessorUnary (encodeMultiprocessorUnary x))
    rw [decodeMultiprocessorUnary_encodeMultiprocessorUnary]⟩

/-- Concrete unary MULTIPROCESSOR SCHEDULING interprets back: definitional. -/
def concreteUnaryToMultiprocessor :
    Concrete.MULTIPROCESSOR_SCHEDULING_UNARY ⟶ᵣ MULTIPROCESSOR_SCHEDULING :=
  ⟨decodeMultiprocessorUnary, fun _ ↦ Iff.rfl⟩

/-! ## SEQUENCING WITH RELEASE TIMES AND DEADLINES -/

/-- Encode a bundled SEQUENCING instance: its list of triples. -/
def encodeSequencing (x : SequencingInstance) : SequencingTy.denote := x.tasks

/-- **The round trip**: decoding the encoding returns the very same instance. -/
theorem decodeSequencing_encodeSequencing (x : SequencingInstance) :
    decodeSequencing (encodeSequencing x) = x := rfl

/-- The other round trip: the encoding is a bijection here too. -/
theorem encodeSequencing_decodeSequencing (y : SequencingTy.denote) :
    encodeSequencing (decodeSequencing y) = y := rfl

/-- SEQUENCING is faithfully represented by its concrete encoding. -/
def sequencingToConcrete : SEQUENCING ⟶ᵣ Concrete.SEQUENCING :=
  ⟨encodeSequencing, fun _ ↦ Iff.rfl⟩

/-- Concrete SEQUENCING interprets back: definitional. -/
def concreteToSequencing : Concrete.SEQUENCING ⟶ᵣ SEQUENCING :=
  ⟨decodeSequencing, fun _ ↦ Iff.rfl⟩

/-! ### The unary avatar -/

/-- Encode a bundled SEQUENCING instance in unary: every number a numeral. -/
def encodeSequencingUnary (x : SequencingInstance) : SequencingUnaryTy.denote :=
  x.tasks.map fun t ↦ (encodeUnary t.1, (encodeUnary t.2.1, encodeUnary t.2.2))

/-- **The round trip**: decoding the unary encoding returns the very same
instance. -/
theorem decodeSequencingUnary_encodeSequencingUnary (x : SequencingInstance) :
    decodeSequencingUnary (encodeSequencingUnary x) = x := by
  unfold decodeSequencingUnary encodeSequencingUnary
  rw [List.map_map]
  refine congrArg SequencingInstance.mk ?_
  rw [show ((fun t ↦ (unaryVal t.1, unaryVal t.2.1, unaryVal t.2.2)) ∘
      fun t : ℕ × ℕ × ℕ ↦ (encodeUnary t.1, encodeUnary t.2.1, encodeUnary t.2.2))
      = id from funext fun t ↦ by simp, List.map_id]

/-- SEQUENCING is faithfully represented by its concrete *unary* encoding. -/
def sequencingToConcreteUnary : SEQUENCING ⟶ᵣ Concrete.SEQUENCING_UNARY :=
  ⟨encodeSequencingUnary, fun x ↦ by
    change _ ↔ SEQUENCING (decodeSequencingUnary (encodeSequencingUnary x))
    rw [decodeSequencingUnary_encodeSequencingUnary]⟩

/-- Concrete unary SEQUENCING interprets back: definitional. -/
def concreteUnaryToSequencing : Concrete.SEQUENCING_UNARY ⟶ᵣ SEQUENCING :=
  ⟨decodeSequencingUnary, fun _ ↦ Iff.rfl⟩

/-! ## The loop, closed -/

/-- The abstract BIN PACKING → MULTIPROCESSOR SCHEDULING reduction, recovered
from the certified program. -/
example : BIN_PACKING ⟶ᵣ MULTIPROCESSOR_SCHEDULING :=
  binPackingToConcrete.comp
    (bpToMpsCertified.toReduction.comp concreteToMultiprocessor)

/-- The abstract reduction from windowed 3-PARTITION, recovered from the
certified chain through BIN PACKING that is unary at both steps. -/
noncomputable example :
    THREE_PARTITION.restrict ThreePartitionWindow ⟶ᵣ MULTIPROCESSOR_SCHEDULING :=
  threePartitionWindowToConcreteUnary.comp
    (threePartitionToMpsCertified.toReduction.comp concreteUnaryToMultiprocessor)

/-- **Garey–Johnson's statement, abstract**: windowed 3-PARTITION reduces to
SEQUENCING WITH RELEASE TIMES AND DEADLINES, recovered from the certified chain
that is unary at every step — the strong hardness of [SS1]. -/
noncomputable example :
    THREE_PARTITION.restrict ThreePartitionWindow ⟶ᵣ SEQUENCING :=
  threePartitionWindowToConcreteUnary.comp
    (threePartitionToSequencingCertified.toReduction.comp concreteUnaryToSequencing)

/-- The abstract PARTITION → MULTIPROCESSOR SCHEDULING reduction, recovered from
the composite certified program — the whole chain from a number problem into the
scheduling domain, with nothing left on the mathematical side alone. -/
example : PARTITION ⟶ᵣ MULTIPROCESSOR_SCHEDULING :=
  partitionToConcrete.comp
    (partitionToMpsCertified.toReduction.comp concreteToMultiprocessor)

end Cert
end Hardness

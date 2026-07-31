import HardnessReductions.Numbers.Representation
import HardnessReductions.Scheduling.MultiprocessorScheduling.FromBinPacking.Certified

/-!
# Representation: the bundled scheduling problems are their concrete encodings

The `Scheduling/` instalment of the representation theorems, and a degenerate
one for the same reason the number domain's are
(`Numbers/Representation.lean` explains it at length): a scheduling instance is
a list of numbers and two numbers, which is already first-order data, so there
is no carrier type to name and encoding is repackaging. Both round trips are
`rfl`, and stating them is the point — the encoding is a bijection, so a
degenerate decoder has nowhere to hide.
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

/-! ## The loop, closed -/

/-- The abstract BIN PACKING → MULTIPROCESSOR SCHEDULING reduction, recovered
from the certified program. -/
example : BIN_PACKING ⟶ᵣ MULTIPROCESSOR_SCHEDULING :=
  binPackingToConcrete.comp
    (bpToMpsCertified.toReduction.comp concreteToMultiprocessor)

/-- The abstract PARTITION → MULTIPROCESSOR SCHEDULING reduction, recovered from
the composite certified program — the whole chain from a number problem into the
scheduling domain, with nothing left on the mathematical side alone. -/
example : PARTITION ⟶ᵣ MULTIPROCESSOR_SCHEDULING :=
  partitionToConcrete.comp
    (partitionToMpsCertified.toReduction.comp concreteToMultiprocessor)

end Cert
end Hardness

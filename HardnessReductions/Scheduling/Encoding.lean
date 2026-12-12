import HardnessReductions.Cert.Bridge
import HardnessReductions.Scheduling.MultiprocessorScheduling
import HardnessReductions.Scheduling.Sequencing
import HardnessReductions.Numbers.Unary.Code

/-!
# Concrete encoding of scheduling instances

A concrete MULTIPROCESSOR SCHEDULING instance is `(lengths, (procs, deadline))`.
Junk-free, as the number domain's encodings are: *every* value of the type is a
meaningful instance, so the decoder is a plain repackaging and no convention for
ill-formed inputs is needed. The tasks are the positions of the length list, so
the size-model discipline is automatic — every task is represented, duplicate
lengths are distinct tasks, and the numbers are charged by bit length in the
binary encoding and by list length in the unary one.

The shape coincides with `BinPackingTy`, which is not an accident: the reduction
from BIN PACKING is very nearly the identity on data, and the entry's content
lies in the correctness proof rather than in the transformation
(`MultiprocessorScheduling/FromBinPacking.lean`).
-/

namespace Hardness
namespace Cert

/-- Concrete MULTIPROCESSOR SCHEDULING instances: `(lengths, (procs, deadline))`.
Junk-free: every value of this type is a meaningful instance, `procs = 0`
included. -/
abbrev MultiprocessorTy : Ty := .pair (.list .nat) (.pair .nat .nat)

/-- Decode a concrete MULTIPROCESSOR SCHEDULING instance. Total, and junk-free:
a plain repackaging. -/
def decodeMultiprocessor (x : MultiprocessorTy.denote) : MultiprocessorInstance :=
  ⟨x.1, x.2.1, x.2.2⟩

/-! ### Accessors -/

/-- The task lengths of a concrete scheduling instance. -/
def mpLengths : Code MultiprocessorTy (.list .nat) := .fst

/-- The processor count of a concrete scheduling instance. -/
def mpProcs : Code MultiprocessorTy .nat := .comp .snd .fst

/-- The deadline of a concrete scheduling instance. -/
def mpDeadline : Code MultiprocessorTy .nat := .comp .snd .snd

/-! ### The unary avatar -/

/-- Concrete *unary* MULTIPROCESSOR SCHEDULING instances: the task lengths,
processor count and deadline are all unary numerals. -/
abbrev MultiprocessorUnaryTy : Ty :=
  .pair (.list Ty.unary) (.pair Ty.unary Ty.unary)

/-- Decode every numeral by length, ignoring its entries. This is total even
for an empty list of tasks or a processor count of zero. -/
def decodeMultiprocessorUnary (x : MultiprocessorUnaryTy.denote) :
    MultiprocessorInstance :=
  ⟨x.1.map unaryVal, unaryVal x.2.1, unaryVal x.2.2⟩

/-! ## Sequencing instances

A concrete SEQUENCING instance is a list of `(length, (release, deadline))`
triples — one list of triples rather than three parallel lists, which is what
keeps the decoding junk-free (`Scheduling/Defs.lean`). The unary avatar carries
the same shape with every number a numeral, and is what the strong-hardness
chain targets. -/

/-- Concrete SEQUENCING instances. -/
abbrev SequencingTy : Ty := .list (.pair .nat (.pair .nat .nat))

/-- Decode a concrete SEQUENCING instance: a plain repackaging. -/
def decodeSequencing (x : SequencingTy.denote) : SequencingInstance := ⟨x⟩

/-- Concrete *unary* SEQUENCING instances. -/
abbrev SequencingUnaryTy : Ty := .list (.pair Ty.unary (.pair Ty.unary Ty.unary))

/-- Decode a concrete unary SEQUENCING instance: every number is read off as a
length. -/
def decodeSequencingUnary (x : SequencingUnaryTy.denote) : SequencingInstance :=
  ⟨x.map fun t ↦ (unaryVal t.1, unaryVal t.2.1, unaryVal t.2.2)⟩

namespace Concrete

/-- MULTIPROCESSOR SCHEDULING on concrete instances. -/
def MULTIPROCESSOR_SCHEDULING : Problem MultiprocessorTy.denote :=
  Hardness.MULTIPROCESSOR_SCHEDULING.comap decodeMultiprocessor

/-- MULTIPROCESSOR SCHEDULING on concrete *unary* instances. -/
def MULTIPROCESSOR_SCHEDULING_UNARY : Problem MultiprocessorUnaryTy.denote :=
  Hardness.MULTIPROCESSOR_SCHEDULING.comap decodeMultiprocessorUnary

/-- SEQUENCING WITH RELEASE TIMES AND DEADLINES on concrete instances. -/
def SEQUENCING : Problem SequencingTy.denote :=
  Hardness.SEQUENCING.comap decodeSequencing

/-- SEQUENCING on concrete *unary* instances — the strong-hardness target. -/
def SEQUENCING_UNARY : Problem SequencingUnaryTy.denote :=
  Hardness.SEQUENCING.comap decodeSequencingUnary

end Concrete

end Cert
end Hardness

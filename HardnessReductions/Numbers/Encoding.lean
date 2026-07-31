import HardnessReductions.Cert.Language
import HardnessReductions.Numbers.SubsetSum
import HardnessReductions.Numbers.Partition
import HardnessReductions.Numbers.Knapsack

/-!
# Concrete encoding of number-problem instances

Concrete SUBSET SUM and PARTITION instances, with decoders, accessor
programs, and the concrete problems.

## Decoding discipline

Decoding must be **total**. In pleasant contrast to graphs
(`Graph/Encoding.lean`), the encodings here are junk-free: *every* pair of a
number list and a target is a SUBSET SUM instance, and *every* number list is
a PARTITION instance, so the decoders are plain repackagings and no
convention for ill-formed inputs is needed. The size-model discipline is
automatic as well: numbers are charged by bit length (`Ty.size`), and the
explicit lists represent every item, duplicates included.
-/

namespace Hardness
namespace Cert

/-- Concrete SUBSET SUM instances: `(nums, target)`. Junk-free: every value
of this type is a meaningful instance. -/
abbrev NumberTargetTy : Ty := .pair (.list .nat) .nat

/-- Decode a concrete SUBSET SUM instance. Total, and junk-free: a plain
repackaging. -/
def decodeNumberTarget (x : NumberTargetTy.denote) : NumberTargetInstance := ⟨x.1, x.2⟩

/-- Concrete PARTITION instances: the explicit list of numbers. Junk-free:
every value of this type is a meaningful instance. -/
abbrev PartitionTy : Ty := .list .nat

/-- Decode a concrete PARTITION instance. Total, and junk-free: a plain
repackaging. -/
def decodePartition (x : PartitionTy.denote) : PartitionInstance := ⟨x⟩

/-- Concrete KNAPSACK instances: `((items, capacity), goal)`, an item being a
`(size, value)` pair. Junk-free, and deliberately so: carrying sizes and values
as *one* list of pairs is what keeps it junk-free, where two parallel lists
would have to agree in length (`Numbers/Knapsack.lean`). -/
abbrev KnapsackTy : Ty := .pair (.pair (.list (.pair .nat .nat)) .nat) .nat

/-- Decode a concrete KNAPSACK instance. Total, and junk-free: a plain
repackaging. -/
def decodeKnapsack (x : KnapsackTy.denote) : KnapsackInstance := ⟨x.1.1, x.1.2, x.2⟩

/-! ### Accessors -/

/-- The numbers of a concrete SUBSET SUM instance. -/
def ntNums : Code NumberTargetTy (.list .nat) := .fst

/-- The target of a concrete SUBSET SUM instance. -/
def ntTarget : Code NumberTargetTy .nat := .snd

/-- The total of the numbers, via the aggregate combinator `Code.listSum`. -/
def ntTotal : Code NumberTargetTy .nat := .comp ntNums .listSum

namespace Concrete

/-- SUBSET SUM on concrete instances. -/
def SUBSET_SUM : Problem NumberTargetTy.denote :=
  Hardness.SUBSET_SUM.comap decodeNumberTarget

/-- PARTITION on concrete instances. -/
def PARTITION : Problem PartitionTy.denote :=
  Hardness.PARTITION.comap decodePartition

/-- KNAPSACK on concrete instances. -/
def KNAPSACK : Problem KnapsackTy.denote :=
  Hardness.KNAPSACK.comap decodeKnapsack

end Concrete

end Cert
end Hardness

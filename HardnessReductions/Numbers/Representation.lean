import HardnessReductions.Numbers.Encoding
import HardnessReductions.Numbers.Partition.FromSubsetSum.Certified
import HardnessReductions.Numbers.Knapsack.FromSubsetSum.Certified

/-!
# Representation: the bundled number problems are their concrete encodings

The `Numbers/` instalment of the representation theorems
(`Graph/Representation.lean` explains the triangle), and the degenerate one:
here the encodings are *bijections*, and both legs are `rfl`.

That is not luck, and it is worth saying why, because it locates where the
other domains' work actually went. A bundled graph, set system or SAT instance
carries an abstract carrier type — `V`, `U`, `x.V` — with a `Fintype` or a
`DecidableEq` and nothing else, so the concrete side has to *name* its elements
by numbers, and the representation theorem is the proof that the naming loses
nothing. A `NumberTargetInstance` has no carrier: it is a list of naturals and a
target, which is already first-order data. Encoding is repackaging.

The honesty that the other domains buy with `Fintype.equivFin` is bought here
by the size model instead — numbers are charged by bit length (`Nat.size`), so
a "trivial" encoding is still not a free lunch, it is just not a *naming*
problem. Hence `decodeNumberTarget_encodeNumberTarget` and its three companions:
the four `rfl`s are the whole content, and stating them is the point.
-/

namespace Hardness
namespace Cert

/-! ## SUBSET SUM -/

/-- Encode a bundled SUBSET SUM instance: repackage the numbers and the
target. -/
def encodeNumberTarget (x : NumberTargetInstance) : NumberTargetTy.denote :=
  (x.nums, x.target)

/-- **The round trip**: decoding the encoding returns the very same instance —
not merely one isomorphic to it, as in every other domain. -/
theorem decodeNumberTarget_encodeNumberTarget (x : NumberTargetInstance) :
    decodeNumberTarget (encodeNumberTarget x) = x := rfl

/-- The other round trip: encoding the decoding returns the very same concrete
instance. The encoding is a bijection, so nothing is lost in either
direction. -/
theorem encodeNumberTarget_decodeNumberTarget (y : NumberTargetTy.denote) :
    encodeNumberTarget (decodeNumberTarget y) = y := rfl

/-- SUBSET SUM is faithfully represented by its concrete encoding. -/
def subsetSumToConcrete : SUBSET_SUM ⟶ᵣ Concrete.SUBSET_SUM :=
  ⟨encodeNumberTarget, fun _ ↦ Iff.rfl⟩

/-- Concrete SUBSET SUM interprets back: definitional. -/
def concreteToSubsetSum : Concrete.SUBSET_SUM ⟶ᵣ SUBSET_SUM :=
  ⟨decodeNumberTarget, fun _ ↦ Iff.rfl⟩

/-! ## PARTITION -/

/-- Encode a bundled PARTITION instance: its list of numbers. -/
def encodePartition (x : PartitionInstance) : PartitionTy.denote := x.nums

/-- **The round trip**: decoding the encoding returns the very same
instance. -/
theorem decodePartition_encodePartition (x : PartitionInstance) :
    decodePartition (encodePartition x) = x := rfl

/-- The other round trip: the encoding is a bijection here too. -/
theorem encodePartition_decodePartition (y : PartitionTy.denote) :
    encodePartition (decodePartition y) = y := rfl

/-- PARTITION is faithfully represented by its concrete encoding. -/
def partitionToConcrete : PARTITION ⟶ᵣ Concrete.PARTITION :=
  ⟨encodePartition, fun _ ↦ Iff.rfl⟩

/-- Concrete PARTITION interprets back: definitional. -/
def concreteToPartition : Concrete.PARTITION ⟶ᵣ PARTITION :=
  ⟨decodePartition, fun _ ↦ Iff.rfl⟩

/-! ## KNAPSACK -/

/-- Encode a bundled KNAPSACK instance: repackage the items and the two
thresholds. Carrying sizes and values as one list of pairs is what keeps this a
repackaging — two parallel lists would have to be zipped, and their length
agreement is exactly the well-formedness condition the instance type was chosen
to avoid. -/
def encodeKnapsack (x : KnapsackInstance) : KnapsackTy.denote :=
  ((x.items, x.capacity), x.goal)

/-- **The round trip**: decoding the encoding returns the very same
instance. -/
theorem decodeKnapsack_encodeKnapsack (x : KnapsackInstance) :
    decodeKnapsack (encodeKnapsack x) = x := rfl

/-- The other round trip: the encoding is a bijection here too. -/
theorem encodeKnapsack_decodeKnapsack (y : KnapsackTy.denote) :
    encodeKnapsack (decodeKnapsack y) = y := rfl

/-- KNAPSACK is faithfully represented by its concrete encoding. -/
def knapsackToConcrete : KNAPSACK ⟶ᵣ Concrete.KNAPSACK :=
  ⟨encodeKnapsack, fun _ ↦ Iff.rfl⟩

/-- Concrete KNAPSACK interprets back: definitional. -/
def concreteToKnapsack : Concrete.KNAPSACK ⟶ᵣ KNAPSACK :=
  ⟨decodeKnapsack, fun _ ↦ Iff.rfl⟩

/-! ## The loop, closed -/

/-- The abstract SUBSET SUM → PARTITION reduction, recovered from the certified
padding program. -/
example : SUBSET_SUM ⟶ᵣ PARTITION :=
  subsetSumToConcrete.comp
    (subsetSumToPartitionCertified.toReduction.comp concreteToPartition)

/-- The abstract SUBSET SUM → KNAPSACK reduction, recovered from the certified
duplication program. -/
example : SUBSET_SUM ⟶ᵣ KNAPSACK :=
  subsetSumToConcrete.comp
    (ssToKnapsackCertified.toReduction.comp concreteToKnapsack)

end Cert
end Hardness

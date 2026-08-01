import Mathlib.Data.Fintype.Card
import HardnessReductions.Core

/-!
# Set systems

The shared instance type of the `Sets/` domain's covering problems. A *set
system* is a finite ground set `U`, an explicit **list** of subsets of `U`, and
a numeric threshold `k` — exactly Garey–Johnson's "collection `C` of subsets of
a set `S`, positive integer `K`".

Three catalog entries ask three different questions about it:

* SET COVER (`SetCover.lean`) — are there `≤ k` sets whose union is `U`?
* HITTING SET (`HittingSet.lean`) — are there `≤ k` *elements* meeting every
  set? This is SET COVER's dual: the two statements are each other's with the
  roles of positions and elements exchanged.
* SET PACKING (`SetPacking.lean`) — are there `≥ k` pairwise *disjoint* sets?

A fourth, SET SPLITTING (`SetSplitting.lean`), asks whether `U` splits in two
with no set of the family inside one part — a question Garey–Johnson give no
bound `K`, so its instance is a set system *minus* the threshold. That is a
second instance type, `SetFamilyInstance`, and not this one with a field left
unread: an abstract instance carries no data its problem never reads.
Sharing happens one level down, at the encoding — `SetSystemTy` serves both,
its threshold coordinate junk for the thresholdless question, which is what
the round-trip theorem says. `forgetThreshold` and `withThreshold` below cross
between the two, exactly as `Graph/Defs.lean` crosses between
`GraphThresholdInstance` and `GraphInstance`.

The family is a list rather than a `Finset (Finset U)` so that duplicate sets
are distinct items — positions in the list name the available sets, matching
the size-model discipline of explicit representations. (EXACT COVER BY 3-SETS
is deliberately *not* of this shape: its family is a genuine finite set of
sets, because its question is about an exact partition rather than a count.)
-/

namespace Hardness

/-- An instance of a set-system problem: a finite ground set `U` with decidable
equality, an explicit list of subsets of `U`, and a numeric threshold `k`. -/
structure SetSystemInstance : Type 1 where
  /-- The ground set. -/
  U : Type
  [fintypeU : Fintype U]
  [decEqU : DecidableEq U]
  /-- The family of available sets, as an explicit list; positions in the list
  name the items, so duplicate sets are distinct items. -/
  family : List (Finset U)
  /-- The threshold. -/
  k : ℕ

attribute [instance] SetSystemInstance.fintypeU SetSystemInstance.decEqU

/-- An instance of a set-system problem posed with **no threshold**: a finite
ground set with decidable equality and an explicit list of subsets. The
instance type of `SET_SPLITTING`. -/
structure SetFamilyInstance : Type 1 where
  /-- The ground set. -/
  U : Type
  [fintypeU : Fintype U]
  [decEqU : DecidableEq U]
  /-- The family of available sets, as an explicit list; positions in the list
  name the items, so duplicate sets are distinct items. -/
  family : List (Finset U)

attribute [instance] SetFamilyInstance.fintypeU SetFamilyInstance.decEqU

/-- Forget the threshold. -/
def SetSystemInstance.forgetThreshold (x : SetSystemInstance) : SetFamilyInstance where
  U := x.U
  family := x.family

/-- Supply a threshold. Used to encode a thresholdless instance through the
set-system encoding; the value is junk, and the round-trip theorem is what
says so. -/
def SetFamilyInstance.withThreshold (x : SetFamilyInstance) (k : ℕ) :
    SetSystemInstance where
  U := x.U
  family := x.family
  k := k

/-- Quantification over the positions of a list versus over its members. All
three questions above index the family by position (`Fin family.length`), which
is what the size model demands, but the constructions that build a family are
naturally described member-by-member; this is the translation. -/
theorem forall_getElem_iff_forall_mem {α : Type*} (l : List α) (p : α → Prop) :
    (∀ i : Fin l.length, p (l[i.1]'i.isLt)) ↔ ∀ a ∈ l, p a := by
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact h ⟨i, hi⟩
  · exact fun h i ↦ h _ (List.getElem_mem i.isLt)

end Hardness

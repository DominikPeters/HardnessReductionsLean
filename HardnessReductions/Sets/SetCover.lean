import Mathlib.Data.Fintype.Card
import HardnessReductions.Core

/-!
# Set cover

An instance of SET COVER is a finite ground set together with an explicit
*list* of subsets and a numeric threshold `k`. The family is a list rather
than a finite set of sets so that duplicate sets are distinct items —
positions in the list name the available sets, matching the size-model
discipline of explicit representations.

A yes-instance is one where the sets at some `≤ k` positions jointly cover
the whole ground set; instances whose family does not cover the ground set
at all are simply no-instances.

Hardness proof (in `SetCover/`): from VERTEX COVER (`FromVertexCover.lean`,
covering the edges by vertex stars; certified in
`FromVertexCover/Certified.lean`, where correctness is proved directly on the
concrete encoding rather than transported). The concrete encoding of SET
COVER instances lives in `SetCover/Encoding.lean`.
-/

namespace Hardness

/-- An instance of a set-cover problem: a finite ground set `U` with decidable
equality, an explicit list of subsets of `U`, and a numeric threshold `k`. -/
structure SetCoverInstance : Type 1 where
  /-- The ground set. -/
  U : Type
  [fintypeU : Fintype U]
  [decEqU : DecidableEq U]
  /-- The family of available sets, as an explicit list; positions in the list
  name the items, so duplicate sets are distinct items. -/
  family : List (Finset U)
  /-- The threshold. -/
  k : ℕ

attribute [instance] SetCoverInstance.fintypeU SetCoverInstance.decEqU

/-- SET COVER: is there a selection of at most `k` positions of the family
list whose sets jointly cover all of `U`? -/
def SET_COVER : Problem SetCoverInstance :=
  fun x ↦ ∃ s : Finset (Fin x.family.length),
    (∀ u : x.U, ∃ i ∈ s, u ∈ x.family[i.1]'i.isLt) ∧ s.card ≤ x.k

end Hardness

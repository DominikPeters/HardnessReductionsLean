import HardnessReductions.Sets.Defs

/-!
# SET COVER

Given a set system (`Sets/Defs.lean`), do the sets at some `≤ k` positions of
the family jointly cover the whole ground set? Instances whose family does not
cover the ground set at all are simply no-instances.

Hardness proof (in `SetCover/`): from VERTEX COVER (`FromVertexCover.lean`,
covering the edges by vertex stars; certified in
`FromVertexCover/Certified.lean`, where correctness is proved directly on the
concrete encoding rather than transported). The concrete encoding of set
systems lives in `Sets/Encoding.lean`.

The dual problem — cover the *sets* by elements rather than the elements by
sets — is HITTING SET (`Sets/HittingSet.lean`), stated over the same instance
type.
-/

namespace Hardness

/-- SET COVER: is there a selection of at most `k` positions of the family
list whose sets jointly cover all of `U`? -/
def SET_COVER : Problem SetSystemInstance :=
  fun x ↦ ∃ s : Finset (Fin x.family.length),
    (∀ u : x.U, ∃ i ∈ s, u ∈ x.family[i.1]'i.isLt) ∧ s.card ≤ x.k

end Hardness

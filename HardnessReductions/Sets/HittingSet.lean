import HardnessReductions.Sets.Defs

/-!
# HITTING SET

Given a set system (`Sets/Defs.lean`), are there `≤ k` ground *elements*
meeting every set of the family?

This is SET COVER's dual, and deliberately stated so that the duality is
visible on the page: the two definitions are literally each other's with the
roles of positions and elements exchanged.

```
SET COVER    ∃ s : Finset (Fin family.length),
               (∀ u : U,                 ∃ i ∈ s, u ∈ family[i]) ∧ s.card ≤ k
HITTING SET  ∃ s : Finset U,
               (∀ i : Fin family.length, ∃ u ∈ s, u ∈ family[i]) ∧ s.card ≤ k
```

(The duality is an involution on *instances* — swap elements for sets and
membership for its converse — not a reduction; each direction of the pairing
still has to be certified, and only the hardness of each is proved here.)

Hardness proof (in `HittingSet/`): from VERTEX COVER (`FromVertexCover.lean`,
the ground set is the vertices and the family is the edges; certified in
`FromVertexCover/Certified.lean`).
-/

namespace Hardness

/-- HITTING SET: is there a set of at most `k` ground elements meeting every
set of the family? -/
def HITTING_SET : Problem SetSystemInstance :=
  fun x ↦ ∃ s : Finset x.U,
    (∀ i : Fin x.family.length, ∃ u ∈ s, u ∈ x.family[i.1]'i.isLt) ∧ s.card ≤ x.k

end Hardness

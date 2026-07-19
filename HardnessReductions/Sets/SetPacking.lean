import HardnessReductions.Sets.Defs

/-!
# SET PACKING

Given a set system (`Sets/Defs.lean`), are there `≥ k` positions of the family
whose sets are pairwise disjoint?

Note the threshold's direction: SET PACKING is a maximization question
(`k ≤ s.card`), like CLIQUE and INDEPENDENT SET, whereas SET COVER and HITTING
SET are minimization questions (`s.card ≤ k`). That is not a stylistic choice —
it is why the hardness proof comes from INDEPENDENT SET rather than from either
of the other two set-system problems.

Disjointness is required of *distinct positions*, not of distinct sets: the
family is a list, so a set occurring twice occupies two positions, and those
two positions form a packing exactly when the set is empty. This is the
size-model discipline of explicit representations, and it is the honest reading
of Garey–Johnson's "`C` contains at least `K` mutually disjoint sets".

Hardness proofs (in `SetPacking/`): from INDEPENDENT SET
(`FromIndepSet.lean`, the vertex-star system; certified in
`FromIndepSet/Certified.lean`) and from CLIQUE (`FromClique.lean`, by
composition with complementation — this composite is Karp's original
reduction, whose sets are the stars of the *complement* graph; certified in
`FromClique/Certified.lean`).
-/

namespace Hardness

/-- SET PACKING: are there at least `k` positions of the family list whose sets
are pairwise disjoint? -/
def SET_PACKING : Problem SetSystemInstance :=
  fun x ↦ ∃ s : Finset (Fin x.family.length),
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (x.family[i.1]'i.isLt) (x.family[j.1]'j.isLt)) ∧ x.k ≤ s.card

end Hardness

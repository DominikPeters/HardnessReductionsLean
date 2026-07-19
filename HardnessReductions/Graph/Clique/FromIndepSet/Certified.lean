import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.Clique.FromIndepSet
import HardnessReductions.Graph.IndepSet.FromClique

/-!
# Independent Set ↔ Clique, certified

The two complement-graph reductions as programs of the builder language.
Complementation is an involution on decoded graphs, so a *single* program
certifies both directions:
`isToCliqueCertified : Concrete.INDEPENDENT_SET → Concrete.CLIQUE` and
`cliqueToIsCertified : Concrete.CLIQUE → Concrete.INDEPENDENT_SET`.

That program is `complementCode`, in the shared graph-encoding toolkit
(`Graph/Encoding.lean`) rather than here: CLIQUE COVER reads it too, and a
gadget two reductions read in different ways is not annex material. What is
left here is the correctness of the two directions, which is mathlib's
`isClique_compl` / `isIndepSet_compl` — exactly as the abstract reductions
argue (`Graph/Clique/FromIndepSet.lean`, `Graph/IndepSet/FromClique.lean`) —
through the decoding lemma `decodeGraph_complementCode_G`.
-/

namespace Hardness
namespace Cert

open SimpleGraph

/-! ## The certified reductions -/

/-- **The bridged reduction, one direction**: the program `complementCode` is
a correct INDEPENDENT SET → CLIQUE reduction on concrete instances. Polynomial
cost and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness is mathlib's
`isClique_compl` through the decoding lemma `decodeGraph_complementCode_G`. -/
def isToCliqueCertified :
    CertifiedReduction Concrete.INDEPENDENT_SET Concrete.CLIQUE where
  code := complementCode
  correct := by
    intro x
    change (∃ s : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsIndepSet ↑s ∧ x.2.2 ≤ s.card) ↔
      ∃ s : Finset (decodeGraph (complementCode.eval x)).V,
        (decodeGraph (complementCode.eval x)).G.IsClique ↑s ∧ x.2.2 ≤ s.card
    rw [decodeGraph_complementCode_G x]
    exact exists_indepSet_iff_exists_clique_compl (decodeGraph x).G x.2.2

/-- **The bridged reduction, other direction**: the *same* program
`complementCode` is a correct CLIQUE → INDEPENDENT SET reduction on concrete
instances, by `isIndepSet_compl` through the same decoding lemma. -/
def cliqueToIsCertified :
    CertifiedReduction Concrete.CLIQUE Concrete.INDEPENDENT_SET where
  code := complementCode
  correct := by
    intro x
    change (∃ s : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsClique ↑s ∧ x.2.2 ≤ s.card) ↔
      ∃ s : Finset (decodeGraph (complementCode.eval x)).V,
        (decodeGraph (complementCode.eval x)).G.IsIndepSet ↑s ∧ x.2.2 ≤ s.card
    rw [decodeGraph_complementCode_G x]
    exact exists_clique_iff_exists_indepSet_compl (decodeGraph x).G x.2.2

/-- Sanity check: the certified reductions project to plain reductions. -/
example : Concrete.INDEPENDENT_SET ⟶ᵣ Concrete.CLIQUE :=
  isToCliqueCertified.toReduction

/-- Sanity check, the other direction. -/
example : Concrete.CLIQUE ⟶ᵣ Concrete.INDEPENDENT_SET :=
  cliqueToIsCertified.toReduction

end Cert
end Hardness

import HardnessReductions.Logic.Representation
import HardnessReductions.Ordering.Encoding
import HardnessReductions.Ordering.Betweenness.FromNae3Sat.Adequacy

/-!
# Representation: the bundled ordering problem is its concrete encoding

The `Ordering/` instalment of the representation theorems
(`Graph/Representation.lean` explains the triangle and why the decode
direction is definitional). The domain has one instance type and one encoding:
`encodeTripleSystem` numbers the elements with `Fintype.equivFin` and rebuilds
each triple as a triple of indices, as `encodeGraph` numbers vertices; it is
noncomputable for the same reason, and cost is charged on the concrete side
only.

The encoding is onto: every triple of elements is expressible as a triple of
indices, so nothing is dropped and the round trip is an equivalence of
membership. The arrangement itself is indexed by the *positions*, so the
transport is the entry's `exists_btw_iff_of_equiv`, which carries the witness
across `finCongr` on the element counts.
-/

namespace Hardness
namespace Cert

/-- Encode a bundled triple system: number the elements by `Fintype.equivFin`
and list each triple as the triple of its elements' numbers. Element labels are
irrelevant under the decoding — only the length of the element list matters —
so the list is a run of zeros. -/
noncomputable def encodeTripleSystem (I : TripleSystemInstance) : TripleSystemTy.denote :=
  (List.replicate (Fintype.card I.A) 0,
    I.triples.map fun t ↦
      ((Fintype.equivFin I.A t.1 : ℕ),
        ((Fintype.equivFin I.A t.2.1 : ℕ), (Fintype.equivFin I.A t.2.2 : ℕ))))

theorem length_encodeTripleSystem_elems (I : TripleSystemInstance) :
    (encodeTripleSystem I).1.length = Fintype.card I.A := by
  simp [encodeTripleSystem]

/-- The element bijection underlying the encoding. -/
noncomputable def tripleSystemEquiv (I : TripleSystemInstance) :
    I.A ≃ Fin (encodeTripleSystem I).1.length :=
  (Fintype.equivFin I.A).trans (finCongr (length_encodeTripleSystem_elems I).symm)

@[simp] theorem tripleSystemEquiv_val (I : TripleSystemInstance) (u : I.A) :
    (tripleSystemEquiv I u : ℕ) = (Fintype.equivFin I.A u : ℕ) := rfl

/-- **The round trip**: a triple is prescribed exactly when the triple of its
elements' numbers is prescribed in the decoded encoding. -/
theorem mem_encodeTripleSystem_triples (I : TripleSystemInstance) (t : I.A × I.A × I.A) :
    t ∈ I.triples ↔
      (tripleSystemEquiv I t.1, tripleSystemEquiv I t.2.1, tripleSystemEquiv I t.2.2)
        ∈ (decodeTripleSystem (encodeTripleSystem I)).triples := by
  rw [mem_decodeTripleSystem_triples]
  have hlist : (encodeTripleSystem I).2 = I.triples.map fun s ↦
      ((Fintype.equivFin I.A s.1 : ℕ),
        ((Fintype.equivFin I.A s.2.1 : ℕ), (Fintype.equivFin I.A s.2.2 : ℕ))) := rfl
  rw [hlist, List.mem_map]
  constructor
  · exact fun h ↦ ⟨t, h, rfl⟩
  · rintro ⟨⟨a, b, c⟩, hs, hst⟩
    simp only [Prod.mk.injEq] at hst
    obtain ⟨h1, h2, h3⟩ := hst
    obtain rfl : a = t.1 := (Fintype.equivFin I.A).injective (Fin.val_injective h1)
    obtain rfl : b = t.2.1 := (Fintype.equivFin I.A).injective (Fin.val_injective h2)
    obtain rfl : c = t.2.2 := (Fintype.equivFin I.A).injective (Fin.val_injective h3)
    exact hs

/-- BETWEENNESS is faithfully represented by its concrete encoding. -/
noncomputable def betweennessToConcrete : BETWEENNESS ⟶ᵣ Concrete.BETWEENNESS :=
  ⟨encodeTripleSystem, fun I ↦
    exists_btw_iff_of_equiv (tripleSystemEquiv I) (mem_encodeTripleSystem_triples I)⟩

/-- Concrete BETWEENNESS interprets back: definitional. -/
def concreteToBetweenness : Concrete.BETWEENNESS ⟶ᵣ BETWEENNESS :=
  ⟨decodeTripleSystem, fun _ ↦ Iff.rfl⟩

/-- The abstract NAE3SAT → BETWEENNESS reduction, recovered from the certified
program by composing the logic domain's representation with this domain's —
the claim the layer exists to support. -/
noncomputable example : NAE_SAT3 ⟶ᵣ BETWEENNESS :=
  nae3SatToConcrete.comp
    (nae3SatToBetweennessCertified.toReduction.comp concreteToBetweenness)

end Cert
end Hardness

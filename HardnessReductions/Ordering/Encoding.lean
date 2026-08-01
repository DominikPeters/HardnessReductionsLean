import HardnessReductions.Cert.Bridge
import HardnessReductions.Ordering.Betweenness

/-!
# Concrete encoding of triple systems

A concrete triple system is `(elements, triples)` with an explicit element list
(the size-model discipline: an element in no triple still has to be arranged,
and still counts).

## Decoding discipline

Decoding must be **total**:

* the elements are the *positions* of `elements` (`Fin elements.length`); the
  entries are ignored labels, exactly as vertices are the positions of a
  graph's vertex list;
* a triple is a triple of element indices; one naming a position that does not
  exist names nothing and is dropped, as an out-of-range index in a family
  entry contributes nothing to that set.

Dropping such a triple only *weakens* the demand on an arrangement, which is
the same reading a graph decoder gives an edge with an out-of-range endpoint.
A program is free to emit triples with repeated indices — those are legitimate
instances, refused by every arrangement (`not_btw_self`), and a gadget uses
them to reject an ill-formed input without a branch.
-/

namespace Hardness
namespace Cert

/-- The concrete triple: three element indices. -/
abbrev OrderedTripleTy : Ty := .pair .nat (.pair .nat .nat)

/-- Concrete triple systems: `(elements, triples)`. -/
abbrev TripleSystemTy : Ty := .pair (.list .nat) (.list OrderedTripleTy)

/-- Decode a concrete triple system. The elements are the positions of the
element list; a triple all of whose indices are positions decodes to the triple
of those positions, and any other triple is dropped. Total. -/
def decodeTripleSystem (x : TripleSystemTy.denote) : TripleSystemInstance where
  A := Fin x.1.length
  triples := x.2.filterMap fun t ↦
    if h : t.1 < x.1.length ∧ t.2.1 < x.1.length ∧ t.2.2 < x.1.length then
      some (⟨t.1, h.1⟩, ⟨t.2.1, h.2.1⟩, ⟨t.2.2, h.2.2⟩)
    else none

/-- **Membership in the decoded triples**: a triple of positions is prescribed
exactly when the triple of their indices occurs in the raw list. The indices of
positions are in range by construction, so nothing is lost in either
direction. -/
theorem mem_decodeTripleSystem_triples (x : TripleSystemTy.denote)
    (t : Fin x.1.length × Fin x.1.length × Fin x.1.length) :
    t ∈ (decodeTripleSystem x).triples ↔
      ((t.1 : ℕ), ((t.2.1 : ℕ), (t.2.2 : ℕ))) ∈ x.2 := by
  constructor
  · intro h
    obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp h
    by_cases hc : a.1 < x.1.length ∧ a.2.1 < x.1.length ∧ a.2.2 < x.1.length
    · rw [dif_pos hc] at hfa
      have heq := Option.some_inj.mp hfa
      have e1 : (t.1 : ℕ) = a.1 := by rw [← heq]
      have e2 : (t.2.1 : ℕ) = a.2.1 := by rw [← heq]
      have e3 : (t.2.2 : ℕ) = a.2.2 := by rw [← heq]
      rw [e1, e2, e3]
      simpa using ha
    · rw [dif_neg hc] at hfa
      exact absurd hfa (by simp)
  · intro h
    refine List.mem_filterMap.mpr ⟨((t.1 : ℕ), ((t.2.1 : ℕ), (t.2.2 : ℕ))), h, ?_⟩
    rw [dif_pos ⟨t.1.isLt, t.2.1.isLt, t.2.2.isLt⟩]

namespace Concrete

/-- BETWEENNESS on concrete triple systems. -/
def BETWEENNESS : Problem TripleSystemTy.denote :=
  Hardness.BETWEENNESS.comap decodeTripleSystem

/-- Unfolding of `Concrete.BETWEENNESS`, with the elements spelled as the
positions of the element list. Definitional, but worth naming: an adequacy
proof that reaches this form by `change` re-elaborates the decoder against a
*program's output* instead of an instance variable. -/
theorem betweenness_iff (y : TripleSystemTy.denote) :
    BETWEENNESS y ↔
      ∃ f : Fin y.1.length → Fin (Fintype.card (Fin y.1.length)),
        Function.Injective f ∧ ∀ t ∈ (decodeTripleSystem y).triples, Btw f t := Iff.rfl

end Concrete

end Cert
end Hardness

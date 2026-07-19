import HardnessReductions.Cert.Language
import HardnessReductions.Sets.ExactCover3

/-!
# Concrete encoding of exact-cover-by-3-sets instances

A concrete X3C instance is `(elements, sets)`: an explicit ground-element list
and a list of *index triples*, each naming one available set.

## Decoding discipline

Decoding must be **total**:

* the ground elements are the *positions* of `elements`; the entries are
  ignored labels, exactly as vertices are the positions of a graph's vertex
  list. Elements lying in no available set are thereby representable, which the
  size model demands and the problem needs — an uncoverable element is what
  makes a no-instance;
* an available set is named by three element indices. Out-of-range indices name
  no element and simply contribute nothing (the intersection with `univ` drops
  them), so no well-formedness predicate is needed; a repeated or out-of-range
  index just yields a set of fewer than three elements, which the problem's
  `card = 3` condition then makes unusable;
* duplicate index triples collapse, as they must: the decoded family is a
  `Finset (Finset _)`, matching Garey–Johnson's collection of subsets.

The triple type coincides with 3-DIMENSIONAL MATCHING's `TripleTy`, but the
reading is different and deliberately so: there the three indices name elements
of three *different* coordinate sets and their order is meaningful, here they
name three elements of one ground set and the presentation is read as a set.
-/

namespace Hardness
namespace Cert

/-- The concrete 3-set type: three element indices, read unordered. -/
abbrev Set3Ty : Ty := .pair .nat (.pair .nat .nat)

/-- Concrete X3C instances: `(elements, sets)` — a ground-element list whose
*positions* are the ground elements, and a list of index triples. -/
abbrev ExactCover3Ty : Ty := .pair (.list .nat) (.list Set3Ty)

/-- The set named by an index triple: the positions whose index is one of the
three. Out-of-range indices name nothing. -/
def decodeSet3 {n : ℕ} (t : ℕ × ℕ × ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun z ↦ (z : ℕ) = t.1 ∨ (z : ℕ) = t.2.1 ∨ (z : ℕ) = t.2.2

/-- Membership in the set named by an index triple. -/
theorem mem_decodeSet3 {n : ℕ} (t : ℕ × ℕ × ℕ) (z : Fin n) :
    z ∈ (decodeSet3 t : Finset (Fin n)) ↔
      (z : ℕ) = t.1 ∨ (z : ℕ) = t.2.1 ∨ (z : ℕ) = t.2.2 :=
  -- term mode: `simp` skips the `DecidablePred` instance argument
  Finset.mem_filter_univ z

/-- Decode a concrete X3C instance. The ground set is the positions of the
element list; the available sets are the sets named by the index triples. -/
def decodeExactCover3 (x : ExactCover3Ty.denote) : ExactCover3Instance where
  Z := Fin x.1.length
  sets := (x.2.map decodeSet3).toFinset

/-- Membership in the decoded family: the available sets are exactly those
named by an index triple of the list. -/
theorem mem_decodeExactCover3_sets (x : ExactCover3Ty.denote)
    (S : Finset (Fin x.1.length)) :
    S ∈ (decodeExactCover3 x).sets ↔ ∃ t ∈ x.2, decodeSet3 t = S := by
  change S ∈ (x.2.map decodeSet3).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_map]

namespace Concrete

/-- EXACT COVER BY 3-SETS on concrete instances. -/
def EXACT_COVER_3 : Problem ExactCover3Ty.denote :=
  Hardness.EXACT_COVER_3.comap decodeExactCover3

end Concrete

end Cert
end Hardness

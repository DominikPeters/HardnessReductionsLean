import HardnessReductions.Cert.Language
import HardnessReductions.Sets.SetCover

/-!
# Concrete encoding of set-cover instances

A concrete SET COVER instance is `(elements, (family, k))` with an explicit
ground-element list (the size-model discipline: uncovered elements count).

## Decoding discipline

Decoding must be **total**:

* the ground elements are the *positions* of `elements`
  (`Fin elements.length`); the entries are ignored labels, exactly as
  vertices are the positions of a graph's vertex list;
* the family is a list of lists of element indices; an out-of-range index in
  a family entry names no element and so contributes nothing to that set;
* `k` is the threshold.

No well-formedness predicate is needed anywhere.
-/

namespace Hardness
namespace Cert

/-- Concrete SET COVER instances: `(elements, (family, k))`. The ground
elements are the positions of the element list; the family is a list of lists
of element indices; `k` is the threshold. -/
def SetCoverTy : Ty := .pair (.list .nat) (.pair (.list (.list .nat)) .nat)

/-- Decode a concrete SET COVER instance `(elements, (family, k))`. The ground
set is `Fin elements.length` (entries are mere labels; the list supplies the
domain size); a family entry `ixs` decodes to the set of positions whose index
occurs in `ixs` (out-of-range indices are dropped by the intersection with
`univ`); `k` is the threshold. Total. -/
def decodeSetCover (x : SetCoverTy.denote) : SetCoverInstance where
  U := Fin x.1.length
  family := x.2.1.map fun ixs ↦ Finset.univ.filter fun i ↦ (i : ℕ) ∈ ixs
  k := x.2.2

/-- Membership in a decoded family set, stated with an abstract bound so that
no `Ty.denote` unfolding is needed: a position belongs to the decoding of an
index list exactly when its index occurs in the list. -/
theorem mem_univ_filter_mem_list {N : ℕ} (ixs : List ℕ) (u : Fin N) :
    u ∈ (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ∈ ixs) ↔ (u : ℕ) ∈ ixs := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

namespace Concrete

/-- SET COVER on concrete instances. -/
def SET_COVER : Problem SetCoverTy.denote :=
  Hardness.SET_COVER.comap decodeSetCover

end Concrete

end Cert
end Hardness

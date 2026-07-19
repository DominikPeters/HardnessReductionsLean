import HardnessReductions.Cert.Language
import HardnessReductions.Sets.HittingSet
import HardnessReductions.Sets.SetCover
import HardnessReductions.Sets.SetPacking

/-!
# Concrete encoding of set systems

A concrete set system is `(elements, (family, k))` with an explicit
ground-element list (the size-model discipline: elements in no set, or in no
*chosen* set, count).

## Decoding discipline

Decoding must be **total**:

* the ground elements are the *positions* of `elements`
  (`Fin elements.length`); the entries are ignored labels, exactly as
  vertices are the positions of a graph's vertex list;
* the family is a list of lists of element indices; an out-of-range index in
  a family entry names no element and so contributes nothing to that set;
* `k` is the threshold.

No well-formedness predicate is needed anywhere.

One encoding serves every question asked of a set system — SET COVER, HITTING
SET, SET PACKING — because they share an instance type (`Sets/Defs.lean`).
-/

namespace Hardness
namespace Cert

/-- Concrete set-system instances: `(elements, (family, k))`. The ground
elements are the positions of the element list; the family is a list of lists
of element indices; `k` is the threshold. -/
abbrev SetSystemTy : Ty := .pair (.list .nat) (.pair (.list (.list .nat)) .nat)

/-- Decode a concrete set system `(elements, (family, k))`. The ground set is
`Fin elements.length` (entries are mere labels; the list supplies the domain
size); a family entry `ixs` decodes to the set of positions whose index occurs
in `ixs` (out-of-range indices are dropped by the intersection with `univ`);
`k` is the threshold. Total. -/
def decodeSetSystem (x : SetSystemTy.denote) : SetSystemInstance where
  U := Fin x.1.length
  family := x.2.1.map fun ixs ↦ Finset.univ.filter fun i ↦ (i : ℕ) ∈ ixs
  k := x.2.2

/-- Membership in a decoded family set, stated with an abstract bound so that
no `Ty.denote` unfolding is needed: a position belongs to the decoding of an
index list exactly when its index occurs in the list. -/
theorem mem_univ_filter_mem_list {N : ℕ} (ixs : List ℕ) (u : Fin N) :
    u ∈ (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ∈ ixs) ↔ (u : ℕ) ∈ ixs := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The decoded family has one set per family entry. -/
theorem decodeSetSystem_family_length (x : SetSystemTy.denote) :
    (decodeSetSystem x).family.length = x.2.1.length :=
  List.length_map _

/-- The decoded family set at a position, in terms of the raw index list. -/
theorem decodeSetSystem_family_getElem (x : SetSystemTy.denote) (i : ℕ)
    (hi : i < (decodeSetSystem x).family.length) :
    (decodeSetSystem x).family[i] =
      (Finset.univ.filter fun j : Fin x.1.length ↦
        (j : ℕ) ∈ x.2.1[i]'(decodeSetSystem_family_length x ▸ hi)) :=
  List.getElem_map _

namespace Concrete

/-- SET COVER on concrete set systems. -/
def SET_COVER : Problem SetSystemTy.denote :=
  Hardness.SET_COVER.comap decodeSetSystem

/-- HITTING SET on concrete set systems. -/
def HITTING_SET : Problem SetSystemTy.denote :=
  Hardness.HITTING_SET.comap decodeSetSystem

/-- SET PACKING on concrete set systems. -/
def SET_PACKING : Problem SetSystemTy.denote :=
  Hardness.SET_PACKING.comap decodeSetSystem

end Concrete

end Cert
end Hardness

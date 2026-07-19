import HardnessReductions.Cert.Language
import HardnessReductions.Sets.Matching3D

/-!
# Concrete encoding of 3-dimensional matching instances

A concrete 3DM instance is `(ws, (xs, (ys, ts)))`: three explicit element
lists and a list of triples of element *indices*.

## Decoding discipline

Decoding must be **total**:

* the elements of each coordinate are the *positions* of its list
  (`Fin ws.length` and so on); the entries are ignored labels, exactly as
  vertices are the positions of a graph's vertex list. Elements lying in no
  triple are thereby representable, which the size model demands and the
  problem needs: an unmatchable element is what makes a no-instance;
* a triple is a triple of indices. One with an out-of-range index names no
  triple of the decoded instance and simply contributes nothing — the
  intersection with `univ` drops it, so no well-formedness predicate is
  needed;
* duplicate triples collapse, as they must: the decoded triples are a
  `Finset`, matching Garey–Johnson's `M ⊆ W × X × Y`.

## Index arithmetic

The element types of a gadget are products and sums of index ranges
(`Ext`, `Slot` in `Matching3D/FromSat.lean`), while a concrete instance can
only name elements by positions. The passage is a mixed-radix numbering, and
`mulAdd_inj` is the one arithmetic fact its injectivity ever needs.
-/

namespace Hardness
namespace Cert

/-- The concrete triple type: a triple of element indices. -/
abbrev TripleTy : Ty := .pair .nat (.pair .nat .nat)

/-- Concrete 3DM instances: `(ws, (xs, (ys, ts)))` — three element lists whose
*positions* are the elements of the three coordinates, and a list of index
triples. -/
abbrev Matching3DTy : Ty :=
  .pair (.list .nat) (.pair (.list .nat) (.pair (.list .nat) (.list TripleTy)))

/-- Decode a concrete 3DM instance. Each coordinate's element set is the
positions of its list; the available triples are the index triples that occur
in the triple list (out-of-range ones name nothing and are dropped). Total. -/
def decodeMatching3D (x : Matching3DTy.denote) : Matching3DInstance where
  W := Fin x.1.length
  X := Fin x.2.1.length
  Y := Fin x.2.2.1.length
  triples := Finset.univ.filter fun t ↦ ((t.1 : ℕ), (t.2.1 : ℕ), (t.2.2 : ℕ)) ∈ x.2.2.2

/-- Membership in the decoded triple set: a triple of positions is available
exactly when its index triple occurs in the concrete triple list. -/
theorem mem_decodeMatching3D_triples (x : Matching3DTy.denote)
    (t : Fin x.1.length × Fin x.2.1.length × Fin x.2.2.1.length) :
    t ∈ (decodeMatching3D x).triples ↔
      ((t.1 : ℕ), (t.2.1 : ℕ), (t.2.2 : ℕ)) ∈ x.2.2.2 :=
  -- term mode: the decoded field's `DecidablePred` instance is not reachable
  -- by `simp`, which skips instance arguments
  Finset.mem_filter_univ t

/-- **Mixed-radix injectivity**: a two-digit numeral in base `m` determines its
digits. This is what makes a positional numbering of a product-shaped element
type faithful. -/
theorem mulAdd_inj {m i₁ j₁ i₂ j₂ : ℕ} (h₁ : j₁ < m) (h₂ : j₂ < m)
    (h : m * i₁ + j₁ = m * i₂ + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) h₁
  have e₁ : (m * i₁ + j₁) / m = i₁ := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt h₁, Nat.add_zero]
  have e₂ : (m * i₂ + j₂) / m = i₂ := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt h₂, Nat.add_zero]
  have hi : i₁ = i₂ := by rw [← e₁, ← e₂, h]
  subst hi
  exact ⟨rfl, by omega⟩

namespace Concrete

/-- 3-DIMENSIONAL MATCHING on concrete instances. -/
def MATCHING_3D : Problem Matching3DTy.denote :=
  Hardness.MATCHING_3D.comap decodeMatching3D

end Concrete

end Cert
end Hardness

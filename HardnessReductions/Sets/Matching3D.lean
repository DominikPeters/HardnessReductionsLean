import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import HardnessReductions.Core

/-!
# 3-dimensional matching

An instance of 3-DIMENSIONAL MATCHING is three finite element sets `W`, `X`,
`Y` together with a set of triples `M ⊆ W × X × Y`. A yes-instance is one
where some subset `M' ⊆ M` is a *matching*: every element of every coordinate
is used by exactly one triple of `M'`.

Two deliberate choices in the formulation:

* The triples are a `Finset`, not a list. In SET COVER positions name the
  items because the threshold *counts* them; here duplicates are meaningless
  (two identical triples agree in every coordinate, so no matching contains
  both), and Garey–Johnson's `M ⊆ W × X × Y` is genuinely a set.
* Garey–Johnson require `|W| = |X| = |Y| = q` and ask for a matching of size
  `q`. Demanding instead that the matching cover all three coordinates
  *exactly* says the same thing without a well-formedness promise: an
  instance with `|W| ≠ |X|` admits no exact cover and is simply a
  no-instance. This is the `Problem.restrict`-free discipline of the library
  applied to a cardinality side condition.

Hardness proof (in `Matching3D/`): from SAT (`FromSat.lean`, the
truth-setting / satisfaction-testing / garbage-collection construction).
-/

namespace Hardness

/-- `M` covers `Z` exactly along the coordinate map `p`: every element of `Z`
is `p`-hit by exactly one member of `M`. This single condition packages both
halves of "is a matching": *covering* (some member hits `z`) and
*disjointness* (no two members hit the same `z`). -/
def IsExactCover {ι Z : Type*} (M : Finset ι) (p : ι → Z) : Prop :=
  ∀ z : Z, ∃! t, t ∈ M ∧ p t = z

namespace IsExactCover

variable {ι Z : Type*} {M : Finset ι} {p : ι → Z}

/-- Every element is hit. -/
theorem exists_mem (h : IsExactCover M p) (z : Z) : ∃ t ∈ M, p t = z := by
  obtain ⟨t, ⟨ht, hpt⟩, -⟩ := h z
  exact ⟨t, ht, hpt⟩

/-- No two members hit the same element. -/
theorem inj (h : IsExactCover M p) {t₁ t₂ : ι} (h₁ : t₁ ∈ M) (h₂ : t₂ ∈ M)
    (heq : p t₁ = p t₂) : t₁ = t₂ := by
  obtain ⟨t, -, huniq⟩ := h (p t₁)
  rw [huniq t₁ ⟨h₁, rfl⟩, huniq t₂ ⟨h₂, heq.symm⟩]

/-- The member hitting a given element is the only one: anything else in `M`
hitting it is equal to it. -/
theorem eq_of_mem (h : IsExactCover M p) {t₁ t₂ : ι} (h₁ : t₁ ∈ M) (h₂ : t₂ ∈ M)
    {z : Z} (hz₁ : p t₁ = z) (hz₂ : p t₂ = z) : t₁ = t₂ :=
  h.inj h₁ h₂ (hz₁.trans hz₂.symm)

end IsExactCover

/-- Covering and disjointness, assembled: an exact cover is exactly a family
that hits every element and hits none of them twice. -/
theorem isExactCover_iff {ι Z : Type*} {M : Finset ι} {p : ι → Z} :
    IsExactCover M p ↔
      (∀ z : Z, ∃ t ∈ M, p t = z) ∧
        ∀ t₁ ∈ M, ∀ t₂ ∈ M, p t₁ = p t₂ → t₁ = t₂ := by
  constructor
  · exact fun h ↦ ⟨h.exists_mem, fun _ h₁ _ h₂ heq ↦ h.inj h₁ h₂ heq⟩
  · rintro ⟨hcov, hinj⟩ z
    obtain ⟨t, ht, hpt⟩ := hcov z
    exact ⟨t, ⟨ht, hpt⟩, fun u hu ↦ hinj u hu.1 t ht (hu.2.trans hpt.symm)⟩

/-- An instance of 3-DIMENSIONAL MATCHING: three finite element types with
decidable equality, and a set of triples over them. -/
structure Matching3DInstance : Type 1 where
  /-- The first coordinate's element set. -/
  W : Type
  [fintypeW : Fintype W]
  [decEqW : DecidableEq W]
  /-- The second coordinate's element set. -/
  X : Type
  [fintypeX : Fintype X]
  [decEqX : DecidableEq X]
  /-- The third coordinate's element set. -/
  Y : Type
  [fintypeY : Fintype Y]
  [decEqY : DecidableEq Y]
  /-- The available triples. -/
  triples : Finset (W × X × Y)

attribute [instance] Matching3DInstance.fintypeW Matching3DInstance.decEqW
attribute [instance] Matching3DInstance.fintypeX Matching3DInstance.decEqX
attribute [instance] Matching3DInstance.fintypeY Matching3DInstance.decEqY

/-- 3-DIMENSIONAL MATCHING: is there a sub-family of the available triples
using every element of every coordinate exactly once? -/
def MATCHING_3D : Problem Matching3DInstance := fun I ↦
  ∃ M ⊆ I.triples,
    IsExactCover M (fun t ↦ t.1) ∧
      IsExactCover M (fun t ↦ t.2.1) ∧ IsExactCover M (fun t ↦ t.2.2)

end Hardness

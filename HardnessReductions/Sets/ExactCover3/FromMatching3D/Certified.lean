import HardnessReductions.Cert.Bridge
import HardnessReductions.Sets.ExactCover3.Encoding
import HardnessReductions.Sets.ExactCover3.FromMatching3D
import HardnessReductions.Sets.Matching3D.Encoding
import HardnessReductions.Sets.Matching3D.FromSat.Adequacy

/-!
# 3-dimensional matching → exact cover by 3-sets, certified

The abstract reduction merges the three coordinate sets into a disjoint union
(`Sets/ExactCover3/FromMatching3D.lean`). A concrete instance names its ground
elements by *positions* of an element list, so the program realizes that
disjoint union as a **concatenation**: the ground-element list is
`ws ++ xs ++ ys`, and an index triple `(a, b, c)` of the three coordinates
becomes the index triple `(a, |ws| + b, |ws| + |xs| + c)` of the concatenation.

This is the positional-numbering pattern of `Matching3D/FromSat/Adequacy.lean`
in its simplest instance — the numbering `zNum` is just the block offsets — and
it is used the same way: prove *injectivity* only, upgrade to a bijection for
free with `Fintype.bijective_iff_injective_and_card` (the concatenation has
exactly as many positions as there are tags), and transport the problem along
`exactCover3_iff_of_equiv`, so the mathematical layer never learns that ground
elements are numbers.

One thing the program must do that the abstract reduction need not: **sanitize**.
A concrete 3DM instance may list index triples with out-of-range coordinates,
which name no triple of the decoded instance. Left alone they would name a
perfectly good — and spurious — 3-set of the concatenation, since an index too
large for its own block may still be a position of the whole. So the triples are
filtered against the three coordinate sizes first, exactly as `goodEdges`
sanitizes a graph's edge list. This is the certificate that motivates
`Code.filterMapEnv`.

Polynomial cost and output-size bounds come from the generic theorem
(`Code.cost_size_le_polyBound`); nothing here has to be proved about them.
-/

namespace Hardness
namespace Cert

open Matching3dX3c

/-! ## The program -/

namespace M3dToX3cCode

/-- The per-triple environment: the three coordinate sizes. -/
abbrev EnvTy : Ty := .pair .nat (.pair .nat .nat)

/-- The three coordinate sizes, read off the three element lists. -/
def envCode : Code Matching3DTy EnvTy :=
  .pair (.comp .fst .listLen)
    (.pair (.comp (.comp .snd .fst) .listLen)
      (.comp (.comp (.comp .snd .snd) .fst) .listLen))

theorem envCode_eval (x : Matching3DTy.denote) :
    envCode.eval x = (x.1.length, (x.2.1.length, x.2.2.1.length)) := rfl

/-- The raw triple list of the input. -/
def triplesCode : Code Matching3DTy (.list TripleTy) := .comp (.comp .snd .snd) .snd

/-- The sanitizer: does a raw index triple name a triple of the decoded
instance, i.e. is each coordinate in range for its own block? -/
def inRangeTest : Code (.pair EnvTy TripleTy) .bool :=
  Code.and (Code.lt (.comp .snd .fst) (.comp .fst .fst))
    (Code.and (Code.lt (.comp (.comp .snd .snd) .fst) (.comp (.comp .fst .snd) .fst))
      (Code.lt (.comp (.comp .snd .snd) .snd) (.comp (.comp .fst .snd) .snd)))

/-- `inRangeTest` decides in-range-ness coordinate by coordinate. -/
theorem inRangeTest_eval_true (e : EnvTy.denote) (t : ℕ × ℕ × ℕ) :
    inRangeTest.eval (e, t) = true ↔ t.1 < e.1 ∧ t.2.1 < e.2.1 ∧ t.2.2 < e.2.2 := by
  have h : inRangeTest.eval (e, t) =
      (Code.natLt.eval (t.1, e.1) &&
        (Code.natLt.eval (t.2.1, e.2.1) && Code.natLt.eval (t.2.2, e.2.2))) := rfl
  rw [h, Bool.and_eq_true, Bool.and_eq_true, natLt_eval_true, natLt_eval_true,
    natLt_eval_true]

/-- The block offsets: a coordinate index triple becomes an index triple of the
concatenated element list. -/
def shiftCode : Code (.pair EnvTy TripleTy) Set3Ty :=
  .pair (.comp .snd .fst)
    (.pair (Code.add (.comp .fst .fst) (.comp (.comp .snd .snd) .fst))
      (Code.add (Code.add (.comp .fst .fst) (.comp (.comp .fst .snd) .fst))
        (.comp (.comp .snd .snd) .snd)))

theorem shiftCode_eval (e : EnvTy.denote) (t : ℕ × ℕ × ℕ) :
    shiftCode.eval (e, t) = (t.1, (e.1 + t.2.1, e.1 + e.2.1 + t.2.2)) := rfl

/-- The ground-element list: the three coordinate element lists laid end to
end, so the ground elements are exactly the positions of the three blocks. -/
def elementsCode : Code Matching3DTy (.list .nat) :=
  Code.append (Code.append .fst (.comp .snd .fst)) (.comp (.comp .snd .snd) .fst)

theorem elementsCode_eval (x : Matching3DTy.denote) :
    elementsCode.eval x = x.1 ++ x.2.1 ++ x.2.2.1 := rfl

/-- The concatenation has one position per tag of the disjoint union. -/
theorem length_elementsCode (x : Matching3DTy.denote) :
    (elementsCode.eval x).length = x.1.length + x.2.1.length + x.2.2.1.length := by
  rw [elementsCode_eval, List.length_append, List.length_append]

end M3dToX3cCode

open M3dToX3cCode in
/-- The 3DM → X3C instance map as a program: concatenate the three element
lists, and shift each in-range triple's coordinates by the block offsets. -/
def m3dToX3cCode : Code Matching3DTy ExactCover3Ty :=
  .pair elementsCode
    (.comp (.pair envCode triplesCode) (Code.filterMapEnv inRangeTest shiftCode))

/-- One element per coordinate, one triple: the ground set is `{0, 1, 2}` and
the single available set is `{0, 1, 2}` — a yes-instance both sides. -/
example : m3dToX3cCode.eval ([0], ([0], ([0], [(0, 0, 0)]))) =
    ([0, 0, 0], [(0, 1, 2)]) := by rfl

/-- Sanitization in action: the second triple's first coordinate, `1`, is out
of range for a one-element `W` — even though `1` *is* a position of the
concatenation. It names no triple of the decoded 3DM instance and is dropped,
rather than being allowed to name a spurious 3-set. -/
example : m3dToX3cCode.eval ([0], ([0], ([0], [(0, 0, 0), (1, 0, 0)]))) =
    ([0, 0, 0], [(0, 1, 2)]) := by rfl

/-- The block offsets on a wider first coordinate: `W` has two elements, so
`X`'s block starts at `2` and `Y`'s at `3`. Element labels are ignored. -/
example : m3dToX3cCode.eval ([9, 9], ([9], ([9], [(1, 0, 0)]))) =
    ([9, 9, 9, 9], [(1, 2, 3)]) := by rfl

/-- The empty instance. -/
example : m3dToX3cCode.eval ([], ([], ([], []))) = ([], []) := by rfl

/-! ## The positional numbering

The disjoint union `W ⊕ X ⊕ Y` is numbered by laying the three blocks end to
end, matching the concatenation of the three element lists. Only injectivity is
proved; the bijection then comes from the cardinality count. -/

namespace M3dToX3cCode

/-- The positional numbering of the disjoint union: block offsets. -/
def zNum {nw nx ny : ℕ} : Fin nw ⊕ Fin nx ⊕ Fin ny → ℕ
  | .inl w => (w : ℕ)
  | .inr (.inl u) => nw + (u : ℕ)
  | .inr (.inr v) => nw + nx + (v : ℕ)

/-- Every tag numbers a position of the concatenation. -/
theorem zNum_lt {nw nx ny : ℕ} (z : Fin nw ⊕ Fin nx ⊕ Fin ny) :
    zNum z < nw + nx + ny := by
  rcases z with w | u | v
  · have h := w.isLt
    change (w : ℕ) < _
    omega
  · have h := u.isLt
    change nw + (u : ℕ) < _
    omega
  · have h := v.isLt
    change nw + nx + (v : ℕ) < _
    omega

/-- The numbering is injective: the three blocks occupy disjoint ranges. -/
theorem zNum_inj {nw nx ny : ℕ} :
    Function.Injective (zNum : Fin nw ⊕ Fin nx ⊕ Fin ny → ℕ) := by
  rintro (w₁ | u₁ | v₁) (w₂ | u₂ | v₂) h <;> simp only [zNum] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · exact absurd h (by have := w₁.isLt; omega)
  · exact absurd h (by have := w₁.isLt; omega)
  · exact absurd h (by have := w₂.isLt; omega)
  · exact congrArg (fun a ↦ Sum.inr (Sum.inl a)) (Fin.ext (by omega))
  · exact absurd h (by have := u₁.isLt; omega)
  · exact absurd h (by have := w₂.isLt; omega)
  · exact absurd h (by have := u₂.isLt; omega)
  · exact congrArg (fun a ↦ Sum.inr (Sum.inr a)) (Fin.ext (by omega))

/-- The disjoint union has exactly as many tags as the concatenation has
positions — the count that upgrades injectivity to a bijection. -/
theorem card_sum3 (nw nx ny : ℕ) :
    Fintype.card (Fin nw ⊕ Fin nx ⊕ Fin ny) = nw + nx + ny := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- The numbering as a bijection. Proof-layer apparatus only:
`Equiv.ofBijective` is noncomputable and is no part of the certified program,
which computes the offsets directly. -/
noncomputable def zEquivFin (nw nx ny : ℕ) :
    (Fin nw ⊕ Fin nx ⊕ Fin ny) ≃ Fin (nw + nx + ny) :=
  Equiv.ofBijective (fun z ↦ ⟨zNum z, zNum_lt z⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ zNum_inj (congrArg Fin.val h), by rw [card_sum3, Fintype.card_fin]⟩)

/-- The ground-set bijection used for the transport: tags of the disjoint union
against positions of the produced element list. -/
noncomputable def groundEquiv (x : Matching3DTy.denote) :
    (Fin x.1.length ⊕ Fin x.2.1.length ⊕ Fin x.2.2.1.length) ≃
      Fin (m3dToX3cCode.eval x).1.length :=
  (zEquivFin _ _ _).trans (finCongr (length_elementsCode x).symm)

/-- The bijection is the numbering, on the nose. -/
theorem groundEquiv_val (x : Matching3DTy.denote)
    (z : Fin x.1.length ⊕ Fin x.2.1.length ⊕ Fin x.2.2.1.length) :
    ((groundEquiv x z : Fin (m3dToX3cCode.eval x).1.length) : ℕ) = zNum z := rfl

/-! ## Adequacy

Two facts connect the program to the abstract construction: the image of a
triple's 3-set under the numbering is the set named by the shifted index
triple, and the produced list contains exactly the shifts of the in-range raw
triples. -/

/-- The numbering carries a triple's 3-set to the set named by its shift. -/
theorem image_tripleSet3_eq (x : Matching3DTy.denote)
    (t : Fin x.1.length × Fin x.2.1.length × Fin x.2.2.1.length) :
    (tripleSet3 t).image (groundEquiv x) =
      decodeSet3 (shiftCode.eval (envCode.eval x, ((t.1 : ℕ), (t.2.1 : ℕ), (t.2.2 : ℕ)))) := by
  ext z
  rw [tripleSet3, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, mem_decodeSet3,
    shiftCode_eval, envCode_eval]
  refine or_congr ?_ (or_congr ?_ ?_) <;> rw [Fin.ext_iff] <;> exact Iff.rfl

/-- The produced set list: the shifts of exactly the in-range raw triples. -/
theorem mem_sets_eval (x : Matching3DTy.denote) (u : ℕ × ℕ × ℕ) :
    u ∈ (m3dToX3cCode.eval x).2 ↔
      ∃ t ∈ x.2.2.2, inRangeTest.eval (envCode.eval x, t) = true ∧
        shiftCode.eval (envCode.eval x, t) = u := by
  have h : (m3dToX3cCode.eval x).2 =
      (Code.filterMapEnv inRangeTest shiftCode).eval (envCode.eval x, x.2.2.2) := rfl
  rw [h, mem_filterMapEnv_eval]

/-- **The set correspondence**: the 3-sets of the decoded instance's triples are
exactly the decoded sets of the produced list, read through the numbering. This
is where sanitization earns its keep — without it the right-hand side would
contain spurious sets named by out-of-range triples. -/
theorem mem_sets_iff (x : Matching3DTy.denote)
    (S : Finset (Fin x.1.length ⊕ Fin x.2.1.length ⊕ Fin x.2.2.1.length)) :
    (∃ t : Fin x.1.length × Fin x.2.1.length × Fin x.2.2.1.length,
        t ∈ (decodeMatching3D x).triples ∧ tripleSet3 t = S) ↔
      ∃ u ∈ (m3dToX3cCode.eval x).2, decodeSet3 u = S.image (groundEquiv x) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨shiftCode.eval (envCode.eval x, ((t.1 : ℕ), (t.2.1 : ℕ), (t.2.2 : ℕ))), ?_,
      (image_tripleSet3_eq x t).symm⟩
    refine (mem_sets_eval x _).mpr ⟨_, (mem_decodeMatching3D_triples x t).mp ht, ?_, rfl⟩
    rw [inRangeTest_eval_true, envCode_eval]
    exact ⟨t.1.isLt, t.2.1.isLt, t.2.2.isLt⟩
  · rintro ⟨u, hu, hSu⟩
    obtain ⟨⟨a, b, c⟩, hmem, hrange, rfl⟩ := (mem_sets_eval x u).mp hu
    rw [inRangeTest_eval_true, envCode_eval] at hrange
    obtain ⟨ha, hb, hc⟩ := hrange
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), (mem_decodeMatching3D_triples x _).mpr hmem, ?_⟩
    exact Finset.image_injective (groundEquiv x).injective
      ((image_tripleSet3_eq x (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)).trans hSu)

end M3dToX3cCode

open M3dToX3cCode in
/-- **The bridged reduction**: the program `m3dToX3cCode` is a correct
3-DIMENSIONAL MATCHING → EXACT COVER BY 3-SETS reduction on concrete instances.
Correctness is the abstract reduction transported along the positional
numbering; polynomial bounds come from the generic theorem. -/
def m3dToX3cCertified :
    CertifiedReduction Concrete.MATCHING_3D Concrete.EXACT_COVER_3 where
  code := m3dToX3cCode
  correct x :=
    (matching3DToExactCover3.correct (decodeMatching3D x)).trans
      (exactCover3_iff_of_equiv (groundEquiv x) fun S ↦
        (Finset.mem_image).trans
          ((mem_sets_iff x S).trans (mem_decodeExactCover3_sets _ _).symm))

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.MATCHING_3D ⟶ᵣ Concrete.EXACT_COVER_3 := m3dToX3cCertified.toReduction

/-- SAT reduces to EXACT COVER BY 3-SETS, certified end to end. -/
def satToExactCover3Certified :
    CertifiedReduction Concrete.SAT Concrete.EXACT_COVER_3 :=
  satToMatching3DCertified.comp m3dToX3cCertified

/-- 3SAT reduces to EXACT COVER BY 3-SETS, certified end to end. -/
def sat3ToExactCover3Certified :
    CertifiedReduction Concrete.SAT3 Concrete.EXACT_COVER_3 :=
  sat3ToMatching3DCertified.comp m3dToX3cCertified

example : Concrete.SAT ⟶ᵣ Concrete.EXACT_COVER_3 := satToExactCover3Certified.toReduction

example : Concrete.SAT3 ⟶ᵣ Concrete.EXACT_COVER_3 := sat3ToExactCover3Certified.toReduction

end Cert
end Hardness

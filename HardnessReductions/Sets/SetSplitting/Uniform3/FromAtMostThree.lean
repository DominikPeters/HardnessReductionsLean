import HardnessReductions.Sets.SetSplitting.Uniform3
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
# Padding pairs for SET SPLITTING

Add three fresh elements and require their set to be split. Replace every
pair by three triples, one for each fresh element. A split pair splits all
three triples. Conversely, among the fresh elements there is one of each
colour, so a monochromatic pair would give a monochromatic triple.

One anchor serves the entire family. No ordering of a pair's elements is
needed, and the construction does not assume the family is duplicate-free.
-/

namespace Hardness

variable {U : Type*} [DecidableEq U]

/-- The three fresh elements must collectively see both colours. -/
def paddingAnchor : Finset (Fin 3 ⊕ U) :=
  (Finset.univ : Finset (Fin 3)).image Sum.inl

/-- Pad a pair once with each fresh element; leave every other set intact. -/
def paddingBlock (A : Finset U) : List (Finset (Fin 3 ⊕ U)) :=
  if A.card = 2 then
    (List.finRange 3).map fun i ↦ insert (.inl i) (A.image Sum.inr)
  else [A.image Sum.inr]

/-- A single anchor followed by one block per original set. -/
def paddingFamily (F : List (Finset U)) : List (Finset (Fin 3 ⊕ U)) :=
  paddingAnchor :: F.flatMap paddingBlock

/-- On a family of pairs and triples the output consists entirely of triples. -/
theorem card_paddingFamily {F : List (Finset U)} (hF : ∀ A ∈ F, A.card = 2 ∨ A.card = 3) :
    ∀ B ∈ paddingFamily F, B.card = 3 := by
  rw [paddingFamily, List.forall_mem_cons, List.forall_mem_flatMap]
  constructor
  · rw [paddingAnchor, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_univ, Fintype.card_fin]
  · intro A hA
    rcases hF A hA with h | h
    · simp only [paddingBlock, h, ↓reduceIte, List.forall_mem_map]
      intro i _
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ Sum.inr_injective, h]
    · simp [paddingBlock, h, Finset.card_image_of_injective _ Sum.inr_injective]

/-- To recover a witness of either colour in the original pair, inspect
the triple padded with the opposite colour. -/
private theorem split_paddingBlock (A : Finset U) (g : Fin 3 ⊕ U → Bool)
    (ha : (∃ i, g (.inl i) = true) ∧ ∃ i, g (.inl i) = false) :
    (∀ B ∈ paddingBlock A, (∃ v ∈ B, g v = true) ∧ ∃ v ∈ B, g v = false) ↔
      (∃ u ∈ A, g (.inr u) = true) ∧ ∃ u ∈ A, g (.inr u) = false := by
  unfold paddingBlock
  split
  · simp only [List.forall_mem_map, Finset.exists_mem_insert, Finset.exists_mem_image]
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := ha
    constructor
    · intro h
      exact ⟨(h j (List.mem_finRange _)).1.resolve_left (by simp [hj]),
        (h i (List.mem_finRange _)).2.resolve_left (by simp [hi])⟩
    · exact fun h _ _ ↦ ⟨Or.inr h.1, Or.inr h.2⟩
  · simp

/-- Padding preserves and reflects splittability. The size hypothesis is
needed for uniformity alone, not for this equivalence. -/
theorem exists_splitting_iff_paddingFamily (F : List (Finset U)) :
    (∃ f : U → Bool, ∀ A ∈ F, (∃ u ∈ A, f u = true) ∧ ∃ u ∈ A, f u = false) ↔
      ∃ g : Fin 3 ⊕ U → Bool, ∀ B ∈ paddingFamily F,
        (∃ v ∈ B, g v = true) ∧ ∃ v ∈ B, g v = false := by
  simp only [paddingFamily, List.forall_mem_cons, List.forall_mem_flatMap,
    paddingAnchor, Finset.exists_mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf⟩
    let g : Fin 3 ⊕ U → Bool := Sum.elim (fun i ↦ i == 0) f
    have ha : (∃ i, g (.inl i) = true) ∧ ∃ i, g (.inl i) = false :=
      ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
    exact ⟨g, ha, fun A hA ↦ (split_paddingBlock A g ha).mpr (hf A hA)⟩
  · rintro ⟨g, ha, hg⟩
    exact ⟨fun u ↦ g (.inr u), fun A hA ↦ (split_paddingBlock A g ha).mp (hg A hA)⟩


/-- With at most three elements per set, a splittable family has only pairs
and triples. -/
theorem card_eq_two_or_three_of_split {U : Type*} {A : Finset U} {f : U → Bool}
    (hLe : A.card ≤ 3) (h : (∃ u ∈ A, f u = true) ∧ (∃ v ∈ A, f v = false)) :
    A.card = 2 ∨ A.card = 3 := by
  obtain ⟨⟨u, hu, hTrue⟩, ⟨v, hv, hFalse⟩⟩ := h
  have hTwo := Finset.one_lt_card.mpr ⟨u, hu, v, hv, fun hEq ↦ by simp_all⟩
  omega

/-- A family containing every triple of a five-element ground set cannot be
split: one of the two colour classes contains a triple. -/
theorem not_exists_splitting_of_all_triples {F : List (Finset (Fin 5))}
    (hF : ∀ A : Finset (Fin 5), A.card = 3 → A ∈ F) :
    ¬ ∃ f : Fin 5 → Bool, ∀ A ∈ F,
      (∃ u ∈ A, f u = true) ∧ ∃ u ∈ A, f u = false := by
  rintro ⟨f, hf⟩
  let U : Finset (Fin 5) := Finset.univ
  let p : Fin 5 → Prop := fun i ↦ f i = true
  letI : DecidablePred p := fun i ↦ inferInstanceAs (Decidable (f i = true))
  have hcount : (U.filter p).card + (U.filter fun i ↦ ¬ p i).card = 5 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp [U]
  by_cases h : 3 ≤ (U.filter p).card
  · obtain ⟨A, hSub, hA⟩ := Finset.exists_subset_card_eq h
    obtain ⟨-, ⟨i, hi, hFalse⟩⟩ := hf A (hF A hA)
    exact Bool.noConfusion ((Finset.mem_filter.mp (hSub hi)).2.symm.trans hFalse)
  · have h' : 3 ≤ (U.filter fun i ↦ ¬ p i).card := by omega
    obtain ⟨A, hSub, hA⟩ := Finset.exists_subset_card_eq h'
    obtain ⟨⟨i, hi, hTrue⟩, -⟩ := hf A (hF A hA)
    exact (Finset.mem_filter.mp (hSub hi)).2 hTrue

private noncomputable def completeTriplesFamily : List (Finset (Fin 5)) :=
  ((Finset.univ : Finset (Fin 5)).powersetCard 3).toList

private noncomputable def completeTriples : SetFamilyInstance where
  U := Fin 5
  family := completeTriplesFamily

private theorem not_split_completeTriples : ¬ SET_SPLITTING completeTriples := by
  change ¬ ∃ f : Fin 5 → Bool, ∀ i : Fin completeTriplesFamily.length,
    (∃ u ∈ completeTriplesFamily[i.1]'i.isLt, f u = true) ∧
      ∃ u ∈ completeTriplesFamily[i.1]'i.isLt, f u = false
  rintro ⟨f, hf⟩
  exact not_exists_splitting_of_all_triples
    (fun A hA ↦ by simp [completeTriplesFamily, Finset.mem_powersetCard, hA])
    ⟨f, (forall_getElem_iff_forall_mem completeTriplesFamily
      (fun S ↦ (∃ u ∈ S, f u = true) ∧ ∃ u ∈ S, f u = false)).mp hf⟩

private noncomputable def paddedInstance (x : SetFamilyInstance) : SetFamilyInstance where
  U := Fin 3 ⊕ x.U
  family := paddingFamily x.family

/-- Split a family of sets of size at most three by reducing to a three-uniform
family. On success the three shared anchors pad the pairs; a row of any
other cardinality forces the fixed complete three-uniform no-instance. -/
noncomputable def setSplittingLe3ToSetSplitting3 : SET_SPLITTING_LE3 ⟶ᵣ SET_SPLITTING3 where
  map x := by
    classical
    exact if ∀ A ∈ x.family, A.card = 2 ∨ A.card = 3 then paddedInstance x else completeTriples
  correct x := by
    classical
    by_cases h : ∀ A ∈ x.family, A.card = 2 ∨ A.card = 3
    · rw [if_pos h]
      have hLe : x.IsAtMostThree := by
        intro A hA
        rcases h A hA with h₂ | h₃ <;> omega
      change (x.IsAtMostThree ∧ SET_SPLITTING x) ↔
        ((paddedInstance x).IsThreeUniform ∧ SET_SPLITTING (paddedInstance x))
      refine (and_iff_right hLe).trans (Iff.trans ?_ (and_iff_right (card_paddingFamily h)).symm)
      unfold SET_SPLITTING
      change (∃ f : x.U → Bool, ∀ i : Fin x.family.length,
          (∃ u ∈ x.family[i.1]'i.isLt, f u = true) ∧ ∃ u ∈ x.family[i.1]'i.isLt, f u = false) ↔
        ∃ g : Fin 3 ⊕ x.U → Bool, ∀ i : Fin (paddingFamily x.family).length,
          (∃ v ∈ (paddingFamily x.family)[i.1]'i.isLt, g v = true) ∧
            ∃ v ∈ (paddingFamily x.family)[i.1]'i.isLt, g v = false
      refine (exists_congr fun (f : x.U → Bool) ↦ forall_getElem_iff_forall_mem x.family
        (fun S ↦ (∃ u ∈ S, f u = true) ∧ ∃ u ∈ S, f u = false)).trans ?_
      exact (exists_splitting_iff_paddingFamily x.family).trans
        (exists_congr fun (g : Fin 3 ⊕ x.U → Bool) ↦
          (forall_getElem_iff_forall_mem (paddingFamily x.family)
          (fun S ↦ (∃ u ∈ S, g u = true) ∧ ∃ u ∈ S, g u = false)).symm)
    · rw [if_neg h]
      refine iff_of_false (fun ⟨hLe, hSplit⟩ ↦ h ?_)
        (fun hBad ↦ not_split_completeTriples hBad.2)
      obtain ⟨f, hf⟩ := hSplit
      intro A hA
      exact card_eq_two_or_three_of_split (hLe A hA)
        ((forall_getElem_iff_forall_mem x.family
          (fun S ↦ (∃ u ∈ S, f u = true) ∧ ∃ u ∈ S, f u = false)).mp hf A hA)

end Hardness

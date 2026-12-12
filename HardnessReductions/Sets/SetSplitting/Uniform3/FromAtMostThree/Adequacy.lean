import HardnessReductions.Cert.Bridge
import HardnessReductions.Sets.SetSplitting.Uniform3.FromAtMostThree.NoInstance
import HardnessReductions.Sets.SetSplitting.Uniform3.FromAtMostThree.Layout

/-!
# SET SPLITTING (at most three) → SET SPLITTING (exactly three)

A two-element row becomes three triples, one for each shared anchor. Requiring
the anchors themselves to split forces the pair to split. Three-element
rows are carried over. Rows of size zero or one cannot split, and oversize
rows are outside the source restriction. Both go to a fixed three-uniform
no-instance.
-/

namespace Hardness.Cert

open SplitThreeCode

private theorem setSplitting_good_iff (x : SetSystemTy.denote) :
    Concrete.SET_SPLITTING x ↔ Concrete.SET_SPLITTING (good x) := by
  rw [Concrete.setSplitting_iff, Concrete.setSplitting_iff]
  let F := (decodeSetSystem x).family
  have h₁ := exists_splitting_iff_paddingFamily F
  rw [family_eq x]
  have h₂ := exists_splitting_iff_of_equiv (groundEquiv x)
    (F := paddingFamily F) (G := (paddingFamily F).map (fun A ↦ A.image (groundEquiv x)))
    (List.length_map _).symm (fun i hi u ↦ by
      rw [List.getElem_map, Finset.mem_image]
      exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨v, hv, h⟩ ↦ (groundEquiv x).injective h ▸ hv⟩)
  exact
    (exists_congr fun _ ↦ forall_getElem_iff_forall_mem _ _).trans
      (h₁.trans ((exists_congr fun _ ↦
        (forall_getElem_iff_forall_mem _ _).symm).trans h₂))

private theorem good_isThreeUniform (x : SetSystemTy.denote) (h : ok x) :
    (decodeSetSystem (good x)).forgetThreshold.IsThreeUniform := by
  intro A hA
  change A ∈ (decodeSetSystem (good x)).family at hA
  rw [family_eq] at hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
  exact (Finset.card_image_of_injective B (groundEquiv x).injective).trans
    (card_paddingFamily ((ok_iff x).mp h) _ hB)

/-- Even the fallback for rejected inputs is three-uniform. -/
theorem splitThreeCode_isThreeUniform (x : SetSystemTy.denote) :
    (decodeSetSystem (splitThreeCode.eval x)).forgetThreshold.IsThreeUniform := by
  rw [SplitThreeCode.eval]
  split
  · exact good_isThreeUniform x ‹ok x›
  · exact bad_isThreeUniform

/-- The certificate for padding a splittable family of sets of size at most
three to a family of triples. No well-formedness condition on the input
representation is needed. -/
def setSplittingLe3ToSetSplitting3Certified :
    CertifiedReduction Concrete.SET_SPLITTING_LE3 Concrete.SET_SPLITTING3 where
  code := splitThreeCode
  correct x := by
    change
      ((decodeSetSystem x).forgetThreshold.IsAtMostThree ∧ Concrete.SET_SPLITTING x) ↔
      ((decodeSetSystem (splitThreeCode.eval x)).forgetThreshold.IsThreeUniform ∧
        Concrete.SET_SPLITTING (splitThreeCode.eval x))
    rw [SplitThreeCode.eval]
    by_cases h : ok x
    · rw [if_pos h]
      have hLe : (decodeSetSystem x).forgetThreshold.IsAtMostThree := by
        intro A hA
        rcases (ok_iff x).mp h A hA with h₂ | h₃
        · exact h₂.le.trans (by decide : 2 ≤ 3)
        · exact h₃.le
      exact (and_iff_right hLe).trans
        ((setSplitting_good_iff x).trans (and_iff_right (good_isThreeUniform x h)).symm)
    · rw [if_neg h]
      refine iff_of_false (fun ⟨hLe, hSplit⟩ ↦ h ((ok_iff x).mpr ?_))
        (fun hBad ↦ not_setSplitting_bad hBad.2)
      rw [Concrete.setSplitting_iff] at hSplit
      obtain ⟨f, hf⟩ := hSplit
      intro A hA
      exact card_eq_two_or_three_of_split (hLe A hA)
        ((forall_getElem_iff_forall_mem (decodeSetSystem x).family
          (fun S ↦ (∃ u ∈ S, f u = true) ∧ ∃ u ∈ S, f u = false)).mp hf A hA)

end Hardness.Cert

import HardnessReductions.Sets.SetSplitting.Uniform3.FromAtMostThree.Code
import HardnessReductions.Sets.SetSplitting.Uniform3.FromAtMostThree
import Mathlib.Data.Fintype.Powerset

/-!
# A fixed three-uniform no-instance

The complete three-uniform hypergraph on five vertices cannot be split.
Every two-colouring puts at least three vertices in the same colour class.
-/

namespace Hardness.Cert.SplitThreeCode

private abbrev badFamily : List (Finset (Fin 5)) := (decodeSetSystem bad).family

private theorem mem_bad_family (A : Finset (Fin 5)) :
    A ∈ badFamily ↔ A.card = 3 := by
  have h : ∀ B : Finset (Fin 5), B ∈ badFamily ↔ B.card = 3 := by decide
  exact h A

/-- The fixed no-instance lies inside the exact-three restriction. -/
theorem bad_isThreeUniform : (decodeSetSystem bad).forgetThreshold.IsThreeUniform :=
  fun A hA ↦ (mem_bad_family A).mp hA

/-- The fixed instance cannot be split. -/
theorem not_setSplitting_bad : ¬ Concrete.SET_SPLITTING bad := by
  rw [Concrete.setSplitting_iff]
  rintro ⟨f, hf⟩
  have hsplit := (forall_getElem_iff_forall_mem badFamily
    (fun A ↦ (∃ u ∈ A, f u = true) ∧ ∃ u ∈ A, f u = false)).mp hf
  exact not_exists_splitting_of_all_triples
    (fun A hA ↦ (mem_bad_family A).mpr hA) ⟨f, hsplit⟩

end Hardness.Cert.SplitThreeCode

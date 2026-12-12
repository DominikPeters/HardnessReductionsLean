import HardnessReductions.Cert.Numbering
import HardnessReductions.Sets.SetSplitting.Uniform3.FromAtMostThree.Code
import HardnessReductions.Sets.SetSplitting.Uniform3.FromAtMostThree

/-!
# The positional layout of padded SET SPLITTING

The prefix of three fresh positions realizes the left summand of the
padding construction. Normalizing the raw rows before shifting realizes
the right summand, even when the original rows have invalid indices.
-/

namespace Hardness
namespace Cert
namespace SplitThreeCode

/-- The left block numbers the three fresh elements; the right block numbers
the positions of the original ground set. -/
noncomputable def groundEquiv (x : SetSystemTy.denote) :
    (Fin 3 ⊕ Fin x.1.length) ≃ Fin (good x).1.length :=
  ((Numbering.fin 3).sum (Numbering.fin x.1.length)).equivFin.trans
    (finCongr (by simp [good]; omega))

@[simp] theorem groundEquiv_inl (x : SetSystemTy.denote) (i : Fin 3) :
    (groundEquiv x (.inl i)).val = i.val := rfl

@[simp] theorem groundEquiv_inr (x : SetSystemTy.denote) (u : Fin x.1.length) :
    (groundEquiv x (.inr u)).val = 3 + u.val := rfl

private theorem anchor_eq (x : SetSystemTy.denote) :
    decodedRow (good x).1.length [0, 1, 2] = paddingAnchor.image (groundEquiv x) := by
  ext u
  rw [decodedRow, mem_univ_filter_mem_list, List.mem_cons, List.mem_cons, List.mem_singleton,
    paddingAnchor, Finset.image_image, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Function.comp_apply, Fin.ext_iff]
  change (u.val = 0 ∨ u.val = 1 ∨ u.val = 2) ↔ ∃ i : Fin 3, i.val = u.val
  constructor
  · intro h
    exact ⟨⟨u.val, by omega⟩, rfl⟩
  · rintro ⟨i, hi⟩
    omega

private theorem cons_eq (x : SetSystemTy.denote) (i : Fin 3) (r : List ℕ) :
    decodedRow (good x).1.length (i.val :: r) =
      insert (groundEquiv x (.inl i)) (decodedRow (good x).1.length r) := by
  ext u
  rw [decodedRow, mem_univ_filter_mem_list, List.mem_cons, Finset.mem_insert,
    Fin.ext_iff, groundEquiv_inl, decodedRow, mem_univ_filter_mem_list]

private theorem shifted_eq (x : SetSystemTy.denote) (r : List ℕ) :
    decodedRow (good x).1.length ((row x.1.length r).map fun i ↦ 3 + i) =
      ((decodedRow x.1.length r).image Sum.inr).image (groundEquiv x) := by
  ext u
  simp only [decodedRow, mem_univ_filter_mem_list, List.mem_map, mem_row, Finset.image_image,
    Finset.mem_image, Function.comp_apply, Fin.ext_iff]
  constructor
  · rintro ⟨i, ⟨hi, hin⟩, he⟩
    exact ⟨⟨i, hin⟩, hi, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i.val, ⟨hi, i.isLt⟩, he⟩

private theorem block_eq (x : SetSystemTy.denote) (r : List ℕ) :
    (block (row x.1.length r)).map (decodedRow (good x).1.length) =
      (paddingBlock (decodedRow x.1.length r)).map (fun A ↦ A.image (groundEquiv x)) := by
  simp only [block, paddingBlock, length_row]
  split
  · rw [show List.finRange 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, Finset.image_insert]
    rw [← shifted_eq x r, ← cons_eq x 0, ← cons_eq x 1, ← cons_eq x 2]
    rfl
  · simp only [List.map_cons, List.map_nil]
    rw [shifted_eq x r]

/-- The shared decoder gives the mathematical family, in the same order,
transported along the ground-set bijection. -/
theorem family_eq (x : SetSystemTy.denote) :
    (decodeSetSystem (good x)).family =
      (paddingFamily (decodeSetSystem x).family).map (fun A ↦ A.image (groundEquiv x)) := by
  change ([0, 1, 2] :: (rows x).flatMap block).map (decodedRow (good x).1.length) =
    (paddingFamily (x.2.1.map (decodedRow x.1.length))).map (fun A ↦ A.image (groundEquiv x))
  simp only [paddingFamily, rows, List.map_cons, List.map_flatMap, List.flatMap_map]
  exact congrArg₂ List.cons (anchor_eq x) (List.flatMap_congr fun r _ ↦ block_eq x r)

end SplitThreeCode
end Cert
end Hardness

import HardnessReductions.Sets.SetSplitting

/-!
# SET SPLITTING with three-element sets

A width-three NAE clause need not have three distinct literals, and the usual
literal-system reduction also produces two-element complementary pairs.
These are restrictions on the **decoded finite sets**, not their row lengths.
-/

namespace Hardness

/-- Every member of the family is a three-element set. -/
def SetFamilyInstance.IsThreeUniform (x : SetFamilyInstance) : Prop :=
  ∀ A ∈ x.family, A.card = 3

/-- Every member of the family has at most three elements. -/
def SetFamilyInstance.IsAtMostThree (x : SetFamilyInstance) : Prop :=
  ∀ A ∈ x.family, A.card ≤ 3

/-- SET SPLITTING restricted to sets with exactly three elements. -/
def SET_SPLITTING3 : Problem SetFamilyInstance :=
  SET_SPLITTING.restrict SetFamilyInstance.IsThreeUniform

/-- The intermediate restriction to sets with no more than three elements. -/
def SET_SPLITTING_LE3 : Problem SetFamilyInstance :=
  SET_SPLITTING.restrict SetFamilyInstance.IsAtMostThree

/-- The same ground-set bijection and membership correspondence that transfer
a splitting transfer every condition on the cardinalities of the sets. -/
theorem forall_family_card_iff_of_equiv {U W : Type*} {F : List (Finset U)}
    {G : List (Finset W)} (e : U ≃ W) (hlen : F.length = G.length)
    (hmem : ∀ (i : ℕ) (hi : i < F.length) (u : U),
      u ∈ F[i]'hi ↔ e u ∈ G[i]'(hlen ▸ hi)) (P : ℕ → Prop) :
    (∀ A ∈ F, P A.card) ↔ ∀ A ∈ G, P A.card := by
  have hcard (i : ℕ) (hi : i < F.length) (hi' : i < G.length) :
      (F[i]'hi).card = (G[i]'hi').card := by
    have hmap : (F[i]'hi).map e.toEmbedding = G[i]'hi' := by
      ext w
      obtain ⟨u, rfl⟩ := e.surjective w
      exact (Finset.mem_map' e.toEmbedding).trans (hmem i hi u)
    rw [← hmap, Finset.card_map]
  constructor
  · intro h A hA
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    have hj : i < F.length := by omega
    rw [← hcard i hj hi]
    exact h _ (List.getElem_mem hj)
  · intro h A hA
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    have hj : i < G.length := by omega
    rw [hcard i hi hj]
    exact h _ (List.getElem_mem hj)

end Hardness

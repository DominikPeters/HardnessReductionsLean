import HardnessReductions.Sets.SetSplitting.FromNae3Sat
import HardnessReductions.Sets.SetSplitting.Uniform3.FromAtMostThree

/-!
# NAE3SAT → SET SPLITTING on sets of size at most three

The usual literal system already meets this weaker bound on every input.
In particular the width test replaces an offending formula by the empty
clause, which contributes a set of size zero, not a spurious triple.
-/

namespace Hardness

/-- Complementary pairs have size two and taking the set of a clause's
literals can only decrease its width. No distinctness of literals is needed. -/
theorem splittingFamily_card_le_three {V : Type} [DecidableEq V] (vs : List V)
    (φ : CNF V) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    ∀ A ∈ splittingFamily vs φ, A.card ≤ 3 := by
  intro A hA
  rcases List.mem_append.mp hA with hp | hc
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    simp [splittingPair]
  · obtain ⟨c, hφ, rfl⟩ := List.mem_map.mp hc
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hw c hφ)

/-- The bound holds also on rejected inputs, whose literal system contains
the empty set. -/
theorem nae3SatToSetSplitting_isAtMostThree (x : SatInstance) :
    (nae3SatToSetSplitting.map x).IsAtMostThree := by
  rw [nae3SatToSetSplitting, Reduction.comp_map]
  simp only [Reduction.ofRestrict]
  split
  · apply splittingFamily_card_le_three
    exact fun c hc ↦ (‹∀ c ∈ x.φ, c.length = 3› c hc).le
  · apply splittingFamily_card_le_three
    simp

/-- Sharpen the existing reduction without changing its map. -/
def nae3SatToSetSplittingLe3 : NAE_SAT3 ⟶ᵣ SET_SPLITTING_LE3 :=
  nae3SatToSetSplitting.codRestrict _ nae3SatToSetSplitting_isAtMostThree

/-- Pad the literal system to obtain a three-uniform set-splitting instance. -/
noncomputable def nae3SatToSetSplitting3 : NAE_SAT3 ⟶ᵣ SET_SPLITTING3 :=
  nae3SatToSetSplittingLe3.comp setSplittingLe3ToSetSplitting3

end Hardness

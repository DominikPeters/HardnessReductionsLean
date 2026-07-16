import HardnessReductions.Problems.Graph
import HardnessReductions.Reductions.IndepSetVertexCover

/-!
# Vertex Cover → Independent Set

The complementation argument in the reverse direction: `G` has a vertex cover
of size `≤ k` iff it has an independent set of size `≥ n - k` (where
`n = |V|`).

In pleasant contrast to the Independent Set → Vertex Cover direction, the map
`(G, k) ↦ (G, n - k)` with `ℕ` truncated subtraction is correct *without* any
case split: for an out-of-range threshold `k > n` both sides are trivially
yes-instances (`Finset.univ` is a vertex cover of size `n ≤ k`, and `∅` is an
independent set of size `0 ≥ n - k = 0`), so no fixed no-instance is needed.
-/

namespace Hardness

open SimpleGraph

/-- The mathematical content: `G` has a vertex cover of size `≤ k` iff it has
an independent set of size `≥ n - k` (truncated subtraction), with no side
condition on `k`. For `k ≤ n` this is complementation
(`exists_indepSet_iff_exists_vertexCover` at threshold `n - k`, using
`n - (n - k) = k`); for `k > n` both sides hold trivially. -/
theorem exists_vertexCover_iff_exists_indepSet {V : Type} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    (∃ c : Finset V, G.IsVertexCover ↑c ∧ c.card ≤ k) ↔
      (∃ s : Finset V, G.IsIndepSet ↑s ∧ Fintype.card V - k ≤ s.card) := by
  by_cases h : k ≤ Fintype.card V
  · have hsub : Fintype.card V - (Fintype.card V - k) = k := by omega
    have hiff := exists_indepSet_iff_exists_vertexCover G (Fintype.card V - k)
      (Nat.sub_le _ _)
    rw [hsub] at hiff
    exact hiff.symm
  · constructor
    · intro _
      refine ⟨∅, ?_, ?_⟩
      · rw [Finset.coe_empty]
        exact Set.pairwise_empty _
      · rw [Finset.card_empty]
        omega
    · intro _
      refine ⟨Finset.univ, ?_, ?_⟩
      · rw [Finset.coe_univ]
        exact isVertexCover_univ
      · rw [Finset.card_univ]
        omega

/-- VERTEX COVER reduces to INDEPENDENT SET via `k ↦ n - k`. Unlike the
reverse direction (`indepSetToVertexCover`), no case split and no fixed
no-instance are needed: truncated subtraction happens to be correct for
out-of-range thresholds as well. -/
def vertexCoverToIndepSet : VERTEX_COVER ⟶ᵣ INDEPENDENT_SET where
  map x := { x with k := Fintype.card x.V - x.k }
  correct x := exists_vertexCover_iff_exists_indepSet x.G x.k

end Hardness

import HardnessReductions.Graph.IndepSet
import HardnessReductions.Graph.VertexCover

/-!
# Independent Set → Vertex Cover

The classic complementation argument: `G` has an independent set of size `≥ k`
iff it has a vertex cover of size `≤ n - k` (where `n = |V|`).

This reduction is the smallest example where the instance map is not a pure
"rewrite": it needs arithmetic (`k ↦ n - k`) and a case split, because for
`k > n` the map `k ↦ n - k` (truncated subtraction) would be *wrong*: the
source instance is a trivial no-instance, but e.g. an edgeless graph with
threshold `n - k = 0` would be a yes-instance of VERTEX COVER. We therefore
send invalid thresholds to a fixed no-instance.
-/

namespace Hardness

open SimpleGraph

/-- A fixed no-instance of VERTEX COVER: the complete graph on `Bool`
(one edge) with threshold `0`. -/
def vcNoInstance : GraphThresholdInstance :=
  { V := Bool, G := ⊤, k := 0 }

theorem not_vertexCover_vcNoInstance : ¬ VERTEX_COVER vcNoInstance := by
  change ¬ ∃ s : Finset Bool, (⊤ : SimpleGraph Bool).IsVertexCover ↑s ∧ s.card ≤ 0
  rintro ⟨s, hs, hcard⟩
  have hs' : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  subst hs'
  rw [Finset.coe_empty, isVertexCover_empty] at hs
  exact top_ne_bot hs

/-- The mathematical content: for a valid threshold `k ≤ n`, independent sets
of size `≥ k` correspond to vertex covers of size `≤ n - k` by
complementation. -/
theorem exists_indepSet_iff_exists_vertexCover {V : Type} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : k ≤ Fintype.card V) :
    (∃ s : Finset V, G.IsIndepSet ↑s ∧ k ≤ s.card) ↔
      (∃ c : Finset V, G.IsVertexCover ↑c ∧ c.card ≤ Fintype.card V - k) := by
  classical
  constructor
  · rintro ⟨s, hs, hcard⟩
    refine ⟨sᶜ, ?_, ?_⟩
    · rw [Finset.coe_compl]
      exact isVertexCover_compl.mpr hs
    · rw [Finset.card_compl]
      omega
  · rintro ⟨c, hc, hcard⟩
    have hle : c.card ≤ Fintype.card V := Finset.card_le_univ c
    refine ⟨cᶜ, ?_, ?_⟩
    · rw [Finset.coe_compl]
      exact isIndepSet_compl_iff_isVertexCover.mpr hc
    · rw [Finset.card_compl]
      omega

/-- INDEPENDENT SET reduces to VERTEX COVER via `k ↦ n - k`. -/
def indepSetToVertexCover : INDEPENDENT_SET ⟶ᵣ VERTEX_COVER where
  map x :=
    if x.k ≤ Fintype.card x.V then
      { x with k := Fintype.card x.V - x.k }
    else
      vcNoInstance
  correct x := by
    by_cases h : x.k ≤ Fintype.card x.V
    · rw [if_pos h]
      exact exists_indepSet_iff_exists_vertexCover x.G x.k h
    · rw [if_neg h]
      constructor
      · rintro ⟨s, _, hk⟩
        exact absurd (hk.trans (Finset.card_le_univ s)) h
      · intro hvc
        exact absurd hvc not_vertexCover_vcNoInstance

end Hardness

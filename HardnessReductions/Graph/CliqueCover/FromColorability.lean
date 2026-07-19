import HardnessReductions.Graph.CliqueCover
import HardnessReductions.Graph.Colorability3.FromSat

/-!
# K-Colorability → Clique cover

The complement construction. A clique of `Gᶜ` is an independent set of `G`, so
splitting `Gᶜ` into `k` cliques is splitting `G` into `k` independent sets,
which is colouring `G` with `k` colours. The instance map complements the
graph and leaves the threshold alone; the whole argument is
`cliqueCoverable_iff_colorable_compl` plus `compl_compl`.

The source is *unrestricted* K-COLORABILITY, not 3-COLORABILITY, because that
is what the construction actually proves: the threshold passes through
untouched, so the reduction is faithful for every `k` at once. Hardness from
3-COLORABILITY and from SAT then follows by composing with the reductions
already in the catalog, which is the last section here.
-/

namespace Hardness

open SimpleGraph

/-- The instance produced by the reduction: complement the graph, keep the
threshold. -/
def colorToCliqueCoverInstance (x : GraphThresholdInstance) : GraphThresholdInstance where
  V := x.V
  G := x.Gᶜ
  k := x.k

/-- **The mathematical content of the reduction**: a graph is `n`-colourable
exactly when its complement has a clique cover of size `n`. -/
theorem colorable_iff_cliqueCoverable_compl {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    G.Colorable n ↔ CliqueCoverable Gᶜ n := by
  rw [cliqueCoverable_iff_colorable_compl, compl_compl]

/-- **K-COLORABILITY reduces to CLIQUE COVER.** -/
def colorabilityToCliqueCover : GRAPH_COLORABILITY ⟶ᵣ GRAPH_CLIQUE_COVER where
  map := colorToCliqueCoverInstance
  correct x := colorable_iff_cliqueCoverable_compl x.G x.k

/-! ### Derived hardness

The catalog's usual starting points, by composition. -/

/-- 3-COLORABILITY reduces to CLIQUE COVER, through the palette weakening. -/
def threeColorToCliqueCover : GRAPH_3_COLORABILITY ⟶ᵣ GRAPH_CLIQUE_COVER :=
  threeColorToColorability.comp colorabilityToCliqueCover

/-- SAT reduces to CLIQUE COVER. -/
def satToCliqueCover : SAT ⟶ᵣ GRAPH_CLIQUE_COVER :=
  satToColorability.comp colorabilityToCliqueCover

end Hardness

import HardnessReductions.Graph.SubgraphIsomorphism
import HardnessReductions.Graph.Clique

/-!
# Clique → Subgraph Isomorphism

Cook's reduction: ask for the complete graph. `(G, k)` becomes the pair
`(G, K_k)`, and a `k`-clique of `G` is exactly an injective homomorphism
`K_k → G` — the pattern's every pair of distinct vertices is an edge, so
preserving edges *is* pairwise adjacency of the image, and injectivity is
what turns "an image of `k` vertices" into "`k` vertices".

The mathematical content is stated for an arbitrary complete pattern
(`exists_clique_iff_exists_injHom`): the hypothesis is that the pattern's
adjacency is disequality and that it has `k` vertices, never that it is
literally `⊤` on `Fin k`. The certificate needs exactly that slack, because a
program cannot emit `k` vertices from a binary `k`; it builds the pattern out
of a prefix of the host's own vertex list instead (`FromClique/Certified.lean`).
-/

namespace Hardness

/-- **The mathematical content of the reduction**: a graph has `k` pairwise
adjacent vertices iff it admits an injective homomorphism from a complete
graph on `k` vertices. -/
theorem exists_clique_iff_exists_injHom {V W : Type*} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    (hH : ∀ u v : W, H.Adj u v ↔ u ≠ v) (hcard : Fintype.card W = k) :
    (∃ s : Finset V, G.IsClique ↑s ∧ k ≤ s.card) ↔
      ∃ f : W → V, Function.Injective f ∧ ∀ u v : W, H.Adj u v → G.Adj (f u) (f v) := by
  constructor
  · rintro ⟨s, hs, hk⟩
    have hle : Fintype.card W ≤ Fintype.card {x // x ∈ s} := by
      rw [hcard, Fintype.card_coe]
      exact hk
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun w ↦ (g w : V), fun a b hab ↦ g.injective (Subtype.ext hab), fun u v huv ↦ ?_⟩
    exact hs (g u).2 (g v).2 fun hc ↦ (hH u v).mp huv (g.injective (Subtype.ext hc))
  · rintro ⟨f, hinj, hf⟩
    classical
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rintro a ha b hb hab
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact hf u v ((hH u v).mpr fun hc ↦ hab (congrArg f hc))
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]

/-- The instance produced by the reduction: the input graph as host, the
complete graph on `k` vertices as pattern. -/
def cliqueToSubgraphIsoInstance (x : GraphThresholdInstance) : GraphPairInstance where
  host := x.forgetThreshold
  pattern := { V := Fin x.k, G := ⊤ }

/-- **CLIQUE reduces to SUBGRAPH ISOMORPHISM.** -/
def cliqueToSubgraphIso : CLIQUE ⟶ᵣ SUBGRAPH_ISOMORPHISM where
  map := cliqueToSubgraphIsoInstance
  correct x :=
    exists_clique_iff_exists_injHom x.G (⊤ : SimpleGraph (Fin x.k)) x.k
      (fun _ _ ↦ Iff.rfl) (Fintype.card_fin x.k)

end Hardness

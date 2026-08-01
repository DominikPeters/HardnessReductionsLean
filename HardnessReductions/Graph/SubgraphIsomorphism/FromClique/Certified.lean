import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.SubgraphIsomorphism.Encoding
import HardnessReductions.Graph.SubgraphIsomorphism.FromClique

/-!
# Clique → Subgraph Isomorphism, certified

The abstract reduction sends `(G, k)` to the pair `(G, K_k)`
(`Graph/SubgraphIsomorphism/FromClique.lean`). A program cannot copy that map
literally: `k` arrives in binary, and emitting `k` vertices from it would be
exponential in the bit-charged size model — which is why the language has no
`range` and why every list a program produces is built out of lists it was
given.

The pattern's vertex list is therefore cut from the *host's* own vertex list:
the positions below `k`, which is the enumerate–filter idiom
(`Code.filterEnv`, as in `Code.powEnum`'s prefix). That list has length
`min k n`, so the construction is faithful only while `k ≤ n` — and this is a
branching certificate, sending `k > n` to a fixed no-instance rather than
truncating the pattern (the `pad3` discipline: collapse the out-of-range case).
The branch is honest because a graph on `n` vertices has no clique of size
`k > n`, so the source instance is a no-instance there too.

The pattern's edges are then every ordered pair of distinct positions of that
list — a `Code.cross` of its index list with itself, filtered by disequality —
which decodes to a complete graph, and `exists_clique_iff_exists_injHom` is
stated for exactly that hypothesis (adjacency is disequality, `k` vertices)
rather than for `⊤` on `Fin k`.
-/

namespace Hardness
namespace Cert

namespace CliqueToSubgraphIsoCode

/-! ## The pattern graph -/

/-- Keep-test on `(k, i)`: a position survives when it is below the threshold.
The strict-prefix test of `Code.prefixTest`, on a bare position rather than on
an enumerated element. -/
def belowTest : Code (.pair .nat .nat) .bool := .comp Code.swap Code.natLt

theorem belowTest_eval (k i : ℕ) : belowTest.eval (k, i) = decide (i < k) := by
  have h : belowTest.eval (k, i) = Code.natLt.eval (i, k) := rfl
  rw [h, natLt_eval]

/-- Disequality of a pair of positions, as a proposition. -/
theorem natNe_eval_true (a b : ℕ) : Code.natNe.eval (a, b) = true ↔ a ≠ b := by
  have h : Code.natNe.eval (a, b) = !decide (a = b) := rfl
  rw [h, Bool.not_eq_true', decide_eq_false_iff_not]

/-- **The pattern's vertex list**: the host's positions below the threshold.
Built by filtering a list the program was handed, never by counting up to a
binary number. -/
def patVertices : Code GraphTy (.list .nat) :=
  .comp (.pair gThreshold positions) (Code.filterEnv belowTest)

theorem patVertices_eval (x : GraphTy.denote) :
    patVertices.eval x = (List.range x.1.length).filter fun i ↦ decide (i < x.2.2) := by
  have h : patVertices.eval x =
      (Code.filterEnv belowTest).eval (x.2.2, positions.eval x) := rfl
  rw [h, filterEnv_eval, positions_eval]
  exact congrArg (fun p ↦ List.filter p (List.range x.1.length))
    (funext fun i ↦ belowTest_eval x.2.2 i)

/-- The pattern has `min k n` vertices — so exactly `k` of them on the branch
the construction is used on. -/
theorem length_patVertices_eval (x : GraphTy.denote) :
    (patVertices.eval x).length = min x.2.2 x.1.length := by
  rw [patVertices_eval, ← List.countP_eq_length_filter, countP_range_lt]

/-- **The pattern's edge list**: every ordered pair of distinct positions of
the pattern's vertex list. -/
def patEdges : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair (.comp patVertices Code.indices) (.comp patVertices Code.indices))
    (.comp Code.cross (.listFilter Code.natNe))

theorem mem_patEdges_eval (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ patEdges.eval x ↔
      a < (patVertices.eval x).length ∧ b < (patVertices.eval x).length ∧ a ≠ b := by
  have h : patEdges.eval x =
      ((Code.cross (σ := .nat) (τ := .nat)).eval
        (Code.indices.eval (patVertices.eval x), Code.indices.eval (patVertices.eval x))).filter
        fun q ↦ Code.natNe.eval q := rfl
  rw [h, List.mem_filter, mem_cross_eval, indices_eval, natNe_eval_true]
  simp only [List.mem_range]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- The pattern half of the output: its vertex list, its edge list, and a junk
threshold (the pair encoding ignores both halves' thresholds). -/
def patHalf : Code GraphTy GraphTy :=
  .pair patVertices (.pair patEdges (.const .nat 0))

/-- **The decoded pattern is complete**: distinct positions are adjacent. -/
theorem patHalf_adj (x : GraphTy.denote) (u v : Fin (patVertices.eval x).length) :
    (decodeGraph (patHalf.eval x)).G.Adj u v ↔ u ≠ v := by
  rw [decodeGraph_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, Or.inl ?_⟩⟩
  exact (mem_patEdges_eval x u.val v.val).mpr
    ⟨u.isLt, v.isLt, fun hc ↦ hne (Fin.val_injective hc)⟩

/-! ## The branch -/

/-- The branch condition: does the threshold fit inside the host's vertex
list? -/
def fitsTest : Code GraphTy .bool := .comp (.pair gThreshold gNumVertices) .natLe

theorem fitsTest_eval_true (x : GraphTy.denote) :
    fitsTest.eval x = true ↔ x.2.2 ≤ x.1.length := by
  have h : fitsTest.eval x = decide (x.2.2 ≤ x.1.length) := rfl
  rw [h, decide_eq_true_iff]

/-- The fixed no-instance the out-of-range branch lands on: a one-vertex
pattern and an empty host, which nothing injects into. -/
def noPairInstance : GraphPairTy.denote := (([], ([], 0)), ([0], ([], 0)))

theorem not_subgraphIso_noPairInstance :
    ¬ Concrete.SUBGRAPH_ISOMORPHISM noPairInstance := by
  intro h
  obtain ⟨f, -, -⟩ := (Concrete.subgraphIso_iff noPairInstance).mp h
  exact (f ⟨0, Nat.zero_lt_one⟩).elim0

/-- Beyond the host's vertex count there is no clique: the branch discards
only no-instances. -/
theorem not_clique_of_lt (x : GraphTy.denote) (h : x.1.length < x.2.2) :
    ¬ Concrete.CLIQUE x := by
  have hC : Concrete.CLIQUE x ↔
      ∃ s : Finset (decodeGraph x).V, (decodeGraph x).G.IsClique ↑s ∧ x.2.2 ≤ s.card := Iff.rfl
  rw [hC]
  rintro ⟨s, -, hk⟩
  have hcard : Fintype.card (decodeGraph x).V = x.1.length := Fintype.card_fin _
  have hs := Finset.card_le_univ s
  rw [hcard] at hs
  exact absurd (hk.trans hs) (Nat.not_le.mpr h)

/-! ## The program -/

/-- **The instance map as a program**: keep the input as the host graph, and
pair it with the complete graph on the host's first `k` positions — unless `k`
exceeds the vertex count, in which case emit the fixed no-instance. By the
generic theorem it is polynomial-cost and polynomial-size with no further
proof. -/
def cliqueToSubgraphIsoCode : Code GraphTy GraphPairTy :=
  .branch fitsTest (.pair .id patHalf) (.const GraphPairTy noPairInstance)

/-- A triangle asked for a `2`-clique: the pattern is `K₂` on the host's first
two positions. -/
example : cliqueToSubgraphIsoCode.eval ([7, 8, 9], ([(0, 1), (1, 2), (0, 2)], 2)) =
    (([7, 8, 9], ([(0, 1), (1, 2), (0, 2)], 2)), ([0, 1], ([(0, 1), (1, 0)], 0))) := by rfl

/-- A threshold above the vertex count: the fixed no-instance. -/
example : cliqueToSubgraphIsoCode.eval ([7, 8], ([(0, 1)], 5)) = noPairInstance := by rfl

theorem eval_of_fits (x : GraphTy.denote) (h : x.2.2 ≤ x.1.length) :
    cliqueToSubgraphIsoCode.eval x = (x, patHalf.eval x) :=
  branch_eval_true _ _ ((fitsTest_eval_true x).mpr h)

theorem eval_of_not_fits (x : GraphTy.denote) (h : ¬ x.2.2 ≤ x.1.length) :
    cliqueToSubgraphIsoCode.eval x = noPairInstance :=
  branch_eval_false _ _
    (Bool.eq_false_iff.mpr fun hc ↦ h ((fitsTest_eval_true x).mp hc))

end CliqueToSubgraphIsoCode

open CliqueToSubgraphIsoCode

/-! ## Correctness -/

/-- **The program is a correct CLIQUE → SUBGRAPH ISOMORPHISM reduction on
concrete instances.** On the fitting branch the decoded pattern is complete on
`k` vertices, so `exists_clique_iff_exists_injHom` applies; on the other branch
both sides are false. -/
theorem cliqueToSubgraphIsoCode_correct (x : GraphTy.denote) :
    Concrete.CLIQUE x ↔ Concrete.SUBGRAPH_ISOMORPHISM (cliqueToSubgraphIsoCode.eval x) := by
  have hC : Concrete.CLIQUE x ↔
      ∃ s : Finset (decodeGraph x).V, (decodeGraph x).G.IsClique ↑s ∧ x.2.2 ≤ s.card := Iff.rfl
  by_cases hfit : x.2.2 ≤ x.1.length
  · have hcard : Fintype.card (Fin (patVertices.eval x).length) = x.2.2 := by
      rw [Fintype.card_fin, length_patVertices_eval, Nat.min_eq_left hfit]
    rw [hC, eval_of_fits x hfit, Concrete.subgraphIso_iff]
    exact exists_clique_iff_exists_injHom (decodeGraph x).G
      (decodeGraph (patHalf.eval x)).G x.2.2 (patHalf_adj x) hcard
  · rw [eval_of_not_fits x hfit]
    exact iff_of_false (not_clique_of_lt x (Nat.not_le.mp hfit)) not_subgraphIso_noPairInstance

/-- **The bridged reduction**: CLIQUE → SUBGRAPH ISOMORPHISM, certified. -/
def cliqueToSubgraphIsoCertified :
    CertifiedReduction Concrete.CLIQUE Concrete.SUBGRAPH_ISOMORPHISM where
  code := cliqueToSubgraphIsoCode
  correct := cliqueToSubgraphIsoCode_correct

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.CLIQUE ⟶ᵣ Concrete.SUBGRAPH_ISOMORPHISM :=
  cliqueToSubgraphIsoCertified.toReduction

end Cert
end Hardness

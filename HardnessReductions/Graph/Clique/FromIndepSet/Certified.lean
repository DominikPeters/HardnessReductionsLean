import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.Clique.FromIndepSet
import HardnessReductions.Graph.IndepSet.FromClique

/-!
# Independent Set ↔ Clique, certified

The two complement-graph reductions as programs of the builder language.
Complementation is an involution on decoded graphs, so a *single* program
`complementCode` — complement the edge list, keep the vertex list and the
threshold — certifies both directions:
`isToCliqueCertified : Concrete.INDEPENDENT_SET → Concrete.CLIQUE` and
`cliqueToIsCertified : Concrete.CLIQUE → Concrete.INDEPENDENT_SET`.

The edge-membership test `memEdge` and the vertex-position list `positions`
come from the shared graph-encoding toolkit (`Graph/Encoding.lean`). The
complement edge list is the cross product of the position list with itself,
filtered — via the keep-or-drop `branch`/`listJoin` idiom, since
`listFilter`'s predicate cannot see the environment carrying the edge list —
down to the pairs `(i, j)` with `i ≠ j` that are non-edges of the input in
both orientations.

Correctness reuses mathlib's `isClique_compl` / `isIndepSet_compl`, exactly as
the abstract reductions do (`Graph/Clique/FromIndepSet.lean`,
`Graph/IndepSet/FromClique.lean`); the bridge is the decoding lemma
`decodeGraph_complementCode_G`: the decoded output graph is the complement of
the decoded input graph.
-/

namespace Hardness
namespace Cert

open SimpleGraph

namespace ComplementCode

/-! ## The complement edge list -/

/-- Swap the two components of an index pair. -/
def natSwap : Code (.pair .nat .nat) (.pair .nat .nat) := .pair .snd .fst

/-- The keep-test on `(es, (i, j))`: the two positions are distinct and
`(i, j)` is a non-edge of `es` in both orientations. -/
def keep : Code (.pair (.list (.pair .nat .nat)) (.pair .nat .nat)) .bool :=
  .comp
    (.pair (.comp .snd Code.natNe)
      (.comp
        (.comp (.pair (.comp (.pair .snd .fst) memEdge)
                      (.comp (.pair (.comp .snd natSwap) .fst) memEdge)) .boolOr)
        .boolNot))
    .boolAnd

/-- The keep-test, decoded to a proposition. -/
theorem keep_eval_true (es : List (ℕ × ℕ)) (q : ℕ × ℕ) :
    keep.eval (es, q) = true ↔ q.1 ≠ q.2 ∧ q ∉ es ∧ (q.2, q.1) ∉ es := by
  have h : keep.eval (es, q) =
      ((!decide (q.1 = q.2)) &&
        !(memEdge.eval (q, es) || memEdge.eval ((q.2, q.1), es))) := rfl
  rw [h, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, memEdge_eval_false, memEdge_eval_false]

/-- Keep-or-drop: emit the singleton `[(i, j)]` when the keep-test passes,
nothing otherwise. The filter-with-environment idiom: `listFilter`'s predicate
cannot see the environment carrying the edge list, so filtering is a mapped
`branch` producing `[q]` or `[]`, flattened by the caller. -/
def keepOrDrop :
    Code (.pair (.list (.pair .nat .nat)) (.pair .nat .nat)) (.list (.pair .nat .nat)) :=
  .branch keep (.comp .snd .listSingle) (.const (.list (.pair .nat .nat)) [])

/-- The complement edge list: every pair of distinct vertex positions that is
a non-edge of the input in both orientations, enumerated by the cross product
of the position list with itself, kept-or-dropped, and flattened. -/
def complEdges : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair gEdges (.comp (.pair positions positions) Code.cross))
    (.comp (.listMapEnv keepOrDrop) .listJoin)

/-- Membership in the complement edge list: `(i, j)` occurs iff both positions
are in range, distinct, and non-adjacent in the input in both orientations. -/
theorem mem_complEdges_eval (x : GraphTy.denote) (i j : ℕ) :
    (i, j) ∈ complEdges.eval x ↔
      i < x.1.length ∧ j < x.1.length ∧ i ≠ j ∧ (i, j) ∉ x.2.1 ∧ (j, i) ∉ x.2.1 := by
  have h : complEdges.eval x =
      (((Code.cross (σ := .nat) (τ := .nat)).eval (positions.eval x, positions.eval x)).map
        fun q ↦ if keep.eval (x.2.1, q) = true then [q] else []).flatten := rfl
  rw [h, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hq⟩
    obtain ⟨q, hqmem, rfl⟩ := List.mem_map.mp hL
    have hq' : (i, j) ∈ if keep.eval (x.2.1, q) = true then [q] else [] := hq
    by_cases hk : keep.eval (x.2.1, q) = true
    · rw [if_pos hk] at hq'
      obtain rfl : (i, j) = q := List.mem_singleton.mp hq'
      obtain ⟨h1, h2⟩ := (mem_cross_eval _ _ _).mp hqmem
      rw [mem_positions_eval] at h1 h2
      obtain ⟨hne, hm1, hm2⟩ := (keep_eval_true x.2.1 (i, j)).mp hk
      exact ⟨h1, h2, hne, hm1, hm2⟩
    · rw [if_neg hk] at hq'
      simp at hq'
  · rintro ⟨hi, hj, hne, hm1, hm2⟩
    have hkeep : keep.eval (x.2.1, (i, j)) = true :=
      (keep_eval_true x.2.1 (i, j)).mpr ⟨hne, hm1, hm2⟩
    refine ⟨[(i, j)], List.mem_map.mpr ⟨(i, j), ?_, ?_⟩, List.mem_singleton.mpr rfl⟩
    · exact (mem_cross_eval _ _ _).mpr
        ⟨(mem_positions_eval x i).mpr hi, (mem_positions_eval x j).mpr hj⟩
    · exact if_pos hkeep

end ComplementCode

open ComplementCode

/-! ## The program -/

/-- The complement-graph instance map as a single program: keep the vertex
list and the threshold, complement the edge list. Complementation is an
involution of decoded graphs, so this one program certifies both reduction
directions. By the generic theorem it is polynomial-cost and polynomial-size
with no further proof. -/
def complementCode : Code GraphTy GraphTy :=
  .pair gVertices (.pair complEdges gThreshold)

/-- Two vertices joined by an edge: the complement has no edges. -/
example : complementCode.eval ([5, 7], ([(0, 1)], 2)) = ([5, 7], ([], 2)) := by rfl

/-- Two isolated vertices: the complement joins them (in both index orders). -/
example : complementCode.eval ([5, 7], ([], 2)) = ([5, 7], ([(0, 1), (1, 0)], 2)) := by rfl

/-- An edge `0 — 1` plus an isolated vertex `2`: the complement joins `2` to
both others; the input edge is excluded in both orientations. -/
example : complementCode.eval ([5, 7, 9], ([(0, 1)], 1)) =
    ([5, 7, 9], ([(0, 2), (1, 2), (2, 0), (2, 1)], 1)) := by rfl

/-! ## Decoding the output -/

/-- Adjacency in the decoded output graph is complement adjacency in the
decoded input graph. (The vertex list passes through `complementCode`
untouched, so both graphs live on `Fin x.1.length`.) -/
theorem decodeGraph_complementCode_adj (x : GraphTy.denote) (a b : Fin x.1.length) :
    (decodeGraph (complementCode.eval x)).G.Adj a b ↔
      a ≠ b ∧ ¬(decodeGraph x).G.Adj a b := by
  have hL : (decodeGraph (complementCode.eval x)).G.Adj a b ↔
      a ≠ b ∧ ((a.val, b.val) ∈ complEdges.eval x ∨ (b.val, a.val) ∈ complEdges.eval x) :=
    Iff.rfl
  have hR : (decodeGraph x).G.Adj a b ↔
      a ≠ b ∧ ((a.val, b.val) ∈ x.2.1 ∨ (b.val, a.val) ∈ x.2.1) := Iff.rfl
  rw [hL, hR]
  constructor
  · rintro ⟨hab, hor⟩
    refine ⟨hab, fun hadj ↦ ?_⟩
    rcases hor with hm | hm <;> rw [mem_complEdges_eval] at hm
    · exact hadj.2.elim hm.2.2.2.1 hm.2.2.2.2
    · exact hadj.2.elim hm.2.2.2.2 hm.2.2.2.1
  · rintro ⟨hab, hnadj⟩
    have hnm : ¬((a.val, b.val) ∈ x.2.1 ∨ (b.val, a.val) ∈ x.2.1) :=
      fun hmem ↦ hnadj ⟨hab, hmem⟩
    refine ⟨hab, Or.inl ?_⟩
    rw [mem_complEdges_eval]
    exact ⟨a.isLt, b.isLt, fun hv ↦ hab (Fin.val_injective hv),
      fun hm ↦ hnm (Or.inl hm), fun hm ↦ hnm (Or.inr hm)⟩

/-- **Decoding commutes with complementation**: the decoded output graph of
`complementCode` is the complement of the decoded input graph. -/
theorem decodeGraph_complementCode_G (x : GraphTy.denote) :
    (decodeGraph (complementCode.eval x)).G = (decodeGraph x).Gᶜ := by
  ext a b
  exact (decodeGraph_complementCode_adj x a b).trans
    (SimpleGraph.compl_adj (decodeGraph x).G a b).symm

/-! ## The certified reductions -/

/-- **The bridged reduction, one direction**: the program `complementCode` is
a correct INDEPENDENT SET → CLIQUE reduction on concrete instances. Polynomial
cost and size bounds come from the generic theorem
(`CertifiedReduction.cost_size_le`); correctness is mathlib's
`isClique_compl` through the decoding lemma `decodeGraph_complementCode_G`. -/
def isToCliqueCertified :
    CertifiedReduction Concrete.INDEPENDENT_SET Concrete.CLIQUE where
  code := complementCode
  correct := by
    intro x
    change (∃ s : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsIndepSet ↑s ∧ x.2.2 ≤ s.card) ↔
      ∃ s : Finset (decodeGraph (complementCode.eval x)).V,
        (decodeGraph (complementCode.eval x)).G.IsClique ↑s ∧ x.2.2 ≤ s.card
    rw [decodeGraph_complementCode_G x]
    exact exists_indepSet_iff_exists_clique_compl (decodeGraph x).G x.2.2

/-- **The bridged reduction, other direction**: the *same* program
`complementCode` is a correct CLIQUE → INDEPENDENT SET reduction on concrete
instances, by `isIndepSet_compl` through the same decoding lemma. -/
def cliqueToIsCertified :
    CertifiedReduction Concrete.CLIQUE Concrete.INDEPENDENT_SET where
  code := complementCode
  correct := by
    intro x
    change (∃ s : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsClique ↑s ∧ x.2.2 ≤ s.card) ↔
      ∃ s : Finset (decodeGraph (complementCode.eval x)).V,
        (decodeGraph (complementCode.eval x)).G.IsIndepSet ↑s ∧ x.2.2 ≤ s.card
    rw [decodeGraph_complementCode_G x]
    exact exists_clique_iff_exists_indepSet_compl (decodeGraph x).G x.2.2

/-- Sanity check: the certified reductions project to plain reductions. -/
example : Concrete.INDEPENDENT_SET ⟶ᵣ Concrete.CLIQUE :=
  isToCliqueCertified.toReduction

/-- Sanity check, the other direction. -/
example : Concrete.CLIQUE ⟶ᵣ Concrete.INDEPENDENT_SET :=
  cliqueToIsCertified.toReduction

end Cert
end Hardness

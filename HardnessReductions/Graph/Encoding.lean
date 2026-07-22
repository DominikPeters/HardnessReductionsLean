import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Clique
import HardnessReductions.Graph.IndepSet
import HardnessReductions.Graph.VertexCover
import HardnessReductions.Graph.VertexCover.BoundedDegree
import HardnessReductions.Graph.DominatingSet
import HardnessReductions.Graph.Colorability
import HardnessReductions.Graph.CliqueCover
import HardnessReductions.Graph.MaxCut
import HardnessReductions.Graph.HamiltonianCircuit
import HardnessReductions.Graph.HamiltonianPath

/-!
# Concrete encoding of graph instances

A concrete graph-with-threshold instance is `(vertices, (edges, k))` with an
explicit vertex list (the size-model discipline: isolated vertices count).

## Decoding discipline

Decoding must be **total**: every value of the concrete type means *some*
instance, so no well-formedness side conditions infect the reduction
statements. This forces a design decision, because ill-formed inputs
(duplicate vertex labels, out-of-range edges) have to mean something. We take
the vertices of a concrete instance `(vs, (es, k))` to be the *positions* of
the explicit vertex list (`Fin vs.length`) — so the list length is the domain
size, as the size-model discipline demands — and edges to be index pairs;
out-of-range or diagonal index pairs contribute no adjacencies. With entries
of `vs` mere labels, `Fintype.card = vs.length` holds by construction, which
is exactly what makes the arithmetic of programs like `isToVcCode` (which
computes `vs.length - k`) honest.
-/

namespace Hardness
namespace Cert

/-- Concrete graph-with-threshold instances: `(vertices, (edges, k))`. -/
abbrev GraphTy : Ty := .pair (.list .nat) (.pair (.list (.pair .nat .nat)) .nat)

/-- The vertex list of a concrete graph instance. -/
def gVertices : Code GraphTy (.list .nat) := .fst

/-- The edge list of a concrete graph instance. -/
def gEdges : Code GraphTy (.list (.pair .nat .nat)) := .comp .snd .fst

/-- The threshold of a concrete graph instance. -/
def gThreshold : Code GraphTy .nat := .comp .snd .snd

/-- The number of vertices of a concrete graph instance. -/
def gNumVertices : Code GraphTy .nat := .comp gVertices .listLen

/-! ### Derived utilities on graph encodings -/

/-- List-membership test for index pairs: is the sought pair among the edges?
The builder language deliberately has no membership primitive; it is derived:
map an equality test over the list (the sought pair riding in the
environment), filter, and test whether anything survived. -/
def memEdge : Code (.pair (.pair .nat .nat) (.list (.pair .nat .nat))) .bool :=
  .comp (.listMapEnv Code.natPairEq)
    (.comp (.listFilter .id) (.comp .listLen (.comp (.pair (.const .nat 1) .id) .natLe)))

example : memEdge.eval ((1, 2), [(0, 1), (1, 2)]) = true := by rfl
example : memEdge.eval ((2, 1), [(0, 1), (1, 2)]) = false := by rfl

/-- `memEdge` decides list membership. -/
theorem memEdge_eval_true (p : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    memEdge.eval (p, es) = true ↔ p ∈ es := by
  have h : memEdge.eval (p, es) =
      decide (1 ≤ ((es.map fun a ↦ Code.natPairEq.eval (p, a)).filter fun b ↦ b).length) := rfl
  rw [h, decide_eq_true_iff]
  clear h
  induction es with
  | nil => simp
  | cons q es ih =>
    simp only [List.map_cons, List.filter_cons, List.mem_cons]
    by_cases hpq : p = q
    · rw [if_pos ((natPairEq_eval_true p q).mpr hpq)]
      refine ⟨fun _ ↦ Or.inl hpq, fun _ ↦ ?_⟩
      rw [List.length_cons]
      exact Nat.le_add_left 1 _
    · rw [if_neg fun hc ↦ hpq ((natPairEq_eval_true p q).mp hc)]
      exact ih.trans ⟨Or.inr, fun hor ↦ hor.resolve_left hpq⟩

/-- `memEdge` decides non-membership. -/
theorem memEdge_eval_false (p : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    memEdge.eval (p, es) = false ↔ p ∉ es := by
  rw [← memEdge_eval_true p es]
  cases memEdge.eval (p, es) <;> simp

/-- The list of vertex positions `[0, …, n-1]` of a concrete graph instance
(labels are discarded: under the decoding, vertices are positions). -/
def positions : Code GraphTy (.list .nat) :=
  .comp gVertices (.comp .listEnum (.listMap .snd))

/-- The position list of a concrete graph instance is literally `range n`. -/
theorem positions_eval (x : GraphTy.denote) : positions.eval x = List.range x.1.length := by
  have h : positions.eval x = x.1.zipIdx.map Prod.snd := rfl
  rw [h]
  simp [List.zipIdx_map_snd, List.range_eq_range']

/-- Membership in the position list is exactly range membership. -/
theorem mem_positions_eval (x : GraphTy.denote) (i : ℕ) :
    i ∈ positions.eval x ↔ i < x.1.length := by
  rw [positions_eval, List.mem_range]

/-- Incidence test for a position `p` (threaded as environment) against a raw
index pair `(a, b)`: does the edge touch `p`? -/
def edgeTouchTest : Code (.pair .nat (.pair .nat .nat)) .bool :=
  .comp (.pair (.comp (.pair (.comp .snd .fst) .fst) .natEq)
               (.comp (.pair (.comp .snd .snd) .fst) .natEq)) .boolOr

/-- `edgeTouchTest` decides incidence of an edge with a position. -/
theorem edgeTouchTest_eval_true (p : ℕ) (q : ℕ × ℕ) :
    edgeTouchTest.eval (p, q) = true ↔ q.1 = p ∨ q.2 = p := by
  have h : edgeTouchTest.eval (p, q) = (decide (q.1 = p) || decide (q.2 = p)) := rfl
  rw [h, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-! ### The sanitized edge list

Decoding ignores out-of-range and diagonal index pairs, so a *program* that
builds a new graph out of the edges of its input must ignore exactly the same
junk — otherwise gadget vertices would be spawned for edges the decoded input
does not have. `goodEdges` is that sanitizer, shared by all gadget programs
that iterate over edges. -/

/-- Keep-test for a raw index pair `(a, b)` against the vertex count `n`
(threaded as environment): both endpoints in range and off the diagonal. -/
def keepGood : Code (.pair .nat (.pair .nat .nat)) .bool :=
  .comp
    (.pair
      (.comp (.pair (.comp (.pair .fst (.comp .snd .fst)) .natLe)
                    (.comp (.pair .fst (.comp .snd .snd)) .natLe)) (.comp .boolOr .boolNot))
      (.comp .snd Code.natNe))
    .boolAnd

/-- `keepGood` decides in-range non-diagonality (`a < n ↔ ¬ n ≤ a`, and the
negation of `n ≤ a ∨ n ≤ b` gives `a < n ∧ b < n`). -/
theorem keepGood_eval_true (n : ℕ) (q : ℕ × ℕ) :
    keepGood.eval (n, q) = true ↔ q.1 < n ∧ q.2 < n ∧ q.1 ≠ q.2 := by
  obtain ⟨a, b⟩ := q
  have h : keepGood.eval (n, (a, b)) =
      ((!(decide (n ≤ a) || decide (n ≤ b))) && (!decide (a = b))) := rfl
  rw [h, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_false_iff_not, decide_eq_false_iff_not,
    Nat.not_le, Nat.not_le]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- The sanitized edge list: the raw edges that name genuine adjacencies of the
decoded graph — in range and off the diagonal. Duplicates are *not* removed:
they are harmless, and removing them would need an equality test against an
accumulator. -/
def goodEdges : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair gNumVertices gEdges) (Code.filterEnv keepGood)

/-- Membership in `goodEdges`: exactly the raw edges that are in range and off
the diagonal. -/
theorem mem_goodEdges_eval (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ goodEdges.eval x ↔
      (a, b) ∈ x.2.1 ∧ a < x.1.length ∧ b < x.1.length ∧ a ≠ b := by
  have h : goodEdges.eval x = (Code.filterEnv keepGood).eval (x.1.length, x.2.1) := rfl
  rw [h, filterEnv_eval, List.mem_filter, keepGood_eval_true]

/-- The spec of `goodEdges` phrased on a pair. -/
theorem goodEdges_spec (x : GraphTy.denote) {p : ℕ × ℕ} (hp : p ∈ goodEdges.eval x) :
    p ∈ x.2.1 ∧ p.1 < x.1.length ∧ p.2 < x.1.length ∧ p.1 ≠ p.2 := by
  obtain ⟨a, b⟩ := p
  exact (mem_goodEdges_eval x a b).mp hp

/-- Decode a concrete graph instance `(vs, (es, k))`. Vertices are the
positions of `vs` (entries are mere labels; the list supplies the domain size),
edges are index pairs; junk (out-of-range, diagonal) pairs are ignored, so
decoding is total. -/
def decodeGraph (x : GraphTy.denote) : GraphThresholdInstance where
  V := Fin x.1.length
  G := SimpleGraph.fromRel fun i j ↦ (i.val, j.val) ∈ x.2.1
  k := x.2.2

/-- Adjacency in a decoded graph, unfolded: distinct positions joined by a raw
edge in either orientation. Every proof about a decoded graph starts by
unfolding `fromRel`; this lemma does it once and for all. -/
theorem decodeGraph_adj (x : GraphTy.denote) (u v : (decodeGraph x).V) :
    (decodeGraph x).G.Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ x.2.1 ∨ (v.val, u.val) ∈ x.2.1) := by
  rw [show (decodeGraph x).G = SimpleGraph.fromRel
    (fun i j : Fin x.1.length ↦ (i.val, j.val) ∈ x.2.1) from rfl, SimpleGraph.fromRel_adj]
  exact Iff.rfl

/-- An adjacency of the decoded graph, from a sanitized edge. -/
theorem adj_of_mem_goodEdges (x : GraphTy.denote) {q : ℕ × ℕ} (hq : q ∈ goodEdges.eval x)
    (h1 : q.1 < x.1.length) (h2 : q.2 < x.1.length) :
    (decodeGraph x).G.Adj ⟨q.1, h1⟩ ⟨q.2, h2⟩ := by
  obtain ⟨hmem, -, -, hne⟩ := goodEdges_spec x hq
  exact (decodeGraph_adj x _ _).mpr ⟨fun hh ↦ hne (congrArg Fin.val hh), Or.inl hmem⟩

/-- **Adjacency of the decoded graph, from the sanitized edge list**, read in
both orientations: the shape every gadget that copies its input's adjacencies
asks for. -/
theorem mem_goodEdges_or_iff (x : GraphTy.denote) (i j : Fin x.1.length) :
    ((i.val, j.val) ∈ goodEdges.eval x ∨ (j.val, i.val) ∈ goodEdges.eval x) ↔
      (decodeGraph x).G.Adj i j := by
  rw [mem_goodEdges_eval, mem_goodEdges_eval, decodeGraph_adj]
  constructor
  · rintro (⟨hm, -, -, hne⟩ | ⟨hm, -, -, hne⟩)
    · exact ⟨fun hc ↦ hne (congrArg Fin.val hc), Or.inl hm⟩
    · exact ⟨fun hc ↦ hne (congrArg Fin.val hc).symm, Or.inr hm⟩
  · rintro ⟨hne, hm | hm⟩
    · exact Or.inl ⟨hm, i.isLt, j.isLt, fun hc ↦ hne (Fin.val_injective hc)⟩
    · exact Or.inr ⟨hm, j.isLt, i.isLt, fun hc ↦ hne (Fin.val_injective hc).symm⟩

/-- A vertex cover of the decoded graph is exactly a set of positions meeting
every sanitized edge. -/
theorem isVertexCover_iff_goodEdges (x : GraphTy.denote) (c : Finset (decodeGraph x).V) :
    (decodeGraph x).G.IsVertexCover ↑c ↔
      ∀ q ∈ goodEdges.eval x, ∀ (h1 : q.1 < x.1.length) (h2 : q.2 < x.1.length),
        (⟨q.1, h1⟩ : (decodeGraph x).V) ∈ c ∨ (⟨q.2, h2⟩ : (decodeGraph x).V) ∈ c := by
  constructor
  · intro hc q hq h1 h2
    exact hc (adj_of_mem_goodEdges x hq h1 h2)
  · intro hgood i j hadj
    rw [decodeGraph_adj] at hadj
    obtain ⟨hne, hor⟩ := hadj
    have hne' : i.1 ≠ j.1 := fun hh ↦ hne (Fin.val_injective hh)
    rcases hor with hm | hm
    · have hq : (i.1, j.1) ∈ goodEdges.eval x :=
        (mem_goodEdges_eval x i.1 j.1).mpr ⟨hm, i.isLt, j.isLt, hne'⟩
      have hres := hgood _ hq i.isLt j.isLt
      rw [Finset.mem_coe, Finset.mem_coe]
      exact hres
    · have hq : (j.1, i.1) ∈ goodEdges.eval x :=
        (mem_goodEdges_eval x j.1 i.1).mpr ⟨hm, j.isLt, i.isLt, hne'.symm⟩
      have hres := hgood _ hq j.isLt i.isLt
      rw [Finset.mem_coe, Finset.mem_coe]
      exact hres.symm

/-- Dominating sets of a decoded graph, with the vertex type unfolded to `Fin`:
the `∀ v` of `IsDominatingSet` ranges over the opaque `.V`, which blocks
`Fin`-valued reasoning about positions; this restatement unblocks it. -/
theorem isDominatingSet_iff_fin (x : GraphTy.denote) (d : Finset (decodeGraph x).V) :
    IsDominatingSet (decodeGraph x).G d ↔
      ∀ v : Fin x.1.length, ∃ w : Fin x.1.length,
        w ∈ d ∧ (w = v ∨ (decodeGraph x).G.Adj w v) := by
  constructor <;> exact fun hd v ↦ hd v

/-! ### Complementation

Complementing a graph is a whole reduction on its own (INDEPENDENT SET ↔
CLIQUE) and a step inside others (K-COLORABILITY → CLIQUE COVER), so the
program lives here rather than in any one annex.

The complement edge list is the cross product of the position list with
itself, filtered — via the keep-or-drop `branch`/`listJoin` idiom, since
`listFilter`'s predicate cannot see the environment carrying the edge list —
down to the pairs `(i, j)` with `i ≠ j` that are non-edges of the input in
both orientations. `decodeGraph_complementCode_G` is the lemma every client
uses: decoding commutes with complementation. -/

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

namespace Concrete

/-- CLIQUE on concrete graph instances. -/
def CLIQUE : Problem GraphTy.denote :=
  Hardness.CLIQUE.comap decodeGraph

/-- INDEPENDENT SET on concrete graph instances. -/
def INDEPENDENT_SET : Problem GraphTy.denote :=
  Hardness.INDEPENDENT_SET.comap decodeGraph

/-- VERTEX COVER on concrete graph instances. -/
def VERTEX_COVER : Problem GraphTy.denote :=
  Hardness.VERTEX_COVER.comap decodeGraph

/-- VERTEX COVER on graphs of maximum degree at most three, on concrete graph
instances. -/
def VERTEX_COVER_DEG3 : Problem GraphTy.denote :=
  Hardness.VERTEX_COVER_DEG3.comap decodeGraph

/-- DOMINATING SET on concrete graph instances. -/
def DOMINATING_SET : Problem GraphTy.denote :=
  Hardness.DOMINATING_SET.comap decodeGraph

/-- GRAPH K-COLORABILITY on concrete graph instances. The threshold field of
the decoded instance carries the number of colours, so the same `decodeGraph`
serves — the `SetSystemInstance` situation, one encoding for several questions
about one Garey–Johnson instance. -/
def GRAPH_COLORABILITY : Problem GraphTy.denote :=
  Hardness.GRAPH_COLORABILITY.comap decodeGraph

/-- GRAPH 3-COLORABILITY on concrete graph instances. -/
def GRAPH_3_COLORABILITY : Problem GraphTy.denote :=
  Hardness.GRAPH_3_COLORABILITY.comap decodeGraph

/-- GRAPH CLIQUE COVER on concrete graph instances. -/
def GRAPH_CLIQUE_COVER : Problem GraphTy.denote :=
  Hardness.GRAPH_CLIQUE_COVER.comap decodeGraph

/-- SIMPLE MAX CUT on concrete graph instances. -/
def SIMPLE_MAX_CUT : Problem GraphTy.denote :=
  Hardness.SIMPLE_MAX_CUT.comap decodeGraph

/-- HAMILTONIAN CIRCUIT on concrete graph instances. The problem is
thresholdless, so the decoder is `decodeGraph` with its threshold coordinate
forgotten — the junk-tolerance convention of the concrete layer, applied to a
whole coordinate rather than to malformed entries. -/
def HAMILTONIAN_CIRCUIT : Problem GraphTy.denote :=
  Hardness.HAMILTONIAN_CIRCUIT.comap fun y ↦ (decodeGraph y).forgetThreshold

/-- HAMILTONIAN PATH on concrete graph instances — thresholdless, like
HAMILTONIAN CIRCUIT. -/
def HAMILTONIAN_PATH : Problem GraphTy.denote :=
  Hardness.HAMILTONIAN_PATH.comap fun y ↦ (decodeGraph y).forgetThreshold

/-- Unfolding of `Concrete.VERTEX_COVER_DEG3`: the degree bound on the decoded
graph, and a cover within the threshold read off the concrete instance. -/
theorem vertexCoverDeg3_iff (y : GraphTy.denote) :
    VERTEX_COVER_DEG3 y ↔
      (∀ v : (decodeGraph y).V, (decodeGraph y).G.degree v ≤ 3) ∧
        ∃ s : Finset (decodeGraph y).V,
          (decodeGraph y).G.IsVertexCover ↑s ∧ s.card ≤ (decodeGraph y).k :=
  Iff.rfl

/-- Unfolding of `Concrete.GRAPH_3_COLORABILITY`: the threshold read off the
concrete instance, and colourability of the decoded graph. -/
theorem graph3Colorability_iff (y : GraphTy.denote) :
    GRAPH_3_COLORABILITY y ↔ y.2.2 = 3 ∧ (decodeGraph y).G.Colorable y.2.2 :=
  Iff.rfl

end Concrete

/-! ### Certified weakening of the palette restriction

3-COLORABILITY is a `Problem.restrict`ion of K-COLORABILITY on the same
instance type, so weakening it is `CertifiedReduction.ofRestrict` with a
program deciding the palette size. It lives here rather than in any one annex
because every reduction *from* 3-COLORABILITY composes through it — the same
situation, and the same placement, as `sat3ToSatCertified`. -/

/-- The palette test: does the instance ask for exactly three colours? -/
def color3Test : Code GraphTy .bool :=
  .comp (.pair gThreshold (.const .nat 3)) .natEq

theorem color3Test_eval_true (y : GraphTy.denote) :
    color3Test.eval y = true ↔ (decodeGraph y).k = 3 := by
  have h : color3Test.eval y = decide (y.2.2 = 3) := rfl
  rw [h, decide_eq_true_iff]
  exact Iff.rfl

/-- A fixed no-instance of K-COLORABILITY: one vertex, no edges, no colours. -/
def noColorGraph : GraphTy.denote := ([0], ([], 0))

theorem not_colorability_noColorGraph : ¬ Concrete.GRAPH_COLORABILITY noColorGraph := by
  intro h
  exact (SimpleGraph.colorable_zero_iff.mp h).elim ⟨0, Nat.zero_lt_one⟩

/-- 3-COLORABILITY weakens to K-COLORABILITY, certifiedly: test the palette
size, and send offenders to the fixed no-instance. -/
def threeColorToColorabilityCertified :
    CertifiedReduction Concrete.GRAPH_3_COLORABILITY Concrete.GRAPH_COLORABILITY :=
  CertifiedReduction.ofRestrict
    (R := fun y ↦ (decodeGraph y).k = 3)
    color3Test color3Test_eval_true noColorGraph not_colorability_noColorGraph

end Cert
end Hardness

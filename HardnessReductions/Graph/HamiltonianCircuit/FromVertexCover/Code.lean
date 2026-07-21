import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.HamiltonianCircuit.FromVertexCover

/-!
# The VERTEX COVER → HAMILTONIAN CIRCUIT program

The certificate annex of `Graph/HamiltonianCircuit/FromVertexCover.lean`. The
instance map of that reduction branches three ways on the threshold `k` and the
number `n₁` of non-isolated vertices (§3 of the design), so this is the
library's first program that is not a straight-line gadget build.

## Counting the non-isolated vertices

The mathematical layer reads `n₁` as `(touched es).length` — the *deduplicated*
list of vertices the edge list mentions. A program cannot dedupe cheaply, and
does not have to: under the decoding, vertices are positions of the vertex
list, so the positions are already distinct, and `n₁` is simply the number of
positions incident to a sanitized edge. `numTouched_eval` is the lemma that
those two counts agree — two duplicate-free lists with the same members.
-/

namespace Hardness
namespace Cert

/-- Incidence test for a position (the item) against the sanitized edge list
(the environment): does some listed edge touch it? Derived exactly like
`memEdge` — map the per-edge test, filter, and ask whether anything survived;
the builder language has no existential quantifier. -/
def touchTest : Code (.pair (.list (.pair .nat .nat)) .nat) .bool :=
  .comp (.pair .snd .fst)
    (.comp (.listMapEnv edgeTouchTest)
      (.comp (.listFilter .id) (.comp .listLen (.comp (.pair (.const .nat 1) .id) .natLe))))

/-- `touchTest` decides incidence with the list. -/
theorem touchTest_eval_true (es : List (ℕ × ℕ)) (p : ℕ) :
    touchTest.eval (es, p) = true ↔ ∃ q ∈ es, q.1 = p ∨ q.2 = p := by
  have h : touchTest.eval (es, p) =
      decide (1 ≤ ((es.map fun q ↦ edgeTouchTest.eval (p, q)).filter fun b ↦ b).length) := rfl
  rw [h, decide_eq_true_iff]
  clear h
  induction es with
  | nil => simp
  | cons q es ih =>
    simp only [List.map_cons, List.filter_cons, List.mem_cons]
    by_cases hq : q.1 = p ∨ q.2 = p
    · rw [if_pos ((edgeTouchTest_eval_true p q).mpr hq)]
      refine ⟨fun _ ↦ ⟨q, Or.inl rfl, hq⟩, fun _ ↦ ?_⟩
      rw [List.length_cons]
      exact Nat.le_add_left 1 _
    · rw [if_neg fun hc ↦ hq ((edgeTouchTest_eval_true p q).mp hc)]
      refine ih.trans ⟨fun ⟨r, hr, hor⟩ ↦ ⟨r, Or.inr hr, hor⟩, ?_⟩
      rintro ⟨r, hr | hr, hor⟩
      · exact absurd (hr ▸ hor) hq
      · exact ⟨r, hr, hor⟩

/-- The non-isolated vertex positions: the positions incident to a sanitized
edge. Duplicate-free for free, being a filter of `range n`. -/
def touchedPositions : Code GraphTy (.list .nat) :=
  .comp (.pair goodEdges positions) (Code.filterEnv touchTest)

/-- The number of non-isolated vertices — the `n₁` of the branch condition. -/
def numTouched : Code GraphTy .nat := .comp touchedPositions .listLen

/-- One edge among three vertices: two are non-isolated. -/
example : numTouched.eval ([0, 1, 2], ([(0, 1)], 5)) = 2 := by rfl

/-- Junk is not counted: an out-of-range endpoint and a self-loop mention
nothing, so every vertex is isolated. -/
example : numTouched.eval ([0, 1], ([(0, 7), (1, 1)], 0)) = 0 := by rfl

theorem mem_touchedPositions_eval (y : GraphTy.denote) (i : ℕ) :
    i ∈ touchedPositions.eval y ↔
      i < y.1.length ∧ ∃ q ∈ goodEdges.eval y, q.1 = i ∨ q.2 = i := by
  have h : touchedPositions.eval y =
      (positions.eval y).filter fun p ↦ touchTest.eval (goodEdges.eval y, p) := by
    rw [show touchedPositions.eval y =
      (Code.filterEnv touchTest).eval (goodEdges.eval y, positions.eval y) from rfl,
      filterEnv_eval]
  rw [h, List.mem_filter, mem_positions_eval, touchTest_eval_true]

theorem nodup_touchedPositions_eval (y : GraphTy.denote) :
    (touchedPositions.eval y).Nodup := by
  have h : touchedPositions.eval y =
      (positions.eval y).filter fun p ↦ touchTest.eval (goodEdges.eval y, p) := by
    rw [show touchedPositions.eval y =
      (Code.filterEnv touchTest).eval (goodEdges.eval y, positions.eval y) from rfl,
      filterEnv_eval]
  rw [h, positions_eval]
  exact (List.nodup_range).filter _

/-- The positions the program calls non-isolated are exactly the vertices the
gadget calls mentioned: a sanitized edge is in range, so its endpoints are
positions. -/
theorem mem_touchedPositions_iff_mem_touched (y : GraphTy.denote) (i : ℕ) :
    i ∈ touchedPositions.eval y ↔ i ∈ touched (goodEdges.eval y) := by
  rw [mem_touchedPositions_eval, mem_touched_iff_exists_mem]
  refine ⟨fun h ↦ h.2, fun ⟨q, hq, hor⟩ ↦ ⟨?_, q, hq, hor⟩⟩
  obtain ⟨-, h1, h2, -⟩ := goodEdges_spec y hq
  exact hor.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)

/-- **The branch condition is honest**: the position count the program computes
is the length of the deduplicated mention list the reduction branches on. Both
lists are duplicate-free — one because positions are distinct, the other by
`dedup` — and they have the same members. -/
theorem numTouched_eval (y : GraphTy.denote) :
    numTouched.eval y = (touched (goodEdges.eval y)).length := by
  have h : numTouched.eval y = (touchedPositions.eval y).length := rfl
  rw [h]
  exact List.Perm.length_eq ((List.perm_ext_iff_of_nodup (nodup_touchedPositions_eval y)
    (nodup_touched _)).mpr (mem_touchedPositions_iff_mem_touched y))

/-! ## The numbering

The gadget has `k` selectors and twelve nodes per listed edge. Numbering them
positionally, the selectors come first, and then six nodes per *slot* — a
listed edge together with a side — so slot `s` owns `[k + 6s, k + 6s + 6)` and
component `j`'s two sides are slots `2j` and `2j + 1`. Reading the numbering
through slots rather than through (component, side) pairs is what keeps the
occurrence lists cheap: an occurrence *is* a slot, so the chain programs below
never convert back and forth. -/

variable {σ : Ty}

/-- The number of the node at rung `r` of the side `b` of the component whose
index is in the second coordinate, the threshold being in the first:
`k + 12j + 6b + r`. -/
def compNode (b r : ℕ) : Code (.pair .nat .nat) .nat :=
  Code.add (Code.add .fst (Code.mul (.const .nat 12) .snd)) (.const .nat (6 * b + r))

/-- The fourteen edges of one cover-testing component, as offsets: the ten
rungs, then the four crosses. Kept as data so that the program and its
specification are visibly the same list. -/
def compSpec : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ([0, 1].flatMap fun b ↦ [0, 1, 2, 3, 4].map fun r ↦ ((b, r), (b, r + 1))) ++
    [((0, 0), (1, 2)), ((1, 0), (0, 2)), ((0, 3), (1, 5)), ((1, 3), (0, 5))]

/-- The fourteen edges of the component at the index in the environment. -/
def compOne : Code (.pair .nat .nat) (.list (.pair .nat .nat)) :=
  compSpec.foldr
    (fun e acc ↦ Code.cons (.pair (compNode e.1.1 e.1.2) (compNode e.2.1 e.2.2)) acc)
    (.const (.list (.pair .nat .nat)) [])

/-- Every component's edges. -/
def compEdgesCode : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair gThreshold (.comp goodEdges Code.indices))
    (.comp (.listMapEnv compOne) .listJoin)

/-! ## Occurrence lists and chains -/

/-- The occurrence slots contributed by one enumerated edge `((a, b), j)` to
the vertex position in the environment: slot `2j` when `a` names it, slot
`2j + 1` when `b` does — both when the edge is a loop, which the sanitizer has
already ruled out. -/
def occOne : Code (.pair .nat (.pair (.pair .nat .nat) .nat)) (.list .nat) :=
  Code.append
    (.branch (.comp (.pair (.comp .snd (.comp .fst .fst)) .fst) .natEq)
      (.comp (Code.mul (.const .nat 2) (.comp .snd .snd)) .listSingle)
      (.const (.list .nat) []))
    (.branch (.comp (.pair (.comp .snd (.comp .fst .snd)) .fst) .natEq)
      (.comp (Code.add (Code.mul (.const .nat 2) (.comp .snd .snd)) (.const .nat 1)) .listSingle)
      (.const (.list .nat) []))

/-- The occurrence list of the vertex position in the environment, as slot
numbers in listed order. -/
def occCode : Code (.pair .nat (.list (.pair .nat .nat))) (.list .nat) :=
  .comp (.pair .fst (.comp .snd .listEnum)) (.comp (.listMapEnv occOne) .listJoin)

/-- The consecutive pairs of a list, one element at a time: the element rides
in the environment and its successor is looked up at the next position, which
`listNth` returns as a one-element list — empty at the end of the list, which
is exactly the acyclic boundary a *chain* needs. (`linkPass` in the
degree-bounded VERTEX COVER annex is the cyclic cousin of this idiom.) -/
def consecOne (τ : Ty) : Code (.pair (.list τ) (.pair τ .nat)) (.list (.pair τ τ)) :=
  .comp (.pair (.comp .snd .fst)
      (.comp (.pair .fst (Code.add (.comp .snd .snd) (.const .nat 1))) Code.listNth))
    (.listMapEnv (.pair .fst .snd))

/-- The consecutive pairs of a list. -/
def consecCode (τ : Ty) : Code (.list τ) (.list (.pair τ τ)) :=
  .comp (.pair .id .listEnum) (.comp (.listMapEnv (consecOne τ)) .listJoin)

/-! ## The three edge families -/

/-- A chain link, from a consecutive pair of slots: port `5` of the earlier to
port `0` of the later. -/
def linkPairOf : Code (.pair .nat (.pair .nat .nat)) (.pair .nat .nat) :=
  .pair (Code.add (Code.add .fst (Code.mul (.const .nat 6) (.comp .snd .fst))) (.const .nat 5))
        (Code.add .fst (Code.mul (.const .nat 6) (.comp .snd .snd)))

/-- The links of the chain at one vertex position, the threshold and the
sanitized edge list riding in the environment. -/
def linkOne :
    Code (.pair (.pair .nat (.list (.pair .nat .nat))) .nat) (.list (.pair .nat .nat)) :=
  .comp (.pair (.comp .fst .fst)
      (.comp (.comp (.pair .snd (.comp .fst .snd)) occCode) (consecCode .nat)))
    (.listMapEnv linkPairOf)

/-- Every chain's links. -/
def linkEdges : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair (.pair gThreshold goodEdges) touchedPositions)
    (.comp (.listMapEnv linkOne) .listJoin)

/-- The two terminal slots of a chain, each tagged with the port a selector
attaches to: the first occurrence at port `0`, the last at port `5`. An empty
occurrence list contributes nothing, both lookups being out of range. -/
def endSlotsCode : Code (.list .nat) (.list (.pair .nat .nat)) :=
  Code.append
    (.comp (.comp (.pair .id (.const .nat 0)) Code.listNth)
      (.listMap (.pair .id (.const .nat 0))))
    (.comp (.comp (.pair .id (.comp (.pair .listLen (.const .nat 1)) .natSub)) Code.listNth)
      (.listMap (.pair .id (.const .nat 5))))

/-- Every chain's two terminal slots, tagged with their ports. -/
def endIdxCode : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair goodEdges touchedPositions)
    (.comp (.listMapEnv (.comp (.pair .snd .fst) occCode))
      (.comp (.listMap endSlotsCode) .listJoin))

/-- The selector indices: the positions below the threshold. On the main
branch `k < n₁ ≤ n`, so there are exactly `k` of them — the `k` selectors are
obtained without ever iterating a binary-encoded number. -/
def selIdx : Code GraphTy (.list .nat) :=
  .comp (.pair gThreshold positions) (Code.filterEnv (.comp (.pair .snd .fst) Code.natLt))

/-- A selector edge, from a selector index paired with a ported terminal
slot. -/
def selPairOf : Code (.pair .nat (.pair .nat (.pair .nat .nat))) (.pair .nat .nat) :=
  .pair (.comp .snd .fst)
    (Code.add (Code.add .fst (Code.mul (.const .nat 6) (.comp .snd (.comp .snd .fst))))
      (.comp .snd (.comp .snd .snd)))

/-- Every selector to both ends of every chain. -/
def selEdges : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair gThreshold (.comp (.pair selIdx endIdxCode) Code.cross))
    (.listMapEnv selPairOf)

/-! ## The instance

The vertex list is pure padding — under the decoding its entries are labels and
only its length is read — but the length is the honest one: `k` selectors and
twelve nodes per listed edge. -/

/-- The gadget's vertex list: one entry per selector, twelve per listed edge. -/
def hcVerts : Code GraphTy (.list .nat) :=
  Code.append (.comp selIdx (.listMap (.const .nat 0)))
    (.comp (.comp goodEdges (.listMap (.const (.list .nat) (List.replicate 12 0)))) .listJoin)

/-- The main branch: the gadget, with a junk threshold (HAMILTONIAN CIRCUIT
reads none). -/
def hcMain : Code GraphTy GraphTy :=
  .pair hcVerts
    (.pair (Code.append compEdgesCode (Code.append linkEdges selEdges)) (.const .nat 0))

/-- A fixed yes-instance: the triangle. -/
def triangleConcrete : GraphTy.denote := ([0, 0, 0], ([(0, 1), (1, 2), (0, 2)], 0))

/-- A fixed no-instance: a single vertex. -/
def pointConcrete : GraphTy.denote := ([0], ([], 0))

/-- **The instance map.** Three ways, mirroring the reduction: a threshold at
least `n₁` admits the cover of all non-isolated vertices, so the answer is yes;
a zero threshold with an edge present admits none, so the answer is no; and
otherwise `1 ≤ k < n₁`, which is what the gadget's two directions need. -/
def hcCode : Code GraphTy GraphTy :=
  .branch (.comp (.pair numTouched gThreshold) .natLe)
    (.const GraphTy triangleConcrete)
    (.branch (.comp (.pair gThreshold (.const .nat 0)) .natEq)
      (.const GraphTy pointConcrete)
      hcMain)

/-! ## Regression

Two evaluations, chosen to pin down the numbering and the chain: the first has
a single component and no links, the second shares a vertex between two
components, so the link `(12, 13)` joins port `5` of slot `1` to port `0` of
slot `2`. -/

/-- One edge, one selector: fourteen component edges and four selector edges on
`1 + 12` nodes. -/
example : hcCode.eval ([0, 1], ([(0, 1)], 1)) =
    (List.replicate 13 0,
      ([(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12),
        (1, 9), (7, 3), (4, 12), (10, 6), (0, 1), (0, 6), (0, 7), (0, 12)], 0)) := by rfl

/-- A path of two edges: vertex `1` now carries a two-component chain, so a
link appears and its chain has one end in each component. -/
example : hcCode.eval ([0, 1, 2], ([(0, 1), (1, 2)], 1)) =
    (List.replicate 25 0,
      ([(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12),
        (1, 9), (7, 3), (4, 12), (10, 6),
        (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (19, 20), (20, 21), (21, 22), (22, 23),
        (23, 24), (13, 21), (19, 15), (16, 24), (22, 18),
        (12, 13), (0, 1), (0, 6), (0, 7), (0, 18), (0, 19), (0, 24)], 0)) := by rfl

/-- A threshold at or above the number of non-isolated vertices: the triangle. -/
example : hcCode.eval ([0, 1], ([(0, 1)], 2)) = triangleConcrete := by rfl

/-- A zero threshold with an edge to cover: the point. -/
example : hcCode.eval ([0, 1], ([(0, 1)], 0)) = pointConcrete := by rfl

end Cert
end Hardness

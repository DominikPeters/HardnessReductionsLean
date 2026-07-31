import HardnessReductions.Digraph.Encoding
import HardnessReductions.Graph.Encoding

/-!
# The program: Vertex Cover → Feedback Arc Set

The concrete half of Karp's vertex splitting. The gadget's vertices are the
tagged pairs `(v, b)` of the mathematical layer, realized as numbers by the
interleaved layout

`(i, false) ↦ 2i`, `(i, true) ↦ 2i + 1`,

which is `Numbering.fin n |>.prod Numbering.bool` — the in-node and the
out-node of a vertex sit next to each other, and the vertex list is each input
label repeated twice.

Three list pieces, all filter/map/append/flatten:

* `splitVerts` doubles the vertex list, so the position count is `2n`;
* `internalArcs` emits `(2i, 2i + 1)` for each position `i`, read off
  `positions` — the language has no `range`, and a list built to the right
  length is the honest source of index ranges;
* `splitEdgeArcs` emits `(2i + 1, 2j)` and `(2j + 1, 2i)` for each sanitized
  edge `(i, j)`, which is the pair of orientations Karp's construction needs.

Sanitizing the edge list is forced for the same reason as in the FEEDBACK
VERTEX SET annex: `decodeGraph` ignores a diagonal pair and `decodeDigraph`
would not. Here it would be an internal-arc-like loop between the two halves
of one vertex — a two-cycle that the input graph does not justify.
-/

namespace Hardness
namespace Cert

/-- The in-node number of a position: `i ↦ 2i`. -/
def inNode : Code .nat .nat := Code.mul .id (.const .nat 2)

/-- The out-node number of a position: `i ↦ 2i + 1`. -/
def outNode : Code .nat .nat := Code.add (Code.mul .id (.const .nat 2)) (.const .nat 1)

/-- The doubled vertex list: each label twice, so that positions `2i` and
`2i + 1` are the two nodes of vertex `i`. Labels are irrelevant under the
decoding; only the length is. -/
def splitVerts : Code GraphTy (.list .nat) :=
  .comp gVertices (.comp (.listMap (Code.append .listSingle .listSingle)) .listJoin)

/-- The internal arcs: `(2i, 2i + 1)` for every position `i`. -/
def internalArcs : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp positions (.listMap (.pair inNode outNode))

/-- The two arcs an edge contributes: out-node of one endpoint to in-node of
the other, in both orientations. -/
def emitEdgeArcs : Code (.pair .nat .nat) (.list (.pair .nat .nat)) :=
  Code.append
    (.comp (.pair (.comp .fst outNode) (.comp .snd inNode)) .listSingle)
    (.comp (.pair (.comp .snd outNode) (.comp .fst inNode)) .listSingle)

/-- The edge arcs of the whole instance, over the sanitized edge list. -/
def splitEdgeArcs : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp goodEdges (.comp (.listMap emitEdgeArcs) .listJoin)

/-- The instance map as a program: doubled vertex list, internal arcs followed
by edge arcs, threshold unchanged. -/
def vcToFasCode : Code GraphTy DigraphTy :=
  .pair splitVerts (.pair (Code.append internalArcs splitEdgeArcs) gThreshold)

/-- A single edge on two vertices: two internal arcs and the two edge arcs. -/
example : vcToFasCode.eval ([5, 7], ([(0, 1)], 1)) =
    ([5, 5, 7, 7], ([(0, 1), (2, 3), (1, 2), (3, 0)], 1)) := by rfl

/-- An isolated vertex still gets its internal arc, and junk pairs emit
nothing. -/
example : vcToFasCode.eval ([5, 7], ([(0, 0), (1, 9)], 2)) =
    ([5, 5, 7, 7], ([(0, 1), (2, 3)], 2)) := by rfl

/-! ## What the program computes -/

/-- The doubled vertex list has twice the length — the position count the
numbering expects. -/
theorem length_splitVerts_eval (x : GraphTy.denote) :
    (splitVerts.eval x).length = x.1.length * 2 := by
  have h : splitVerts.eval x = (x.1.map fun v ↦ [v, v]).flatten := rfl
  rw [h, List.length_flatten, List.map_map]
  simp [Function.comp_def, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- The vertex-list length of the output instance. -/
theorem length_vcToFasCode_verts (x : GraphTy.denote) :
    (vcToFasCode.eval x).1.length = x.1.length * 2 :=
  length_splitVerts_eval x

/-- Membership in the internal arc list: the pairs `(2i, 2i + 1)` for
positions `i`. -/
theorem mem_internalArcs_eval (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ internalArcs.eval x ↔ ∃ i < x.1.length, a = i * 2 ∧ b = i * 2 + 1 := by
  have h : internalArcs.eval x = (positions.eval x).map fun i ↦ (i * 2, i * 2 + 1) := rfl
  rw [h, List.mem_map]
  constructor
  · rintro ⟨i, hi, heq⟩
    rw [mem_positions_eval] at hi
    exact ⟨i, hi, (Prod.mk.injEq .. ▸ heq.symm : a = _ ∧ b = _).1,
      (Prod.mk.injEq .. ▸ heq.symm : a = _ ∧ b = _).2⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨i, (mem_positions_eval x i).mpr hi, rfl⟩

/-- Membership in the edge arc list: for a sanitized edge, the out-to-in arc in
either orientation.

The endpoints are quantified as two `ℕ`s rather than as one pair from the
list: the list's element type is `(Ty.pair .nat .nat).denote`, and a goal whose
equality lives in that type is one `omega` declines to read. Binding `ℕ`s here
is what keeps the parity arithmetic of the adequacy proof a one-liner. -/
theorem mem_splitEdgeArcs_eval (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ splitEdgeArcs.eval x ↔
      ∃ c d : ℕ, (c, d) ∈ goodEdges.eval x ∧
        ((a = c * 2 + 1 ∧ b = d * 2) ∨ (a = d * 2 + 1 ∧ b = c * 2)) := by
  have h : splitEdgeArcs.eval x =
      ((goodEdges.eval x).map fun q ↦
        [(q.1 * 2 + 1, q.2 * 2), (q.2 * 2 + 1, q.1 * 2)]).flatten := rfl
  rw [h, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hmem⟩
    obtain ⟨⟨c, d⟩, hq, rfl⟩ := List.mem_map.mp hL
    refine ⟨c, d, hq, ?_⟩
    rcases List.mem_cons.mp hmem with heq | hmem
    · exact Or.inl ⟨(Prod.mk.injEq .. ▸ heq : a = _ ∧ b = _).1,
        (Prod.mk.injEq .. ▸ heq : a = _ ∧ b = _).2⟩
    · rw [List.mem_singleton] at hmem
      exact Or.inr ⟨(Prod.mk.injEq .. ▸ hmem : a = _ ∧ b = _).1,
        (Prod.mk.injEq .. ▸ hmem : a = _ ∧ b = _).2⟩
  · rintro ⟨c, d, hq, hor⟩
    refine ⟨_, List.mem_map_of_mem hq, ?_⟩
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- **Membership in the emitted arc list**: an internal arc of a position, or
an edge arc of a sanitized edge in one of its two orientations. -/
theorem mem_vcToFasCode_arcs (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ (vcToFasCode.eval x).2.1 ↔
      (∃ i < x.1.length, a = i * 2 ∧ b = i * 2 + 1) ∨
        ∃ c d : ℕ, (c, d) ∈ goodEdges.eval x ∧
          ((a = c * 2 + 1 ∧ b = d * 2) ∨ (a = d * 2 + 1 ∧ b = c * 2)) := by
  have h : (vcToFasCode.eval x).2.1 = internalArcs.eval x ++ splitEdgeArcs.eval x := rfl
  rw [h, List.mem_append, mem_internalArcs_eval, mem_splitEdgeArcs_eval]

end Cert
end Hardness

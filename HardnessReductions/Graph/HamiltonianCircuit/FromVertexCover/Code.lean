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

/-- **The branch condition is honest**: the position count the program computes
is the length of the deduplicated mention list the reduction branches on. Both
lists are duplicate-free — one because positions are distinct, the other by
`dedup` — and they have the same members, since a sanitized edge is in range. -/
theorem numTouched_eval (y : GraphTy.denote) :
    numTouched.eval y = (touched (goodEdges.eval y)).length := by
  have h : numTouched.eval y = (touchedPositions.eval y).length := rfl
  rw [h]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (nodup_touchedPositions_eval y)
    (nodup_touched _)).mpr fun i ↦ ?_)
  rw [mem_touchedPositions_eval, mem_touched_iff_exists_mem]
  refine ⟨fun h ↦ h.2, fun ⟨q, hq, hor⟩ ↦ ⟨?_, q, hq, hor⟩⟩
  obtain ⟨-, h1, h2, -⟩ := goodEdges_spec y hq
  exact hor.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)

end Cert
end Hardness

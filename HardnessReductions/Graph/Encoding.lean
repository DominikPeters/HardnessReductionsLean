import HardnessReductions.Cert.Language
import HardnessReductions.Graph.Clique
import HardnessReductions.Graph.IndepSet
import HardnessReductions.Graph.VertexCover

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
def GraphTy : Ty := .pair (.list .nat) (.pair (.list (.pair .nat .nat)) .nat)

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

/-- Membership in the position list is exactly range membership. -/
theorem mem_positions_eval (x : GraphTy.denote) (i : ℕ) :
    i ∈ positions.eval x ↔ i < x.1.length := by
  have h : positions.eval x = x.1.zipIdx.map fun p ↦ p.2 := rfl
  rw [h, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (mem_zipIdx_bounds hp).2
  · intro hi
    refine ⟨(x.1[i]'hi, i), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hi

/-- Decode a concrete graph instance `(vs, (es, k))`. Vertices are the
positions of `vs` (entries are mere labels; the list supplies the domain size),
edges are index pairs; junk (out-of-range, diagonal) pairs are ignored, so
decoding is total. -/
def decodeGraph (x : GraphTy.denote) : GraphThresholdInstance where
  V := Fin x.1.length
  G := SimpleGraph.fromRel fun i j ↦ (i.val, j.val) ∈ x.2.1
  k := x.2.2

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

end Concrete

end Cert
end Hardness

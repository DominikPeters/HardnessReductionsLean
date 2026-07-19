import HardnessReductions.Cert.Language
import HardnessReductions.Graph.Encoding
import HardnessReductions.Sets.Encoding

/-!
# The vertex-star set system, as a program

The concrete counterpart of `Sets/StarSystem.lean`: one program building the
star system of a concrete graph instance, together with the lemmas describing
its decoding. Two certificates read it, exactly as two reductions read the
abstract construction — and, as with `complementCode` for the two
complementation reductions, it is literally the *same* program in both cases,
only the question asked of the output differs:

* `Sets/SetCover/FromVertexCover/Certified.lean`: VERTEX COVER → SET COVER;
* `Sets/SetPacking/FromIndepSet/Certified.lean`: INDEPENDENT SET → SET PACKING.

The ground set is the *sanitized* edge list of the input graph (`goodEdges`:
in-range, non-diagonal index pairs — exactly the pairs that name genuine
adjacencies of the decoded graph); each ground element is an edge *position*.
The family has one set per vertex position: the star of `p`, i.e. the list of
indices of the incident sanitized edges. The threshold passes through
unchanged.

Unlike the abstract construction — whose `Finset.univ.toList` ordering of an
abstract vertex type is *noncomputable* — this one is fully explicit, and both
certificates prove their correctness against it *directly* rather than
transporting the abstract proof.
-/

namespace Hardness
namespace Cert

open SimpleGraph

namespace StarSystemCode

/-- Touch-test for an enumerated edge `((a, b), e)` against a vertex position
`p` (threaded as environment): does the edge have `p` as an endpoint? -/
def touchTest : Code (.pair .nat (.pair (.pair .nat .nat) .nat)) .bool :=
  .comp (.pair (.comp (.pair (.comp (.comp .snd .fst) .fst) .fst) .natEq)
               (.comp (.pair (.comp (.comp .snd .fst) .snd) .fst) .natEq)) .boolOr

/-- `touchTest` decides incidence. -/
theorem touchTest_eval_true (p : ℕ) (t : (ℕ × ℕ) × ℕ) :
    touchTest.eval (p, t) = true ↔ t.1.1 = p ∨ t.1.2 = p := by
  have h : touchTest.eval (p, t) = (decide (t.1.1 = p) || decide (t.1.2 = p)) := rfl
  rw [h, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-- The *star* of a vertex position `p` against an edge list (environment): the
list of indices of the edges incident to `p` — the enumerated edges filtered by
`touchTest`, each mapped to its index. -/
def starCode : Code (.pair (.list (.pair .nat .nat)) .nat) (.list .nat) :=
  .comp (.pair .snd (.comp .fst .listEnum))
    (Code.filterMapEnv touchTest (.comp .snd .snd))

/-- Membership in the star of `p`: the indices of the edges incident to `p`. -/
theorem mem_starCode_eval (es : List (ℕ × ℕ)) (p e : ℕ) :
    e ∈ starCode.eval (es, p) ↔ ∃ q : ℕ × ℕ, es[e]? = some q ∧ (q.1 = p ∨ q.2 = p) := by
  have h : starCode.eval (es, p) =
      (Code.filterMapEnv touchTest (.comp .snd .snd)).eval (p, es.zipIdx) := rfl
  rw [h, mem_filterMapEnv_eval]
  constructor
  · rintro ⟨t, ht, hk, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at ht
    exact ⟨t.1, ht, (touchTest_eval_true p t).mp hk⟩
  · rintro ⟨q, hq, hor⟩
    exact ⟨(q, e), List.mem_zipIdx_iff_getElem?.mpr hq,
      (touchTest_eval_true p (q, e)).mpr hor, rfl⟩

/-- The ground-element list: one (ignored) label per sanitized edge, so that
the ground set has exactly one element per edge position. -/
def elementsCode : Code GraphTy (.list .nat) :=
  .comp goodEdges (.listMap .fst)

/-- The family: one star per vertex position. -/
def familyCode : Code GraphTy (.list (.list .nat)) :=
  .comp (.pair goodEdges positions) (.listMapEnv starCode)

end StarSystemCode

open StarSystemCode

/-- The star system of a concrete graph instance, as a program: ground elements
are the (sanitized) edge positions, the family has one star per vertex
position, and the threshold is kept. -/
def starSystemCode : Code GraphTy SetSystemTy :=
  .pair elementsCode (.pair familyCode gThreshold)

/-- Three vertices (labels `5, 7, 9` ignored — vertices are positions), the
in-range edge `0 — 1` and a junk edge `(2, 7)` that is sanitized away. The
ground set has one element (the surviving edge), and the family lists the
stars of positions `0`, `1`, `2`: the first two contain edge `0`, the
isolated position `2` gets the empty star. -/
example : starSystemCode.eval ([5, 7, 9], ([(0, 1), (2, 7)], 2)) =
    ([0], ([[0], [0], []], 2)) := by rfl

/-! ## Decoding the output -/

namespace StarSystemCode

/-- The decoded ground set has one element per sanitized edge. -/
theorem elements_length (x : GraphTy.denote) :
    (starSystemCode.eval x).1.length = (goodEdges.eval x).length := by
  change ((goodEdges.eval x).map Prod.fst).length = _
  rw [List.length_map]

/-- The decoded family, explicitly: one star per vertex position. -/
theorem decoded_family_eq (x : GraphTy.denote) :
    (decodeSetSystem (starSystemCode.eval x)).family =
      (List.range x.1.length).map fun p ↦
        (Finset.univ.filter fun j : Fin (starSystemCode.eval x).1.length ↦
          (j : ℕ) ∈ starCode.eval (goodEdges.eval x, p)) := by
  have h : (decodeSetSystem (starSystemCode.eval x)).family =
      ((positions.eval x).map fun p ↦ starCode.eval (goodEdges.eval x, p)).map
        fun ixs ↦ (Finset.univ.filter fun j : Fin (starSystemCode.eval x).1.length ↦
          (j : ℕ) ∈ ixs) := rfl
  rw [h, List.map_map, positions_eval]
  rfl

/-- The decoded family has one set per vertex position. -/
theorem family_length (x : GraphTy.denote) :
    (decodeSetSystem (starSystemCode.eval x)).family.length = x.1.length := by
  have h1 : (decodeSetSystem (starSystemCode.eval x)).family.length
      = (starSystemCode.eval x).2.1.length := List.length_map _
  rw [h1]
  change ((positions.eval x).map fun p ↦ starCode.eval (goodEdges.eval x, p)).length = _
  rw [List.length_map, positions_eval, List.length_range]

/-- The concrete family list at vertex position `i` is the star of `i`. -/
theorem concrete_family_getElem? (x : GraphTy.denote) (i : ℕ) (hi : i < x.1.length) :
    (starSystemCode.eval x).2.1[i]? = some (starCode.eval (goodEdges.eval x, i)) := by
  change ((positions.eval x).map fun p ↦ starCode.eval (goodEdges.eval x, p))[i]? = _
  rw [List.getElem?_map, positions_eval,
    List.getElem?_eq_getElem (by rwa [List.length_range]), List.getElem_range]
  rfl

/-- Membership in the decoded family set at vertex position `i`: the edge
position `u` belongs to the star of `i` exactly when the `u`-th sanitized edge
has `i` as an endpoint. -/
theorem mem_decoded_family (x : GraphTy.denote) (i : ℕ)
    (hi : i < (decodeSetSystem (starSystemCode.eval x)).family.length)
    (u : Fin (starSystemCode.eval x).1.length) :
    u ∈ (decodeSetSystem (starSystemCode.eval x)).family[i] ↔
      ∃ q : ℕ × ℕ, (goodEdges.eval x)[(u : ℕ)]? = some q ∧ (q.1 = i ∨ q.2 = i) := by
  have hlen : (decodeSetSystem (starSystemCode.eval x)).family.length
      = (starSystemCode.eval x).2.1.length := List.length_map _
  have hi2 : i < (starSystemCode.eval x).2.1.length := hlen ▸ hi
  have hi' : i < x.1.length := family_length x ▸ hi
  have hset : (decodeSetSystem (starSystemCode.eval x)).family[i] =
      (Finset.univ.filter fun j : Fin (starSystemCode.eval x).1.length ↦
        (j : ℕ) ∈ (starSystemCode.eval x).2.1[i]) := List.getElem_map _
  have hc := concrete_family_getElem? x i hi'
  rw [List.getElem?_eq_getElem hi2] at hc
  rw [hset, Option.some_inj.mp hc]
  exact (mem_univ_filter_mem_list _ u).trans (mem_starCode_eval _ _ _)

end StarSystemCode

end Cert
end Hardness

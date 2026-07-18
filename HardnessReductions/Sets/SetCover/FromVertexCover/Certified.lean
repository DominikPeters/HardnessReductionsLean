import Mathlib.Data.Fin.SuccPred
import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Encoding
import HardnessReductions.Sets.SetCover

/-!
# Vertex Cover → Set Cover, certified

The textbook reduction (cover the edges of a graph by vertex stars) as a
program of the builder language, together with its bridged correctness on
concrete instances.

Unlike the abstract reduction (`Sets/SetCover/FromVertexCover.lean`, whose
`vertexStarFamily`/`Fintype.equivFin` machinery lists an abstract vertex type
in an arbitrary order and is *noncomputable*), the concrete construction is
fully explicit and its correctness is proved *directly*, not transported.

The ground set of the produced SET COVER instance is the *sanitized* edge list
of the input graph (`goodEdges`: in-range, non-diagonal index pairs — exactly
the pairs that name genuine adjacencies of the decoded graph); each ground
element is an edge *position*. The family has one set per vertex position: the
*star* of `p`, i.e. the list of edge indices incident to `p`. The threshold is
unchanged.

## Decoding discipline

Decoding is **total**. A concrete SET COVER instance is
`(elements, (family, k))` where:

* the ground elements are the *positions* of `elements` (`Fin elements.length`);
  the entries are ignored labels, exactly as vertices are the positions of a
  graph's vertex list;
* the family is a list of lists of element indices; an out-of-range index in a
  family entry names no element and so contributes nothing to that set;
* `k` is the threshold.

No well-formedness predicate is needed anywhere.
-/

namespace Hardness
namespace Cert

open SimpleGraph

/-! ## Encoding -/

/-- Concrete SET COVER instances: `(elements, (family, k))`. The ground
elements are the positions of the element list; the family is a list of lists
of element indices; `k` is the threshold. -/
def SetCoverTy : Ty := .pair (.list .nat) (.pair (.list (.list .nat)) .nat)

/-- Decode a concrete SET COVER instance `(elements, (family, k))`. The ground
set is `Fin elements.length` (entries are mere labels; the list supplies the
domain size); a family entry `ixs` decodes to the set of positions whose index
occurs in `ixs` (out-of-range indices are dropped by the intersection with
`univ`); `k` is the threshold. Total. -/
def decodeSetCover (x : SetCoverTy.denote) : SetCoverInstance where
  U := Fin x.1.length
  family := x.2.1.map fun ixs ↦ Finset.univ.filter fun i ↦ (i : ℕ) ∈ ixs
  k := x.2.2

namespace Concrete

/-- SET COVER on concrete instances. -/
def SET_COVER : Problem SetCoverTy.denote :=
  Hardness.SET_COVER.comap decodeSetCover

end Concrete

/-! ## The program

The ground set is the sanitized edge list `goodEdges` (shared toolkit in
`Graph/Encoding.lean`): ground elements are edge *positions*. The family has
one set per vertex position — the *star* of that position, i.e. the list of
indices of incident sanitized edges. The threshold passes through unchanged. -/

/-- Touch-test for an enumerated edge `((a, b), e)` against a vertex position
`p` (threaded as environment): does the edge have `p` as an endpoint? -/
def touchTest : Code (.pair .nat (.pair (.pair .nat .nat) .nat)) .bool :=
  .comp (.pair (.comp (.pair (.comp (.comp .snd .fst) .fst) .fst) .natEq)
               (.comp (.pair (.comp (.comp .snd .fst) .snd) .fst) .natEq)) .boolOr

/-- `touchTest` decides incidence. -/
theorem touchTest_eval (p : ℕ) (t : (ℕ × ℕ) × ℕ) :
    touchTest.eval (p, t) = true ↔ t.1.1 = p ∨ t.1.2 = p := by
  have h : touchTest.eval (p, t) = (decide (t.1.1 = p) || decide (t.1.2 = p)) := rfl
  rw [h, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-- Keep-or-drop for `touchTest`, in the filter-with-environment idiom: emit the
edge's index when it touches `p`, nothing otherwise. -/
def touchOrDrop : Code (.pair .nat (.pair (.pair .nat .nat) .nat)) (.list .nat) :=
  .branch touchTest (.comp (.comp .snd .snd) .listSingle) (.const (.list .nat) [])

/-- The *star* of a vertex position `p` against an edge list (environment): the
list of indices of the edges incident to `p`. -/
def starCode : Code (.pair (.list (.pair .nat .nat)) .nat) (.list .nat) :=
  .comp (.pair .snd (.comp .fst .listEnum)) (.comp (.listMapEnv touchOrDrop) .listJoin)

/-- Membership in the star of `p`: the indices of the edges incident to `p`. -/
theorem mem_starCode (es : List (ℕ × ℕ)) (p e : ℕ) :
    e ∈ starCode.eval (es, p) ↔ ∃ q : ℕ × ℕ, es[e]? = some q ∧ (q.1 = p ∨ q.2 = p) := by
  have h : starCode.eval (es, p) =
      (es.zipIdx.map fun t ↦ if touchTest.eval (p, t) = true then [t.2] else []).flatten := rfl
  rw [h, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hmem⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hL
    by_cases hk : touchTest.eval (p, t) = true
    · rw [if_pos hk] at hmem
      obtain rfl : e = t.2 := List.mem_singleton.mp hmem
      rw [List.mem_zipIdx_iff_getElem?] at ht
      exact ⟨t.1, ht, (touchTest_eval p t).mp hk⟩
    · rw [if_neg hk] at hmem
      simp at hmem
  · rintro ⟨q, hq, hor⟩
    have hk : touchTest.eval (p, (q, e)) = true := (touchTest_eval p (q, e)).mpr hor
    refine ⟨[e], List.mem_map.mpr ⟨(q, e), ?_, by rw [if_pos hk]⟩, List.mem_singleton_self _⟩
    rw [List.mem_zipIdx_iff_getElem?]
    exact hq

/-- The ground-element list: one (ignored) label per sanitized edge, so that
the ground set has exactly one element per edge position. -/
def elementsCode : Code GraphTy (.list .nat) :=
  .comp goodEdges (.listMap .fst)

/-- The family: one star per vertex position. -/
def familyCode : Code GraphTy (.list (.list .nat)) :=
  .comp (.pair goodEdges positions) (.listMapEnv starCode)

/-- The Vertex Cover → Set Cover instance map as a program: cover the
(sanitized) edges of the graph by vertex stars, keeping the threshold. -/
def vcToSetCoverCode : Code GraphTy SetCoverTy :=
  .pair elementsCode (.pair familyCode gThreshold)

/-- Three vertices (labels `5, 7, 9` ignored — vertices are positions), the
in-range edge `0 — 1` and a junk edge `(2, 7)` that is sanitized away. The
ground set has one element (the surviving edge), and the family lists the
stars of positions `0`, `1`, `2`: the first two contain edge `0`, the
isolated position `2` gets the empty star. -/
example : vcToSetCoverCode.eval ([5, 7, 9], ([(0, 1), (2, 7)], 2)) =
    ([0], ([[0], [0], []], 2)) := by rfl

/-! ## Decoding the output -/

/-- The decoded ground set has one element per sanitized edge. -/
theorem elements_length (x : GraphTy.denote) :
    (vcToSetCoverCode.eval x).1.length = (goodEdges.eval x).length := by
  change ((goodEdges.eval x).map Prod.fst).length = _
  rw [List.length_map]

/-- The decoded family, explicitly: one star per vertex position. -/
theorem decoded_family_eq (x : GraphTy.denote) :
    (decodeSetCover (vcToSetCoverCode.eval x)).family =
      (List.range x.1.length).map fun p ↦
        (Finset.univ.filter fun j : Fin (vcToSetCoverCode.eval x).1.length ↦
          (j : ℕ) ∈ starCode.eval (goodEdges.eval x, p)) := by
  have h : (decodeSetCover (vcToSetCoverCode.eval x)).family =
      ((positions.eval x).map fun p ↦ starCode.eval (goodEdges.eval x, p)).map
        fun ixs ↦ (Finset.univ.filter fun j : Fin (vcToSetCoverCode.eval x).1.length ↦
          (j : ℕ) ∈ ixs) := rfl
  rw [h, List.map_map, positions_eval]
  rfl

/-- The decoded family has one set per vertex position. -/
theorem family_length (x : GraphTy.denote) :
    (decodeSetCover (vcToSetCoverCode.eval x)).family.length = x.1.length := by
  have h1 : (decodeSetCover (vcToSetCoverCode.eval x)).family.length
      = (vcToSetCoverCode.eval x).2.1.length := List.length_map _
  rw [h1]
  change ((positions.eval x).map fun p ↦ starCode.eval (goodEdges.eval x, p)).length = _
  rw [List.length_map, positions_eval, List.length_range]

/-- The concrete family list at vertex position `i` is the star of `i`. -/
theorem concrete_family_getElem? (x : GraphTy.denote) (i : ℕ) (hi : i < x.1.length) :
    (vcToSetCoverCode.eval x).2.1[i]? = some (starCode.eval (goodEdges.eval x, i)) := by
  change ((positions.eval x).map fun p ↦ starCode.eval (goodEdges.eval x, p))[i]? = _
  rw [List.getElem?_map, positions_eval,
    List.getElem?_eq_getElem (by rwa [List.length_range]), List.getElem_range]
  rfl

/-- Membership in a `univ.filter` over a `Fin`-indexed universe, stated with an
abstract bound so that no `Ty.denote` unfolding is needed. -/
theorem mem_univ_filter_mem_list {N : ℕ} (ixs : List ℕ) (u : Fin N) :
    u ∈ (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ∈ ixs) ↔ (u : ℕ) ∈ ixs := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in the decoded family set at vertex position `i`: the edge
position `u` belongs to the star of `i` exactly when the `u`-th sanitized edge
has `i` as an endpoint. -/
theorem mem_decoded_family (x : GraphTy.denote) (i : ℕ)
    (hi : i < (decodeSetCover (vcToSetCoverCode.eval x)).family.length)
    (u : Fin (vcToSetCoverCode.eval x).1.length) :
    u ∈ (decodeSetCover (vcToSetCoverCode.eval x)).family[i] ↔
      ∃ q : ℕ × ℕ, (goodEdges.eval x)[(u : ℕ)]? = some q ∧ (q.1 = i ∨ q.2 = i) := by
  have hlen : (decodeSetCover (vcToSetCoverCode.eval x)).family.length
      = (vcToSetCoverCode.eval x).2.1.length := List.length_map _
  have hi2 : i < (vcToSetCoverCode.eval x).2.1.length := hlen ▸ hi
  have hi' : i < x.1.length := family_length x ▸ hi
  have hset : (decodeSetCover (vcToSetCoverCode.eval x)).family[i] =
      (Finset.univ.filter fun j : Fin (vcToSetCoverCode.eval x).1.length ↦
        (j : ℕ) ∈ (vcToSetCoverCode.eval x).2.1[i]) := List.getElem_map _
  have hc := concrete_family_getElem? x i hi'
  rw [List.getElem?_eq_getElem hi2] at hc
  rw [hset, Option.some_inj.mp hc]
  exact (mem_univ_filter_mem_list _ u).trans (mem_starCode _ _ _)

/-! ## Correctness

The decoded input graph is `fromRel` over raw index-pair membership, and
`goodEdges` keeps exactly the pairs that `fromRel` turns into adjacencies, so
"cover every edge of the decoded graph" and "cover every sanitized edge
position" are the same condition. -/

/-- **The bridged reduction**: the program `vcToSetCoverCode` is a correct
VERTEX COVER → SET COVER reduction on concrete instances. Polynomial cost and
size bounds come from the generic theorem; correctness is proved directly on
the decoded instances (the abstract reduction's `Fintype.equivFin` machinery is
noncomputable and is not transported). -/
def vcToSetCoverCertified :
    CertifiedReduction Concrete.VERTEX_COVER Concrete.SET_COVER where
  code := vcToSetCoverCode
  correct x := by
    classical
    have hfl : (decodeSetCover (vcToSetCoverCode.eval x)).family.length = x.1.length :=
      family_length x
    have hUl : (vcToSetCoverCode.eval x).1.length = (goodEdges.eval x).length :=
      elements_length x
    change (∃ c : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsVertexCover ↑c ∧ c.card ≤ x.2.2) ↔
      ∃ s : Finset (Fin (decodeSetCover (vcToSetCoverCode.eval x)).family.length),
        (∀ u : Fin (vcToSetCoverCode.eval x).1.length,
            ∃ i ∈ s, u ∈ (decodeSetCover (vcToSetCoverCode.eval x)).family[i.1]) ∧
          s.card ≤ x.2.2
    constructor
    · rintro ⟨c, hc, hcard⟩
      rw [isVertexCover_iff_goodEdges] at hc
      refine ⟨c.map (finCongr hfl).symm.toEmbedding, ?_, ?_⟩
      · intro u
        have hu : (u : ℕ) < (goodEdges.eval x).length := hUl ▸ u.isLt
        have hmem : (goodEdges.eval x)[(u : ℕ)] ∈ goodEdges.eval x := List.getElem_mem hu
        obtain ⟨-, h1, h2, -⟩ := goodEdges_spec x hmem
        have hget : (goodEdges.eval x)[(u : ℕ)]? = some (goodEdges.eval x)[(u : ℕ)] :=
          List.getElem?_eq_getElem hu
        rcases hc _ hmem h1 h2 with hin | hin
        · refine ⟨(finCongr hfl).symm ⟨(goodEdges.eval x)[(u : ℕ)].1, h1⟩,
            Finset.mem_map_of_mem _ hin, ?_⟩
          rw [mem_decoded_family]
          exact ⟨(goodEdges.eval x)[(u : ℕ)], hget, Or.inl rfl⟩
        · refine ⟨(finCongr hfl).symm ⟨(goodEdges.eval x)[(u : ℕ)].2, h2⟩,
            Finset.mem_map_of_mem _ hin, ?_⟩
          rw [mem_decoded_family]
          exact ⟨(goodEdges.eval x)[(u : ℕ)], hget, Or.inr rfl⟩
      · rw [Finset.card_map]
        exact hcard
    · rintro ⟨s, hs, hcard⟩
      refine ⟨s.map (finCongr hfl).toEmbedding, ?_, ?_⟩
      · rw [isVertexCover_iff_goodEdges]
        intro q hq h1 h2
        obtain ⟨u0, hu0lt, hu0eq⟩ := List.getElem_of_mem hq
        have hu0 : (goodEdges.eval x)[u0]? = some q := by
          rw [List.getElem?_eq_getElem hu0lt, hu0eq]
        obtain ⟨i, his, hiu⟩ := hs ⟨u0, hUl ▸ hu0lt⟩
        rw [mem_decoded_family] at hiu
        obtain ⟨q', hq', hor⟩ := hiu
        have hqq : q' = q := by
          rw [show ((⟨u0, hUl ▸ hu0lt⟩ : Fin (vcToSetCoverCode.eval x).1.length) : ℕ)
            = u0 from rfl, hu0] at hq'
          exact (Option.some_inj.mp hq').symm
        subst hqq
        have hmapmem : (finCongr hfl) i ∈ s.map (finCongr hfl).toEmbedding :=
          Finset.mem_map_of_mem _ his
        rcases hor with h | h
        · left
          have heq : (⟨q'.1, h1⟩ : (decodeGraph x).V) = (finCongr hfl) i := Fin.ext h
          rw [heq]
          exact hmapmem
        · right
          have heq : (⟨q'.2, h2⟩ : (decodeGraph x).V) = (finCongr hfl) i := Fin.ext h
          rw [heq]
          exact hmapmem
      · rw [Finset.card_map]
        exact hcard

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.VERTEX_COVER ⟶ᵣ Concrete.SET_COVER :=
  vcToSetCoverCertified.toReduction

end Cert
end Hardness

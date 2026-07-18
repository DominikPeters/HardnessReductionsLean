import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.DominatingSet
import HardnessReductions.Graph.DominatingSet.FromVertexCover

/-!
# Vertex Cover → Dominating Set, certified

The classical edge-vertex gadget as a program of the builder language, and the
bridged reduction on concrete instances. Each edge of the input becomes a
triangle: one fresh "tip" vertex per edge, joined to both endpoints.

Because decoded concrete inputs can contain *duplicate* edges, there is no
bijection between the concrete gadget's tip vertices and `edgeFinset`, so the
abstract reduction `exists_vertexCover_iff_exists_dominatingSet` cannot be
transported. We redo the argument directly on the decoded graphs — it survives
duplicates: twin triangle tips are dominated exactly like their originals, and
collapsing a tip to a chosen endpoint of its own edge works verbatim.

The threshold correction `k ↦ k + #isolated` is honest under our size model
(isolated vertices are represented explicitly): an isolated vertex of the input
can only be dominated by itself.
-/

namespace Hardness
namespace Cert

open SimpleGraph

/-! ## The program

The edge-list sanitizer `goodEdges` is shared graph-encoding toolkit
(`Graph/Encoding.lean`). -/

/-- Output vertex list: the input labels, then one ignored label per sanitized
edge (its first endpoint). Only the length `n + m` matters. -/
def outVertices : Code GraphTy (.list .nat) :=
  .comp (.pair gVertices (.comp goodEdges (.listMap .fst))) .listAppend

/-- Triangle edges for one enumerated sanitized edge `(n, ((a, b), e))`:
`[(a, n + e), (b, n + e)]`. -/
def triEdges : Code (.pair .nat (.pair (.pair .nat .nat) .nat)) (.list (.pair .nat .nat)) :=
  .comp
    (.pair
      (.comp (.pair (.comp (.comp .snd .fst) .fst)
                    (.comp (.pair .fst (.comp .snd .snd)) .natAdd)) .listSingle)
      (.comp (.pair (.comp (.comp .snd .fst) .snd)
                    (.comp (.pair .fst (.comp .snd .snd)) .natAdd)) .listSingle))
    .listAppend

/-- All triangle edges: over the enumeration of `goodEdges`, the two tip edges
for each sanitized edge, flattened. -/
def triEdgesAll : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair gNumVertices (.comp goodEdges .listEnum))
    (.comp (.listMapEnv triEdges) .listJoin)

/-- Output edge list: the sanitized edges plus all triangle edges. -/
def outEdges : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair goodEdges triEdgesAll) .listAppend

/-- Incidence test for a position `p` (environment) against a raw edge `(a, b)`:
does the edge touch `p`? -/
def edgeTouchTest : Code (.pair .nat (.pair .nat .nat)) .bool :=
  .comp (.pair (.comp (.pair (.comp .snd .fst) .fst) .natEq)
               (.comp (.pair (.comp .snd .snd) .fst) .natEq)) .boolOr

/-- Isolation test for a position `p` against the sanitized edge list
(environment): no sanitized edge touches `p`. -/
def isolatedKeep : Code (.pair (.list (.pair .nat .nat)) .nat) .bool :=
  .comp
    (.pair (.const .nat 1)
      (.comp (.pair .snd .fst)
        (.comp (.listMapEnv edgeTouchTest) (.comp (.listFilter .id) .listLen))))
    (.comp .natLe .boolNot)

/-- Keep-or-drop for `isolatedKeep`. -/
def isolatedKeepOrDrop : Code (.pair (.list (.pair .nat .nat)) .nat) (.list .nat) :=
  .branch isolatedKeep (.comp .snd .listSingle) (.const (.list .nat) [])

/-- The list of isolated positions: positions touched by no sanitized edge. -/
def isolatedList : Code GraphTy (.list .nat) :=
  .comp (.pair goodEdges positions) (.comp (.listMapEnv isolatedKeepOrDrop) .listJoin)

/-- The number of isolated positions. -/
def numIsolated : Code GraphTy .nat := .comp isolatedList .listLen

/-- Output threshold: `k + #isolated`. -/
def outThreshold : Code GraphTy .nat := .comp (.pair gThreshold numIsolated) .natAdd

/-- The Vertex Cover → Dominating Set instance map as a program. -/
def vcToDomSetCode : Code GraphTy GraphTy :=
  .pair outVertices (.pair outEdges outThreshold)

/-- Three vertices (labels `5, 7, 9` ignored — vertices are positions), one
in-range edge `0 — 1`, one junk edge `(2, 7)` sanitized away, threshold `1`.
Output: four vertices (the extra label `0` is the tip's ignored first endpoint),
the original edge plus the two triangle edges to tip position `3`, threshold
`1 + 1 = 2` (position `2` is isolated). -/
example : vcToDomSetCode.eval ([5, 7, 9], ([(0, 1), (2, 7)], 1)) =
    ([5, 7, 9, 0], ([(0, 1), (0, 3), (1, 3)], 2)) := by rfl

/-- Output vertex count is `n + m`. -/
theorem outVertices_length (x : GraphTy.denote) :
    (outVertices.eval x).length = x.1.length + (goodEdges.eval x).length := by
  change (x.1 ++ (goodEdges.eval x).map (fun p => p.1)).length = _
  rw [List.length_append, List.length_map]

/-! ## Specifications of the pieces -/

/-- `edgeTouchTest` decides incidence of an edge with a position. -/
theorem edgeTouchTest_eval (p : ℕ) (q : ℕ × ℕ) :
    edgeTouchTest.eval (p, q) = true ↔ q.1 = p ∨ q.2 = p := by
  have h : edgeTouchTest.eval (p, q) = (decide (q.1 = p) || decide (q.2 = p)) := rfl
  rw [h, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-- `isolatedKeep` decides isolation: no sanitized edge touches the position. -/
theorem isolatedKeep_eval (es : List (ℕ × ℕ)) (p : ℕ) :
    isolatedKeep.eval (es, p) = true ↔ ∀ q ∈ es, q.1 ≠ p ∧ q.2 ≠ p := by
  have h : isolatedKeep.eval (es, p) =
      !decide (1 ≤ ((es.map fun q ↦ edgeTouchTest.eval (p, q)).filter fun b ↦ b).length) := rfl
  rw [h, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le, Nat.lt_one_iff,
    List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro hnil q hq
    have hb : ¬ (edgeTouchTest.eval (p, q) = true) :=
      hnil (edgeTouchTest.eval (p, q)) (List.mem_map_of_mem hq)
    have hno : ¬ (q.1 = p ∨ q.2 = p) := fun hor ↦ hb ((edgeTouchTest_eval p q).mpr hor)
    exact ⟨fun hh ↦ hno (Or.inl hh), fun hh ↦ hno (Or.inr hh)⟩
  · rintro hall b hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    intro hcon
    rcases (edgeTouchTest_eval p q).mp hcon with hh | hh
    · exact (hall q hq).1 hh
    · exact (hall q hq).2 hh

/-- The isolated-position list is the filter of `range n` by isolation. -/
theorem isolatedList_eq (x : GraphTy.denote) :
    isolatedList.eval x =
      (List.range x.1.length).filter fun p ↦ isolatedKeep.eval (goodEdges.eval x, p) := by
  have h : isolatedList.eval x =
      ((positions.eval x).map fun p ↦
        if isolatedKeep.eval (goodEdges.eval x, p) = true then [p] else []).flatten := rfl
  rw [h, flatten_map_ite_eq_filter, positions_eval]

/-- Membership in the isolated-position list. -/
theorem mem_isolatedList (x : GraphTy.denote) (p : ℕ) :
    p ∈ isolatedList.eval x ↔
      p < x.1.length ∧ ∀ q ∈ goodEdges.eval x, q.1 ≠ p ∧ q.2 ≠ p := by
  rw [isolatedList_eq, List.mem_filter, List.mem_range]
  exact and_congr_right fun _ ↦ isolatedKeep_eval _ _

/-- The isolated-position list has no duplicates. -/
theorem nodup_isolatedList (x : GraphTy.denote) : (isolatedList.eval x).Nodup := by
  rw [isolatedList_eq]
  exact List.Nodup.filter _ (List.nodup_range)

/-- Membership in the triangle-edge list: `(a, b)` is a triangle edge exactly
when `b` is the tip of some sanitized edge and `a` is one of its endpoints. -/
theorem mem_triEdgesAll (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ triEdgesAll.eval x ↔
      ∃ e : ℕ, ∃ q : ℕ × ℕ, (goodEdges.eval x)[e]? = some q ∧
        b = x.1.length + e ∧ (a = q.1 ∨ a = q.2) := by
  have h : triEdgesAll.eval x =
      ((goodEdges.eval x).zipIdx.map fun t ↦
        [(t.1.1, x.1.length + t.2), (t.1.2, x.1.length + t.2)]).flatten := rfl
  rw [h, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hmem⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hL
    rw [List.mem_zipIdx_iff_getElem?] at ht
    refine ⟨t.2, t.1, ht, ?_⟩
    have hm : (a = t.1.1 ∧ b = x.1.length + t.2) ∨ (a = t.1.2 ∧ b = x.1.length + t.2) := by
      simpa using hmem
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h2, Or.inl h1⟩
    · exact ⟨h2, Or.inr h1⟩
  · rintro ⟨e, q, hq, rfl, hor⟩
    refine ⟨[(q.1, x.1.length + e), (q.2, x.1.length + e)],
      List.mem_map.mpr ⟨(q, e), ?_, rfl⟩, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      exact hq
    · rcases hor with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- Both endpoints of a sanitized edge are input positions. -/
theorem goodEdges_lt (x : GraphTy.denote) {a b : ℕ} (h : (a, b) ∈ goodEdges.eval x) :
    a < x.1.length ∧ b < x.1.length := by
  obtain ⟨-, h1, h2, -⟩ := goodEdges_spec x h
  exact ⟨h1, h2⟩

/-- A triangle edge runs from an input position to a tip. -/
theorem triEdgesAll_bounds (x : GraphTy.denote) {a b : ℕ}
    (h : (a, b) ∈ triEdgesAll.eval x) : a < x.1.length ∧ x.1.length ≤ b := by
  obtain ⟨e, q, hq, rfl, hor⟩ := (mem_triEdgesAll x a b).mp h
  have hqmem : q ∈ goodEdges.eval x := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hq
    exact heq ▸ List.getElem_mem hlt
  obtain ⟨h1, h2⟩ := goodEdges_lt x (a := q.1) (b := q.2) (by simpa using hqmem)
  refine ⟨?_, Nat.le_add_right _ _⟩
  rcases hor with rfl | rfl
  · exact h1
  · exact h2

/-- The output edge list splits into sanitized edges and triangle edges. -/
theorem mem_outEdges (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ (vcToDomSetCode.eval x).2.1 ↔
      (a, b) ∈ goodEdges.eval x ∨ (a, b) ∈ triEdgesAll.eval x := by
  change (a, b) ∈ goodEdges.eval x ++ triEdgesAll.eval x ↔ _
  exact List.mem_append

/-- The output vertex count. -/
theorem out_length (x : GraphTy.denote) :
    (vcToDomSetCode.eval x).1.length = x.1.length + (goodEdges.eval x).length :=
  outVertices_length x

/-! ## Adjacency in the gadget

Sanitized edges have both endpoints `< n`; triangle edges run from an endpoint
`< n` to a tip `≥ n`. So adjacency splits cleanly by which side of `n` the two
vertices lie on: two input positions are adjacent exactly as in the decoded
input graph, a tip's only neighbours are the endpoints of its own edge, and two
tips are never adjacent. -/

/-- Adjacency in the decoded output graph, unfolded. -/
theorem adj_iff (x : GraphTy.denote) (u v : Fin (vcToDomSetCode.eval x).1.length) :
    (decodeGraph (vcToDomSetCode.eval x)).G.Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ (vcToDomSetCode.eval x).2.1 ∨
        ((v : ℕ), (u : ℕ)) ∈ (vcToDomSetCode.eval x).2.1) := by
  rw [show (decodeGraph (vcToDomSetCode.eval x)).G = SimpleGraph.fromRel
    (fun i j : Fin (vcToDomSetCode.eval x).1.length ↦
      ((i : ℕ), (j : ℕ)) ∈ (vcToDomSetCode.eval x).2.1) from rfl, SimpleGraph.fromRel_adj]

/-- Two input positions are adjacent in the gadget exactly when they are
adjacent in the decoded input graph. -/
theorem adj_input (x : GraphTy.denote) (u v : Fin (vcToDomSetCode.eval x).1.length)
    (hu : (u : ℕ) < x.1.length) (hv : (v : ℕ) < x.1.length) :
    (decodeGraph (vcToDomSetCode.eval x)).G.Adj u v ↔
      (decodeGraph x).G.Adj ⟨(u : ℕ), hu⟩ ⟨(v : ℕ), hv⟩ := by
  rw [adj_iff, show (decodeGraph x).G = SimpleGraph.fromRel
    (fun i j : Fin x.1.length ↦ ((i : ℕ), (j : ℕ)) ∈ x.2.1) from rfl, SimpleGraph.fromRel_adj]
  have hL : (u ≠ v) ↔ ((u : ℕ) ≠ (v : ℕ)) :=
    ⟨fun h hh ↦ h (Fin.ext hh), fun h hh ↦ h (congrArg Fin.val hh)⟩
  have hR : ((⟨(u : ℕ), hu⟩ : Fin x.1.length) ≠ ⟨(v : ℕ), hv⟩) ↔ ((u : ℕ) ≠ (v : ℕ)) := by
    constructor
    · intro h hh
      exact h (Fin.ext hh)
    · intro h hh
      apply h
      simpa using hh
  rw [hL, hR]
  constructor
  · rintro ⟨hne, hor⟩
    refine ⟨hne, ?_⟩
    rcases hor with hm | hm
    · rcases (mem_outEdges x _ _).mp hm with hg | ht
      · exact Or.inl (goodEdges_spec x hg).1
      · exact absurd (triEdgesAll_bounds x ht).2 (Nat.not_le.mpr hv)
    · rcases (mem_outEdges x _ _).mp hm with hg | ht
      · exact Or.inr (goodEdges_spec x hg).1
      · exact absurd (triEdgesAll_bounds x ht).2 (Nat.not_le.mpr hu)
  · rintro ⟨hne', hor⟩
    refine ⟨hne', ?_⟩
    rcases hor with hm | hm
    · exact Or.inl ((mem_outEdges x _ _).mpr
        (Or.inl ((mem_goodEdges x _ _).mpr ⟨hm, hu, hv, hne'⟩)))
    · exact Or.inr ((mem_outEdges x _ _).mpr
        (Or.inl ((mem_goodEdges x _ _).mpr ⟨hm, hv, hu, hne'.symm⟩)))

/-- A tip's neighbours are exactly the endpoints of its own sanitized edge. In
particular two tips are never adjacent. -/
theorem adj_tip (x : GraphTy.denote) (u v : Fin (vcToDomSetCode.eval x).1.length)
    (hu : x.1.length ≤ (u : ℕ)) :
    (decodeGraph (vcToDomSetCode.eval x)).G.Adj u v ↔
      ∃ q : ℕ × ℕ, (goodEdges.eval x)[(u : ℕ) - x.1.length]? = some q ∧
        ((v : ℕ) = q.1 ∨ (v : ℕ) = q.2) := by
  rw [adj_iff]
  constructor
  · rintro ⟨hne, hor⟩
    rcases hor with hm | hm
    · rcases (mem_outEdges x _ _).mp hm with hg | ht
      · exact absurd (goodEdges_lt x hg).1 (Nat.not_lt.mpr hu)
      · exact absurd (triEdgesAll_bounds x ht).1 (Nat.not_lt.mpr hu)
    · rcases (mem_outEdges x _ _).mp hm with hg | ht
      · exact absurd (goodEdges_lt x hg).2 (Nat.not_lt.mpr hu)
      · obtain ⟨e, q, hq, hue, hor2⟩ := (mem_triEdgesAll x _ _).mp ht
        have he : e = (u : ℕ) - x.1.length := by omega
        exact ⟨q, he ▸ hq, hor2⟩
  · rintro ⟨q, hq, hor⟩
    have hqmem : q ∈ goodEdges.eval x := by
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hq
      exact heq ▸ List.getElem_mem hlt
    have hvlt : (v : ℕ) < x.1.length := by
      obtain ⟨h1, h2⟩ := goodEdges_lt x (a := q.1) (b := q.2) (by simpa using hqmem)
      rcases hor with hh | hh
      · exact hh ▸ h1
      · exact hh ▸ h2
    have hne : u ≠ v := by
      intro hh
      rw [hh] at hu
      omega
    refine ⟨hne, Or.inr ((mem_outEdges x _ _).mpr (Or.inr
      ((mem_triEdgesAll x _ _).mpr ⟨(u : ℕ) - x.1.length, q, hq, by omega, hor⟩)))⟩

/-! ## Counting isolated positions -/

/-- The number of `Fin N` positions listed in a duplicate-free list of in-range
naturals is the length of the list. -/
theorem card_filter_val_mem {N : ℕ} (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < N) :
    (Finset.univ.filter fun u : Fin N ↦ (u : ℕ) ∈ L).card = L.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij' (fun u _ ↦ (u : ℕ))
    (fun a ha ↦ (⟨a, hlt a (List.mem_toFinset.mp ha)⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact List.mem_toFinset.mpr ha.2
  · intro a ha
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, List.mem_toFinset.mp ha⟩
  · intro a _
    rfl
  · intro a _
    rfl

/-! ## The two directions -/

/-- Embedding of input positions into gadget vertex positions. -/
def inEmb (x : GraphTy.denote) (i : Fin x.1.length) :
    Fin (vcToDomSetCode.eval x).1.length :=
  ⟨(i : ℕ), by have h := i.isLt; have h2 := out_length x; omega⟩

/-- The isolated input positions, as gadget vertices. -/
def isoOut (x : GraphTy.denote) : Finset (Fin (vcToDomSetCode.eval x).1.length) :=
  Finset.univ.filter fun u ↦ (u : ℕ) ∈ isolatedList.eval x

/-- The isolated input positions, as input vertices. -/
def isoIn (x : GraphTy.denote) : Finset (Fin x.1.length) :=
  Finset.univ.filter fun i ↦ (i : ℕ) ∈ isolatedList.eval x

theorem card_isoOut (x : GraphTy.denote) :
    (isoOut x).card = (isolatedList.eval x).length := by
  refine card_filter_val_mem _ (nodup_isolatedList x) fun a ha ↦ ?_
  have h1 := ((mem_isolatedList x a).mp ha).1
  have h2 := out_length x
  omega

theorem card_isoIn (x : GraphTy.denote) :
    (isoIn x).card = (isolatedList.eval x).length :=
  card_filter_val_mem _ (nodup_isolatedList x) fun a ha ↦ ((mem_isolatedList x a).mp ha).1

/-- An adjacency of the decoded input graph, from a sanitized edge. -/
theorem adj_of_mem_goodEdges (x : GraphTy.denote) {q : ℕ × ℕ} (hq : q ∈ goodEdges.eval x)
    (h1 : q.1 < x.1.length) (h2 : q.2 < x.1.length) :
    (decodeGraph x).G.Adj ⟨q.1, h1⟩ ⟨q.2, h2⟩ := by
  obtain ⟨hmem, -, -, hne⟩ := goodEdges_spec x hq
  rw [show (decodeGraph x).G = SimpleGraph.fromRel
    (fun a b : Fin x.1.length ↦ ((a : ℕ), (b : ℕ)) ∈ x.2.1) from rfl, SimpleGraph.fromRel_adj]
  refine ⟨fun hh ↦ hne ?_, Or.inl hmem⟩
  simpa using hh

/-- **Forward**: a vertex cover of the input yields a dominating set of the
gadget, namely the cover together with the isolated positions. -/
theorem isDominatingSet_of_isVertexCover (x : GraphTy.denote) (c : Finset (decodeGraph x).V)
    (hc : (decodeGraph x).G.IsVertexCover ↑c) :
    IsDominatingSet (decodeGraph (vcToDomSetCode.eval x)).G ((c.image (inEmb x)) ∪ isoOut x) := by
  suffices h : ∀ v : Fin (vcToDomSetCode.eval x).1.length,
      ∃ u ∈ (c.image (inEmb x)) ∪ isoOut x,
        u = v ∨ (decodeGraph (vcToDomSetCode.eval x)).G.Adj u v by
    exact h
  intro v
  by_cases hv : (v : ℕ) < x.1.length
  · by_cases hiso : (v : ℕ) ∈ isolatedList.eval x
    · exact ⟨v, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩),
        Or.inl rfl⟩
    · have htouch : ∃ q ∈ goodEdges.eval x, q.1 = (v : ℕ) ∨ q.2 = (v : ℕ) := by
        by_contra hcon
        refine hiso ((mem_isolatedList x _).mpr ⟨hv, fun q hq ↦ ⟨?_, ?_⟩⟩)
        · intro hh
          exact hcon ⟨q, hq, Or.inl hh⟩
        · intro hh
          exact hcon ⟨q, hq, Or.inr hh⟩
      obtain ⟨q, hq, hqv⟩ := htouch
      obtain ⟨hmem, h1, h2, hne⟩ := goodEdges_spec x hq
      have hcov := hc (adj_of_mem_goodEdges x hq h1 h2)
      rw [Finset.mem_coe, Finset.mem_coe] at hcov
      rcases hcov with hin | hin
      · refine ⟨inEmb x ⟨q.1, h1⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hin), ?_⟩
        by_cases heq : q.1 = (v : ℕ)
        · exact Or.inl (Fin.ext heq)
        · refine Or.inr ?_
          rw [adj_input x _ v h1 hv]
          have hv2 : (⟨(v : ℕ), hv⟩ : Fin x.1.length) = ⟨q.2, h2⟩ :=
            Fin.ext (hqv.resolve_left heq).symm
          rw [hv2]
          exact adj_of_mem_goodEdges x hq h1 h2
      · refine ⟨inEmb x ⟨q.2, h2⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hin), ?_⟩
        by_cases heq : q.2 = (v : ℕ)
        · exact Or.inl (Fin.ext heq)
        · refine Or.inr ?_
          rw [adj_input x _ v h2 hv]
          have hv2 : (⟨(v : ℕ), hv⟩ : Fin x.1.length) = ⟨q.1, h1⟩ :=
            Fin.ext (hqv.resolve_right heq).symm
          rw [hv2]
          exact (adj_of_mem_goodEdges x hq h1 h2).symm
  · push Not at hv
    have hlt : (v : ℕ) - x.1.length < (goodEdges.eval x).length := by
      have h1 := v.isLt
      have h2 := out_length x
      omega
    have hqmem : (goodEdges.eval x)[(v : ℕ) - x.1.length]'hlt ∈ goodEdges.eval x :=
      List.getElem_mem hlt
    obtain ⟨hmem, h1, h2, hne⟩ := goodEdges_spec x hqmem
    have hqget : (goodEdges.eval x)[(v : ℕ) - x.1.length]? =
        some ((goodEdges.eval x)[(v : ℕ) - x.1.length]'hlt) := List.getElem?_eq_getElem hlt
    have hcov := hc (adj_of_mem_goodEdges x hqmem h1 h2)
    rw [Finset.mem_coe, Finset.mem_coe] at hcov
    rcases hcov with hin | hin
    · refine ⟨inEmb x ⟨_, h1⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hin),
        Or.inr ?_⟩
      exact ((adj_tip x v _ hv).mpr ⟨_, hqget, Or.inl rfl⟩).symm
    · refine ⟨inEmb x ⟨_, h2⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hin),
        Or.inr ?_⟩
      exact ((adj_tip x v _ hv).mpr ⟨_, hqget, Or.inr rfl⟩).symm

/-- Isolated positions can only be dominated by themselves, so every dominating
set of the gadget contains all of them. -/
theorem isoOut_subset_of_isDominatingSet (x : GraphTy.denote)
    (d : Finset (Fin (vcToDomSetCode.eval x).1.length))
    (hd : IsDominatingSet (decodeGraph (vcToDomSetCode.eval x)).G d) : isoOut x ⊆ d := by
  intro u hu
  rw [isoOut, Finset.mem_filter] at hu
  obtain ⟨hulen, hnotouch⟩ := (mem_isolatedList x (u : ℕ)).mp hu.2
  have hd' : ∀ v : Fin (vcToDomSetCode.eval x).1.length,
      ∃ w : Fin (vcToDomSetCode.eval x).1.length, w ∈ d ∧
        (w = v ∨ (decodeGraph (vcToDomSetCode.eval x)).G.Adj w v) := by
    intro v
    obtain ⟨w, hw, hor⟩ := hd v
    exact ⟨w, hw, hor⟩
  obtain ⟨w, hw, hor⟩ := hd' u
  rcases hor with rfl | hadj
  · exact hw
  · exfalso
    by_cases hwlt : (w : ℕ) < x.1.length
    · rw [adj_input x w u hwlt hulen, show (decodeGraph x).G = SimpleGraph.fromRel
        (fun a b : Fin x.1.length ↦ ((a : ℕ), (b : ℕ)) ∈ x.2.1) from rfl,
        SimpleGraph.fromRel_adj] at hadj
      obtain ⟨hne, hmem⟩ := hadj
      have hne' : (w : ℕ) ≠ (u : ℕ) := by
        intro hh
        exact hne (Fin.ext hh)
      rcases hmem with hm | hm
      · exact (hnotouch _ ((mem_goodEdges x _ _).mpr ⟨hm, hwlt, hulen, hne'⟩)).2 rfl
      · exact (hnotouch _ ((mem_goodEdges x _ _).mpr ⟨hm, hulen, hwlt, hne'.symm⟩)).1 rfl
    · push Not at hwlt
      obtain ⟨q, hq, hor2⟩ := (adj_tip x w u hwlt).mp hadj
      have hqmem : q ∈ goodEdges.eval x := by
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hq
        exact heq ▸ List.getElem_mem hlt
      rcases hor2 with hh | hh
      · exact (hnotouch q hqmem).1 hh.symm
      · exact (hnotouch q hqmem).2 hh.symm

/-- Collapse a gadget vertex to an input position: input positions stay put,
a tip goes to the first endpoint of its own edge. -/
def collapse (x : GraphTy.denote) (u : Fin (vcToDomSetCode.eval x).1.length) :
    Fin x.1.length :=
  if h : (u : ℕ) < x.1.length then ⟨(u : ℕ), h⟩
  else
    have hlt : (u : ℕ) - x.1.length < (goodEdges.eval x).length := by
      have h1 := u.isLt
      have h2 := out_length x
      omega
    ⟨((goodEdges.eval x)[(u : ℕ) - x.1.length]'hlt).1,
      (goodEdges_spec x (List.getElem_mem hlt)).2.1⟩

theorem collapse_of_lt (x : GraphTy.denote) (u : Fin (vcToDomSetCode.eval x).1.length)
    (h : (u : ℕ) < x.1.length) : collapse x u = ⟨(u : ℕ), h⟩ := dif_pos h

theorem collapse_val_of_ge (x : GraphTy.denote) (u : Fin (vcToDomSetCode.eval x).1.length)
    (h : x.1.length ≤ (u : ℕ)) (hlt : (u : ℕ) - x.1.length < (goodEdges.eval x).length) :
    ((collapse x u : ℕ)) = ((goodEdges.eval x)[(u : ℕ) - x.1.length]'hlt).1 := by
  rw [collapse, dif_neg (Nat.not_lt.mpr h)]

/-- The vertex cover extracted from a dominating set: collapse every gadget
vertex, then discard the isolated positions (which the dominating set was
forced to contain). -/
def collapsedCover (x : GraphTy.denote)
    (d : Finset (Fin (vcToDomSetCode.eval x).1.length)) : Finset (decodeGraph x).V :=
  (d.image (collapse x)) \ isoIn x

/-- **Backward**: a dominating set of the gadget yields a vertex cover of the
input — collapse each tip onto an endpoint of its own edge, then discard the
isolated positions. -/
theorem isVertexCover_of_isDominatingSet (x : GraphTy.denote)
    (d : Finset (Fin (vcToDomSetCode.eval x).1.length))
    (hd : IsDominatingSet (decodeGraph (vcToDomSetCode.eval x)).G d) :
    (decodeGraph x).G.IsVertexCover ↑(collapsedCover x d) := by
  have hd' : ∀ v : Fin (vcToDomSetCode.eval x).1.length,
      ∃ w : Fin (vcToDomSetCode.eval x).1.length, w ∈ d ∧
        (w = v ∨ (decodeGraph (vcToDomSetCode.eval x)).G.Adj w v) := by
    intro v
    obtain ⟨w, hw, hor⟩ := hd v
    exact ⟨w, hw, hor⟩
  rw [isVertexCover_iff_goodEdges]
  intro q hq h1 h2
  obtain ⟨e, helt, heq⟩ := List.getElem_of_mem hq
  have htiplt : x.1.length + e < (vcToDomSetCode.eval x).1.length := by
    have h3 := out_length x
    omega
  have hqget : (goodEdges.eval x)[e]? = some q := by
    rw [List.getElem?_eq_getElem helt, heq]
  obtain ⟨w, hw, hor⟩ := hd' ⟨x.1.length + e, htiplt⟩
  -- in either case the collapse of `w` is an endpoint of `q`
  have hcol : ((collapse x w : ℕ)) = q.1 ∨ ((collapse x w : ℕ)) = q.2 := by
    rcases hor with heqw | hadj
    · left
      have hwval : ((w : ℕ)) = x.1.length + e := by rw [heqw]
      have hge : x.1.length ≤ ((w : ℕ)) := by omega
      have hlt : ((w : ℕ)) - x.1.length < (goodEdges.eval x).length := by omega
      rw [collapse_val_of_ge x w hge hlt]
      have hee : ((w : ℕ)) - x.1.length = e := by omega
      simp only [hee, heq]
    · have hge : x.1.length ≤
          ((⟨x.1.length + e, htiplt⟩ : Fin (vcToDomSetCode.eval x).1.length) : ℕ) :=
        Nat.le_add_right _ _
      obtain ⟨q', hq', hor2⟩ := (adj_tip x ⟨x.1.length + e, htiplt⟩ w hge).mp hadj.symm
      have hee : ((⟨x.1.length + e, htiplt⟩ : Fin (vcToDomSetCode.eval x).1.length) : ℕ)
          - x.1.length = e := by simp
      rw [hee, hqget] at hq'
      obtain rfl : q' = q := (Option.some_inj.mp hq').symm ▸ rfl
      have hwlt : ((w : ℕ)) < x.1.length := by
        rcases hor2 with hh | hh
        · exact hh ▸ h1
        · exact hh ▸ h2
      rw [collapse_of_lt x w hwlt]
      exact hor2
  -- the collapse lies in the constructed cover
  have hmemimg : collapse x w ∈ d.image (collapse x) := Finset.mem_image_of_mem _ hw
  have hnotiso : collapse x w ∉ isoIn x := by
    rw [isoIn, Finset.mem_filter]
    rintro ⟨-, hiso⟩
    obtain ⟨-, hnot⟩ := (mem_isolatedList x _).mp hiso
    rcases hcol with hh | hh
    · exact (hnot q hq).1 hh.symm
    · exact (hnot q hq).2 hh.symm
  have hmem : collapse x w ∈ collapsedCover x d :=
    Finset.mem_sdiff.mpr ⟨hmemimg, hnotiso⟩
  rcases hcol with hh | hh
  · refine Or.inl ?_
    have heqf : collapse x w = (⟨q.1, h1⟩ : Fin x.1.length) := Fin.ext hh
    exact heqf ▸ hmem
  · refine Or.inr ?_
    have heqf : collapse x w = (⟨q.2, h2⟩ : Fin x.1.length) := Fin.ext hh
    exact heqf ▸ hmem

/-- Isolated positions survive the collapse, so they are covered by the image. -/
theorem isoIn_subset_image (x : GraphTy.denote)
    (d : Finset (Fin (vcToDomSetCode.eval x).1.length))
    (hd : IsDominatingSet (decodeGraph (vcToDomSetCode.eval x)).G d) :
    isoIn x ⊆ d.image (collapse x) := by
  intro s hs
  rw [isoIn, Finset.mem_filter] at hs
  have hmem : inEmb x s ∈ isoOut x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩
  refine Finset.mem_image.mpr ⟨inEmb x s, isoOut_subset_of_isDominatingSet x d hd hmem, ?_⟩
  rw [collapse_of_lt x (inEmb x s) s.isLt]
  exact Fin.ext rfl

/-- **The bridged reduction**: the program `vcToDomSetCode` is a correct
VERTEX COVER → DOMINATING SET reduction on concrete instances. Polynomial cost
and size bounds come from the generic theorem; correctness is proved directly
on the decoded instances, since duplicate edges in a concrete input rule out
transporting the abstract `edgeFinset`-indexed argument. -/
def vcToDomSetCertified :
    CertifiedReduction Concrete.VERTEX_COVER Concrete.DOMINATING_SET where
  code := vcToDomSetCode
  correct x := by
    classical
    change (∃ c : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsVertexCover ↑c ∧ c.card ≤ x.2.2) ↔
      ∃ d : Finset (Fin (vcToDomSetCode.eval x).1.length),
        IsDominatingSet (decodeGraph (vcToDomSetCode.eval x)).G d ∧
          d.card ≤ x.2.2 + (isolatedList.eval x).length
    constructor
    · rintro ⟨c, hc, hcard⟩
      refine ⟨(c.image (inEmb x)) ∪ isoOut x, isDominatingSet_of_isVertexCover x c hc, ?_⟩
      have h1 : ((c.image (inEmb x)) ∪ isoOut x).card
          ≤ (c.image (inEmb x)).card + (isoOut x).card := Finset.card_union_le _ _
      have h2 : (c.image (inEmb x)).card ≤ c.card := Finset.card_image_le
      have h3 := card_isoOut x
      omega
    · rintro ⟨d, hd, hcard⟩
      refine ⟨collapsedCover x d, isVertexCover_of_isDominatingSet x d hd, ?_⟩
      have h1 : (collapsedCover x d).card
          = (d.image (collapse x)).card - (isoIn x).card :=
        Finset.card_sdiff_of_subset (isoIn_subset_image x d hd)
      have h2 : (d.image (collapse x)).card ≤ d.card := Finset.card_image_le
      have h3 := card_isoIn x
      omega

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.VERTEX_COVER ⟶ᵣ Concrete.DOMINATING_SET :=
  vcToDomSetCertified.toReduction

end Cert
end Hardness

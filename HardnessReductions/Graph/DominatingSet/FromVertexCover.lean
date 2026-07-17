import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Sum
import HardnessReductions.Graph.DominatingSet
import HardnessReductions.Graph.VertexCover

/-!
# Vertex Cover → Dominating Set

The classical edge-vertex gadget: one new vertex per edge, adjacent to both
endpoints of its edge, so that every edge of `G` becomes a triangle. The
textbook reduction assumes "WLOG `G` has no isolated vertices"; our
size-model discipline represents isolated vertices explicitly, so the
reduction handles them honestly: an isolated vertex of the gadget can only be
dominated by itself, and the threshold becomes `k + #isolated`.
-/

namespace Hardness

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adjacency of the domination gadget on `V ⊕ ↥G.edgeFinset`: original
vertices keep their `G`-adjacency, the edge vertex of `e` is adjacent to the
two endpoints of `e`, and edge vertices are never adjacent to each other. -/
def domAdj : V ⊕ ↥G.edgeFinset → V ⊕ ↥G.edgeFinset → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr e => u ∈ (e : Sym2 V)
  | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
  | Sum.inr _, Sum.inr _ => False

/-- The domination gadget graph: `G` together with one new vertex per edge,
joined to both endpoints of its edge (every edge of `G` becomes a triangle).
Edge vertices are tagged by the edge itself, following the fresh-names-as-
tagged-tuples convention. -/
def domGadget : SimpleGraph (V ⊕ ↥G.edgeFinset) where
  Adj := domAdj G
  symm := by
    constructor
    rintro (u | e) (v | f) h
    · exact (h : G.Adj u v).symm
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (u | e) h
    · exact G.irrefl h
    · exact h

/-- Gadget adjacency is decidable — required by the instance fields of the
produced `GraphThresholdInstance`. -/
instance : DecidableRel (domGadget G).Adj := fun a b ↦
  match a, b with
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inl u, Sum.inr e => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | Sum.inr e, Sum.inl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable False)

omit [DecidableEq V] in
/-- The isolated vertices of `G`: those with no neighbour. The textbook
reduction assumes them away; we account for them explicitly. -/
def isolatedVerts : Finset V :=
  Finset.univ.filter fun v ↦ ∀ w, ¬ G.Adj v w

omit [DecidableEq V] in
/-- Membership in `isolatedVerts`: no neighbour at all. -/
@[simp]
theorem mem_isolatedVerts {v : V} : v ∈ isolatedVerts G ↔ ∀ w, ¬ G.Adj v w := by
  simp [isolatedVerts]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A member of an edge of `G` has a neighbour: the other endpoint. -/
theorem exists_adj_of_mem_edge {v : V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hv : v ∈ e) : ∃ w, G.Adj v w := by
  revert he hv
  induction e with
  | _ a b =>
    intro he hv
    rw [G.mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨b, he⟩
    · exact ⟨a, he.symm⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every edge of `G`, as a `Sym2`, contains a vertex of any vertex cover. -/
theorem exists_mem_edge_of_isVertexCover {c : Set V} (hc : G.IsVertexCover c)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃ v ∈ c, v ∈ e := by
  revert he
  induction e with
  | _ a b =>
    intro he
    rcases hc (G.mem_edgeSet.mp he) with h | h
    · exact ⟨a, h, Sym2.mem_mk_left a b⟩
    · exact ⟨b, h, Sym2.mem_mk_right a b⟩

/-- Collapse a gadget vertex to an original vertex: original vertices map to
themselves, an edge vertex to an (arbitrary) endpoint of its edge.
Noncomputable because picking an endpoint of a `Sym2` uses choice; the map
only appears inside correctness proofs, so the reduction itself stays
computable. -/
noncomputable def collapseVertex : V ⊕ ↥G.edgeFinset → V :=
  Sum.elim id fun e ↦ (e : Sym2 V).out.1

omit [DecidableEq V] in
/-- `collapseVertex` fixes original vertices. -/
@[simp]
theorem collapseVertex_inl (v : V) : collapseVertex G (Sum.inl v) = v := rfl

omit [DecidableEq V] in
/-- The collapse of an edge vertex is an endpoint of its edge. -/
theorem collapseVertex_inr_mem (e : ↥G.edgeFinset) :
    collapseVertex G (Sum.inr e) ∈ (e : Sym2 V) :=
  Sym2.out_fst_mem _

/-- In the gadget, an isolated vertex of `G` is dominated only by itself: it
has no `G`-neighbours and lies on no edge. Hence every dominating set of the
gadget contains all (copies of) isolated vertices. -/
theorem isolated_image_subset_of_isDominatingSet {d : Finset (V ⊕ ↥G.edgeFinset)}
    (hd : IsDominatingSet (domGadget G) d) :
    (isolatedVerts G).image Sum.inl ⊆ d := by
  intro u hu
  rw [Finset.mem_image] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  rw [mem_isolatedVerts] at hv
  obtain ⟨u, hud, h | h⟩ := hd (Sum.inl v)
  · exact h ▸ hud
  · rcases u with w | e
    · exact absurd (h : G.Adj w v).symm (hv w)
    · obtain ⟨w, hw⟩ :=
        exists_adj_of_mem_edge G (mem_edgeFinset.mp e.prop) (h : v ∈ (e : Sym2 V))
      exact absurd hw (hv w)

omit [DecidableEq V] in
/-- The mathematical content of the reduction: `G` has a vertex cover of size
at most `k` iff the edge-vertex gadget has a dominating set of size at most
`k + #isolated`.

Forward: the cover together with the isolated vertices dominates the gadget.
Backward: a dominating set must contain every isolated vertex; discarding
them and collapsing edge vertices to an endpoint yields a cover of size at
most `k`. -/
theorem exists_vertexCover_iff_exists_dominatingSet (k : ℕ) :
    (∃ c : Finset V, G.IsVertexCover ↑c ∧ c.card ≤ k) ↔
      ∃ d : Finset (V ⊕ ↥G.edgeFinset),
        IsDominatingSet (domGadget G) d ∧ d.card ≤ k + (isolatedVerts G).card := by
  classical
  constructor
  · rintro ⟨c, hc, hcard⟩
    refine ⟨(c ∪ isolatedVerts G).image Sum.inl, ?_, ?_⟩
    · rintro (v | e)
      · by_cases hv : v ∈ isolatedVerts G
        · exact ⟨Sum.inl v, Finset.mem_image_of_mem _ (Finset.mem_union_right _ hv),
            Or.inl rfl⟩
        · rw [mem_isolatedVerts] at hv
          push Not at hv
          obtain ⟨w, hw⟩ := hv
          rcases hc hw with h | h
          · exact ⟨Sum.inl v,
              Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_coe.mp h)),
              Or.inl rfl⟩
          · exact ⟨Sum.inl w,
              Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_coe.mp h)),
              Or.inr hw.symm⟩
      · obtain ⟨w, hwc, hwe⟩ :=
          exists_mem_edge_of_isVertexCover G hc (mem_edgeFinset.mp e.prop)
        exact ⟨Sum.inl w,
          Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_coe.mp hwc)),
          Or.inr hwe⟩
    · calc ((c ∪ isolatedVerts G).image Sum.inl).card
          ≤ (c ∪ isolatedVerts G).card := Finset.card_image_le
        _ ≤ c.card + (isolatedVerts G).card := Finset.card_union_le _ _
        _ ≤ k + (isolatedVerts G).card := Nat.add_le_add_right hcard _
  · rintro ⟨d, hd, hcard⟩
    have hsub : (isolatedVerts G).image Sum.inl ⊆ d :=
      isolated_image_subset_of_isDominatingSet G hd
    have hcard' : (d \ (isolatedVerts G).image Sum.inl).card ≤ k := by
      rw [Finset.card_sdiff_of_subset hsub,
        Finset.card_image_of_injective _ Sum.inl_injective]
      omega
    refine ⟨(d \ (isolatedVerts G).image Sum.inl).image (collapseVertex G), ?_,
      Finset.card_image_le.trans hcard'⟩
    intro a b hab
    have habe : s(a, b) ∈ G.edgeFinset := mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)
    obtain ⟨u, hud, h | h⟩ := hd (Sum.inr ⟨s(a, b), habe⟩)
    · -- the dominating set contains the edge vertex of `s(a, b)` itself
      subst h
      have hmem : (Sum.inr ⟨s(a, b), habe⟩ : V ⊕ ↥G.edgeFinset)
          ∈ d \ (isolatedVerts G).image Sum.inl := by
        rw [Finset.mem_sdiff]
        exact ⟨hud, by simp⟩
      have himg := Finset.mem_image_of_mem (collapseVertex G) hmem
      rcases Sym2.mem_iff.mp (collapseVertex_inr_mem G ⟨s(a, b), habe⟩) with h1 | h1
      · exact Or.inl (Finset.mem_coe.mpr (h1 ▸ himg))
      · exact Or.inr (Finset.mem_coe.mpr (h1 ▸ himg))
    · rcases u with w | e'
      · -- an endpoint of `s(a, b)` dominates the edge vertex, and it is not
        -- isolated, so it survives into the collapsed cover
        have hw : w ∈ s(a, b) := h
        have hnotiso : (Sum.inl w : V ⊕ ↥G.edgeFinset) ∉ (isolatedVerts G).image Sum.inl := by
          rw [Finset.mem_image]
          rintro ⟨x, hx, hxw⟩
          obtain rfl := Sum.inl_injective hxw
          rw [mem_isolatedVerts] at hx
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact hx b hab
          · exact hx a hab.symm
        have himg := Finset.mem_image_of_mem (collapseVertex G)
          (Finset.mem_sdiff.mpr ⟨hud, hnotiso⟩)
        rw [collapseVertex_inl] at himg
        rcases Sym2.mem_iff.mp hw with h1 | h1
        · exact Or.inl (Finset.mem_coe.mpr (h1 ▸ himg))
        · exact Or.inr (Finset.mem_coe.mpr (h1 ▸ himg))
      · exact (h : False).elim

/-- VERTEX COVER reduces to DOMINATING SET via the classical edge-vertex
gadget: add one vertex per edge adjacent to both endpoints, keep the original
edges, and raise the threshold by the number of isolated vertices.

The textbook version assumes "WLOG `G` has no isolated vertices"; our size
model represents isolated vertices explicitly, so the reduction accounts for
them honestly — an isolated vertex can only be dominated by itself, which is
exactly compensated by the threshold `k + #isolated`. -/
def vertexCoverToDominatingSet : VERTEX_COVER ⟶ᵣ DOMINATING_SET where
  map x :=
    { V := x.V ⊕ ↥x.G.edgeFinset
      G := domGadget x.G
      k := x.k + (isolatedVerts x.G).card }
  correct x := exists_vertexCover_iff_exists_dominatingSet x.G x.k

end Hardness

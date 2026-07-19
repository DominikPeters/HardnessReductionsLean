import Mathlib.Data.Finset.Sym
import Mathlib.Combinatorics.SimpleGraph.Clique
import HardnessReductions.Sets.Defs

/-!
# The vertex-star set system

The standard way of reading a graph as a set system: the ground set is the
edge set of `G` (as a subtype, so it is a genuine finite type), and the family
has one set per vertex — the *star* of `v`, the edges incident to `v` — listed
in the order of `Finset.univ.toList`, so that every vertex contributes an item,
including isolated ones.

The construction is shared because *two* reductions read it, in dual ways:

* VERTEX COVER → SET COVER (`Sets/SetCover/FromVertexCover.lean`): a set of
  vertices meets every edge iff the corresponding stars cover the ground set;
* INDEPENDENT SET → SET PACKING (`Sets/SetPacking/FromIndepSet.lean`): two
  distinct vertices are non-adjacent iff their stars are *disjoint*
  (`disjoint_vertexStar_iff`), so an independent set of size `k` is a packing
  of size `k`.

Vertex selections and index selections are transferred via `vertexIdx`
(position in `Finset.univ.toList`) and `vertexAt` (vertex at a position). Both
are injective — `vertexAt` because `Finset.univ.toList` has no duplicates, and
`vertexIdx` because `vertexAt` is a left inverse of it — which is what the
packing reading needs, since it must transport cardinality *lower* bounds in
both directions; the covering reading only needs `Finset.card_image_le`.
-/

namespace Hardness

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The star of a vertex `v`: the edges of `G` incident to `v`, as a finite
set of elements of the edge type `↥G.edgeSet`. -/
def vertexStar (v : V) : Finset ↥G.edgeSet :=
  Finset.univ.filter fun e ↦ v ∈ (e : Sym2 V)

@[simp]
theorem mem_vertexStar {v : V} {e : ↥G.edgeSet} :
    e ∈ vertexStar G v ↔ v ∈ (e : Sym2 V) := by
  simp [vertexStar]

/-- **The packing reading**: two distinct vertices have disjoint stars exactly
when they are non-adjacent. The forward direction is the edge `s(u, v)` itself,
which lies in both stars; the backward one is that an edge containing two
distinct vertices *is* the edge joining them. -/
theorem disjoint_vertexStar_iff {u v : V} (huv : u ≠ v) :
    Disjoint (vertexStar G u) (vertexStar G v) ↔ ¬ G.Adj u v := by
  rw [Finset.disjoint_left]
  constructor
  · intro h hadj
    exact h (a := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩)
      ((mem_vertexStar G).mpr (Sym2.mem_mk_left u v))
      ((mem_vertexStar G).mpr (Sym2.mem_mk_right u v))
  · intro h e he1 he2
    rw [mem_vertexStar] at he1 he2
    have hev : (e : Sym2 V) = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨he1, he2⟩
    exact h (G.mem_edgeSet.mp (hev ▸ e.property))

/-- The family of the produced set system: the stars of the vertices, listed in
the order of `Finset.univ.toList` (so every vertex contributes an item,
including isolated ones). Noncomputable because listing an abstract `Fintype`
in some order requires choice; the `Code` certificates operate on concretely
encoded instances instead. -/
noncomputable def vertexStarFamily : List (Finset ↥G.edgeSet) :=
  Finset.univ.toList.map (vertexStar G)

/-- The position of a vertex in the star family. -/
noncomputable def vertexIdx (v : V) : Fin (vertexStarFamily G).length :=
  ⟨Finset.univ.toList.idxOf v, by
    simpa [vertexStarFamily] using
      List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v))⟩

/-- The vertex whose star sits at a given position of the star family. -/
noncomputable def vertexAt (i : Fin (vertexStarFamily G).length) : V :=
  Finset.univ.toList[i.1]'(by simpa [vertexStarFamily] using i.isLt)

@[simp]
theorem vertexStarFamily_getElem (i : Fin (vertexStarFamily G).length) :
    (vertexStarFamily G)[i.1]'i.isLt = vertexStar G (vertexAt G i) := by
  simp [vertexStarFamily, vertexAt]

@[simp]
theorem vertexAt_vertexIdx (v : V) : vertexAt G (vertexIdx G v) = v := by
  simp [vertexAt, vertexIdx]

/-- `vertexIdx` is injective, since `vertexAt` inverts it. -/
theorem vertexIdx_injective : Function.Injective (vertexIdx G) :=
  Function.LeftInverse.injective (vertexAt_vertexIdx G)

/-- `vertexAt` is injective, since `Finset.univ.toList` has no duplicates. -/
theorem vertexAt_injective : Function.Injective (vertexAt G) := by
  intro i j h
  simp only [vertexAt] at h
  exact Fin.ext ((Finset.nodup_toList _).getElem_inj_iff.mp h)

end Hardness

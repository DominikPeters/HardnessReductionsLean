import HardnessReductions.Graph.EdgeList

/-!
# The faithful edge-family kit

Every gadget graph in this library is an explicit edge list assembled from
*families*: for each family, an index list and one emitted edge per index. The
counting obligations a faithful construction owes — the list's length, its
`Nodup` after symmetrization, and how a `countP` over the assembled list splits
— are the same for every family of every gadget; this file proves them once,
against the bundled `EdgeFamily`.

A family's one *real* obligation is `SymInjOn`: distinct indices name distinct
unoriented edges. Everything else is transport. Two discharge routes:

* **`symInjOn_of_rank`** — the orientation discipline. When every emitted pair
  ascends a rank function (`sym2_eq_iff_of_rank`), the `Sym2` collapses to the
  pair, and the obligation is constructor injectivity, which `simp` closes.
  This serves every family joining two vertices of *different* shapes.
* By hand, for a family joining two vertices of the same shape — there the
  swapped case of `Sym2.eq_iff` is real, and the family must bring its own
  distinctness (the pair edges of `Graph/MaxCut/Framework.lean` spend the
  input's `Nodup` exactly here). This is why `SymInjOn`, not pair injectivity
  plus orientation, is the structure's primitive: a global rank provably
  cannot orient an input-derived same-shape family.

Families assemble by `++` of their denoted lists; `nodup_edgeSyms_append` and
`disjoint_edgeSyms` carry the cross-family obligations, the latter again
reducing to constructor discrimination. `nodup_flatMap_tagged` builds the
index list of a family whose indices are grouped under tags — the shape of
every per-clause or per-vertex block with a variable number of entries.
-/

namespace Hardness

variable {ι κ W : Type*}

/-- An edge family: an index list and one emitted edge per index. The indices
are the *names* of the edges — tagged tuples of input objects, per the standing
gadget rule — and the denoted list is `idx.map edge`. -/
structure EdgeFamily (ι W : Type*) where
  /-- The index list. -/
  idx : List ι
  /-- The edge an index emits. -/
  edge : ι → W × W

namespace EdgeFamily

variable (F : EdgeFamily ι W) (G : EdgeFamily κ W)

/-- The edge list the family denotes. -/
def list : List (W × W) := F.idx.map F.edge

/-- The unoriented edge an index names. -/
def sym (i : ι) : Sym2 W := s((F.edge i).1, (F.edge i).2)

@[simp] theorem length_list : F.list.length = F.idx.length := List.length_map ..

theorem mem_list {e : W × W} : e ∈ F.list ↔ ∃ i ∈ F.idx, F.edge i = e :=
  List.mem_map

/-- Symmetrizing the denoted list is mapping `sym` over the indices. -/
theorem edgeSyms_list : edgeSyms F.list = F.idx.map F.sym := by
  rw [edgeSyms, list, List.map_map]
  rfl

/-- A `countP` over the denoted list is a `countP` over the indices. -/
theorem countP_list (p : W × W → Bool) :
    F.list.countP p = F.idx.countP fun i ↦ p (F.edge i) :=
  List.countP_map ..

theorem loopless_list (h : ∀ i ∈ F.idx, (F.edge i).1 ≠ (F.edge i).2) :
    ∀ e ∈ F.list, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  exact h i hi

/-- The family's one real obligation: distinct indices name distinct
unoriented edges. -/
def SymInjOn : Prop := ∀ i ∈ F.idx, ∀ j ∈ F.idx, F.sym i = F.sym j → i = j

/-- **Faithfulness of a family**: with distinct indices naming distinct edges,
the denoted list names each edge of the graph exactly once. -/
theorem nodup_edgeSyms_list (h₁ : F.idx.Nodup) (h₂ : F.SymInjOn) :
    (edgeSyms F.list).Nodup := by
  rw [edgeSyms_list]
  exact h₁.map_on h₂

/-- **The rank discharge**: a family whose every emitted pair ascends a rank
function is `SymInjOn` as soon as its `edge` function is injective — and that
is constructor injectivity, which `simp` closes. -/
theorem symInjOn_of_rank (r : W → ℕ)
    (hr : ∀ i ∈ F.idx, r (F.edge i).1 < r (F.edge i).2)
    (hinj : ∀ i ∈ F.idx, ∀ j ∈ F.idx, F.edge i = F.edge j → i = j) :
    F.SymInjOn := by
  intro i hi j hj h
  rw [sym, sym, sym2_eq_iff_of_rank (hr i hi) (hr j hj)] at h
  exact hinj i hi j hj (Prod.ext_iff.mpr h)

/-- Cross-family disjointness, discharged index by index. -/
theorem disjoint_edgeSyms (h : ∀ i ∈ F.idx, ∀ j ∈ G.idx, F.sym i ≠ G.sym j) :
    ∀ s ∈ edgeSyms F.list, s ∉ edgeSyms G.list := by
  intro s hs hs'
  rw [edgeSyms_list] at hs hs'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  obtain ⟨j, hj, hij⟩ := List.mem_map.mp hs'
  exact h i hi j hj hij.symm

end EdgeFamily

/-! ## Assembling families -/

theorem edgeSyms_append (l₁ l₂ : List (W × W)) :
    edgeSyms (l₁ ++ l₂) = edgeSyms l₁ ++ edgeSyms l₂ :=
  List.map_append ..

/-- Faithfulness of an assembled list, family by family. -/
theorem nodup_edgeSyms_append {l₁ l₂ : List (W × W)}
    (h₁ : (edgeSyms l₁).Nodup) (h₂ : (edgeSyms l₂).Nodup)
    (hd : ∀ s ∈ edgeSyms l₁, s ∉ edgeSyms l₂) :
    (edgeSyms (l₁ ++ l₂)).Nodup := by
  rw [edgeSyms_append, List.nodup_append]
  exact ⟨h₁, h₂, fun a ha b hb hab ↦ hd a ha (hab ▸ hb)⟩

/-- The index list of a family whose indices are grouped under tags — a
variable number of entries per tag, each index carrying its tag. `Nodup` needs
only the local lists' `Nodup`: the tag separates the groups. -/
theorem nodup_flatMap_tagged {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) :
    (l.flatMap fun a ↦ (f a).map fun b ↦ (a, b)).Nodup := by
  refine List.nodup_flatMap.mpr
    ⟨fun a ha ↦ (hf a ha).map fun b b' h ↦ (Prod.ext_iff.mp h).2, ?_⟩
  refine hl.imp_of_mem fun _ _ hne ↦ ?_
  intro x hx hx'
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b', -, h⟩ := List.mem_map.mp hx'
  exact hne (Prod.ext_iff.mp h).1.symm

end Hardness

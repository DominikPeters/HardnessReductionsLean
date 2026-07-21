import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Finite
import HardnessReductions.Counting

/-!
# Graphs presented by an explicit edge list

Every gadget graph in this library is built the same way: name the vertices,
write down a list of vertex pairs, and let `SimpleGraph.fromRel` make a graph of
it. This file names that construction once, together with the three things every
client then wants — an adjacency lemma, a decidability instance, and a degree
bound.

A *list* rather than a relation, for three reasons: it is what the size-model
discipline counts, it makes adjacency decidable by plain membership, and it is
the shape the certificate has to reproduce. `fromRel` is forgiving about how the
list is written — a pair may be repeated, oriented either way, or be a loop, and
none of it changes the graph. That forgiveness is what lets a construction emit
one entry per gadget slot without checking for collisions (the circuits of
`VertexCover/BoundedDegree/FromSat3.lean` collapse to a single edge when a
variable occurs once, and nothing has to notice).

## Degrees

`degree_ofEdgeList_le` is the counting half, and it is deliberately stated
against `countP` rather than against a named neighbour set: the far endpoint of
a gadget edge is often not a nameable function of the near one (the predecessor
of a slot in a cyclic circuit, say), while *counting* the entries that touch a
vertex is always a `countP` computation over the families the list is
concatenated from. The slack in the bound — a repeated entry, or a loop, is
counted although it contributes no neighbour — is exactly the slack a
degree-bounded construction can afford.
-/

namespace Hardness

variable {W : Type*}

/-- The graph presented by an explicit list of vertex pairs: two *distinct*
vertices are adjacent when the pair joining them occurs in the list, in either
orientation. -/
def ofEdgeList (l : List (W × W)) : SimpleGraph W :=
  SimpleGraph.fromRel fun u w ↦ (u, w) ∈ l

/-- Adjacency in a list-presented graph, unfolded once and for all. -/
theorem ofEdgeList_adj (l : List (W × W)) (u w : W) :
    (ofEdgeList l).Adj u w ↔ u ≠ w ∧ ((u, w) ∈ l ∨ (w, u) ∈ l) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Building an adjacency: exhibit the entry in its stated orientation. -/
theorem adj_of_mem_ofEdgeList {l : List (W × W)} {u w : W} (hne : u ≠ w)
    (h : (u, w) ∈ l) : (ofEdgeList l).Adj u w :=
  (ofEdgeList_adj l u w).mpr ⟨hne, Or.inl h⟩

/-- Adjacency is a membership test on a list of vertex pairs, so it is
decidable. Not by the default route: list membership is decided through
`LawfulBEq`, which instance search will not reach for a pair of gadget vertices
even though `DecidableEq` is right there. Deciding the equivalent bounded
existential instead needs only the decidable equality. -/
instance edgeListDecidableRel [DecidableEq W] (l : List (W × W)) :
    DecidableRel (fun u w : W ↦ (u, w) ∈ l) := fun u w ↦
  decidable_of_iff (∃ p ∈ l, p = (u, w))
    ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun h ↦ ⟨(u, w), h, rfl⟩⟩

instance [DecidableEq W] (l : List (W × W)) : DecidableRel (ofEdgeList l).Adj := by
  unfold ofEdgeList
  infer_instance

/-! ## Slots and occurrences

A *slot* is a listed entry together with a side, `false` for the first endpoint
and `true` for the second — Garey–Johnson's `(v, e)` with `v` an endpoint of
`e`. The slots naming a given vertex, in listed order, are its occurrence list.
A gadget that has to walk the entries at a vertex in a definite order — a chain,
a rotation scheme, an incidence numbering — wants exactly this vocabulary, so it
lives here rather than in any one reduction. -/

/-- The endpoint a slot names. -/
def endpt (l : List (W × W)) (jb : Fin l.length × Bool) : W :=
  cond jb.2 (l[jb.1]).2 (l[jb.1]).1

/-- Every slot, in listed order: entry `0` first side, entry `0` second side,
entry `1` first side, … -/
def occSlots (l : List (W × W)) : List (Fin l.length × Bool) :=
  (List.finRange l.length).flatMap fun j ↦ [(j, false), (j, true)]

theorem mem_occSlots (l : List (W × W)) (jb : Fin l.length × Bool) : jb ∈ occSlots l := by
  obtain ⟨j, b⟩ := jb
  refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
  cases b <;> simp

theorem nodup_occSlots (l : List (W × W)) : (occSlots l).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun j _ ↦ by simp, ?_⟩
  refine (List.nodup_finRange _).imp_of_mem fun _ _ hne ↦ ?_
  intro x hx hx'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all

/-- The two slots of a listed entry, named. -/
theorem exists_endpt_of_mem {l : List (W × W)} {u w : W} (h : (u, w) ∈ l) :
    ∃ j : Fin l.length, endpt l (j, false) = u ∧ endpt l (j, true) = w := by
  obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨n, hn⟩, by simp [endpt, hget], by simp [endpt, hget]⟩

section Occurrences

variable [DecidableEq W]

/-- The occurrence list of a vertex: the slots naming it, in listed order. -/
def occ (l : List (W × W)) (v : W) : List (Fin l.length × Bool) :=
  (occSlots l).filter fun jb ↦ decide (endpt l jb = v)

@[simp] theorem mem_occ {l : List (W × W)} {v : W} {jb : Fin l.length × Bool} :
    jb ∈ occ l v ↔ endpt l jb = v := by
  simp [occ, mem_occSlots]

theorem nodup_occ (l : List (W × W)) (v : W) : (occ l v).Nodup :=
  (nodup_occSlots l).filter _

/-! ## The non-isolated vertices

The vertices a list actually mentions, deduplicated. This is the list a
reduction enumerates when it must produce a *specific* number of vertices —
the size of a padded cover, the number of gadget copies — and the point of
naming it once is that its two properties (no duplicates, and it contains
everything an adjacency touches) are proved once too. -/

/-- The vertices occurring in the list, without repetition. -/
def touched (l : List (W × W)) : List W := ((occSlots l).map (endpt l)).dedup

@[simp] theorem mem_touched {l : List (W × W)} {v : W} :
    v ∈ touched l ↔ ∃ jb, endpt l jb = v := by
  simp [touched, mem_occSlots]

theorem nodup_touched (l : List (W × W)) : (touched l).Nodup := List.nodup_dedup _

/-- A vertex is mentioned exactly when it has an occurrence. -/
theorem mem_touched_iff_occ_ne_nil {l : List (W × W)} {v : W} :
    v ∈ touched l ↔ occ l v ≠ [] := by
  rw [mem_touched, Ne, List.eq_nil_iff_forall_not_mem]
  push Not
  exact ⟨fun ⟨jb, h⟩ ↦ ⟨jb, mem_occ.mpr h⟩, fun ⟨jb, h⟩ ↦ ⟨jb, mem_occ.mp h⟩⟩

/-- A mentioned vertex lies on an entry — the converse direction to
`mem_touched_of_adj`, and what turns "some vertex is mentioned" into "the list
is nonempty, and here is an entry". -/
theorem exists_mem_of_mem_touched {l : List (W × W)} {v : W} (h : v ∈ touched l) :
    ∃ p ∈ l, p.1 = v ∨ p.2 = v := by
  obtain ⟨⟨j, b⟩, hj⟩ := mem_touched.mp h
  refine ⟨l[j], List.getElem_mem j.isLt, ?_⟩
  cases b
  · exact Or.inl hj
  · exact Or.inr hj

/-- Being mentioned, as a statement about entries rather than slots. The slot
form (`mem_touched`) is what proofs about occurrence lists want; this one is
what a *program* can test, since a program iterates over entries and has no
notion of a slot. -/
theorem mem_touched_iff_exists_mem {l : List (W × W)} {v : W} :
    v ∈ touched l ↔ ∃ p ∈ l, p.1 = v ∨ p.2 = v := by
  refine ⟨exists_mem_of_mem_touched, ?_⟩
  rintro ⟨⟨a, b⟩, hp, hor⟩
  obtain ⟨j, h₁, h₂⟩ := exists_endpt_of_mem hp
  exact mem_touched.mpr (hor.elim (fun h ↦ ⟨(j, false), h₁.trans h⟩)
    (fun h ↦ ⟨(j, true), h₂.trans h⟩))

/-- A mentioned vertex means there is an entry to mention it. -/
theorem length_pos_of_mem_touched {l : List (W × W)} {v : W} (h : v ∈ touched l) :
    0 < l.length := by
  obtain ⟨⟨j, -⟩, -⟩ := mem_touched.mp h
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt

/-- An adjacency touches only mentioned vertices — an isolated vertex is one the
list never names. -/
theorem mem_touched_of_adj {l : List (W × W)} {u w : W} (h : (ofEdgeList l).Adj u w) :
    u ∈ touched l ∧ w ∈ touched l := by
  have key : ∀ {a b : W}, (a, b) ∈ l → a ∈ touched l ∧ b ∈ touched l := by
    intro a b hab
    obtain ⟨j, h₁, h₂⟩ := exists_endpt_of_mem hab
    exact ⟨mem_touched.mpr ⟨_, h₁⟩, mem_touched.mpr ⟨_, h₂⟩⟩
  rcases ((ofEdgeList_adj l u w).mp h).2 with hp | hp
  · exact key hp
  · exact (key hp).symm

/-- The mentioned vertices cover: every adjacency touches only them. -/
theorem isVertexCover_touched (l : List (W × W)) :
    (ofEdgeList l).IsVertexCover ↑(touched l).toFinset := fun _ _ hadj ↦
  Or.inl (by simpa using (mem_touched_of_adj hadj).1)

end Occurrences

/-! ## Enumerating an abstract graph

The other direction: an abstract finite graph *as* an explicit list, so that a
reduction stated over lists can be applied to a bundled instance. Each edge is
listed once, in an arbitrarily chosen orientation, and `ofEdgeList` inverts the
enumeration exactly — which is the only fact clients need, since it transports
every statement about the listed graph to the original one. -/

section Enumerate

variable [Fintype W] (G : SimpleGraph W)

open scoped Classical in
/-- A finite graph as an explicit list of ordered pairs. Noncomputable: choosing
an orientation of an unordered edge uses choice. That costs nothing here — the
mathematical layer only needs such a list to *exist*, and the certificate layer
builds its own concrete one from the encoded instance. -/
noncomputable def graphEdgeList : List (W × W) := G.edgeFinset.toList.map fun e ↦ e.out

variable {G}

/-- Membership, stated against `edgeSet` so that no `Finset` instance leaks into
the statement. -/
theorem mem_graphEdgeList {p : W × W} :
    p ∈ graphEdgeList G ↔ ∃ e ∈ G.edgeSet, e.out = p := by
  classical
  simp [graphEdgeList]

/-- Every listed pair is a genuine adjacency — in particular the list has no
loop entries. -/
theorem adj_of_mem_graphEdgeList {p : W × W} (h : p ∈ graphEdgeList G) : G.Adj p.1 p.2 := by
  obtain ⟨e, he, rfl⟩ := mem_graphEdgeList.mp h
  have hmk : s(e.out.1, e.out.2) = e := by rw [Sym2.mk, Quot.out_eq]
  rwa [← hmk, SimpleGraph.mem_edgeSet] at he

/-- **The enumeration is faithful**: reading the list back gives the graph. -/
@[simp] theorem ofEdgeList_graphEdgeList : ofEdgeList (graphEdgeList G) = G := by
  ext u w
  rw [ofEdgeList_adj]
  constructor
  · rintro ⟨hne, hp | hp⟩
    · exact adj_of_mem_graphEdgeList hp
    · exact (adj_of_mem_graphEdgeList hp).symm
  · intro hadj
    refine ⟨hadj.ne, ?_⟩
    have he : s(u, w) ∈ G.edgeSet := by rwa [SimpleGraph.mem_edgeSet]
    have hmk : s(s(u, w).out.1, s(u, w).out.2) = s(u, w) := by rw [Sym2.mk, Quot.out_eq]
    rcases Sym2.eq_iff.mp hmk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (mem_graphEdgeList.mpr ⟨_, he, Prod.ext h₁ h₂⟩)
    · exact Or.inr (mem_graphEdgeList.mpr ⟨_, he, Prod.ext h₁ h₂⟩)

end Enumerate

/-! ## Vertex covers

A cover of a list-presented graph is exactly a set meeting every entry — the
convenient statement in both directions, since a construction verifies its
cover family by family and a proof consumes it entry by entry. The `≠` side
condition on the consuming direction is what a loop entry costs; a gadget that
emits none never notices it. -/

/-- Meeting every entry of the list is enough to cover the graph. -/
theorem isVertexCover_ofEdgeList {l : List (W × W)} {c : Set W}
    (h : ∀ p ∈ l, p.1 ∈ c ∨ p.2 ∈ c) : (ofEdgeList l).IsVertexCover c := by
  intro u w hadj
  rcases ((ofEdgeList_adj l u w).mp hadj).2 with hp | hp
  · exact h _ hp
  · exact (h _ hp).symm

/-- A cover of the graph meets every entry of the list — every entry that is
not a loop, the graph having no loops to meet. -/
theorem mem_or_mem_of_isVertexCover {l : List (W × W)} {c : Set W}
    (hc : (ofEdgeList l).IsVertexCover c) {u w : W} (hp : (u, w) ∈ l) (hne : u ≠ w) :
    u ∈ c ∨ w ∈ c :=
  hc (adj_of_mem_ofEdgeList hne hp)

/-- Covers are upward closed in the *set*. (Mathlib's `IsVertexCover.mono` is the
other monotonicity, in the graph.) -/
theorem isVertexCover_mono {G : SimpleGraph W} {c d : Set W} (hcd : c ⊆ d)
    (hc : G.IsVertexCover c) : G.IsVertexCover d := fun _ _ hadj ↦
  (hc hadj).imp (fun h ↦ hcd h) (fun h ↦ hcd h)

/-- **Normalization of a cover.** A cover of size *at most* `k` can be traded for
one of size *exactly* `k` using only mentioned vertices, provided the list
mentions at least `k` of them: drop the isolated members — they cover nothing —
and pad from the vertices the list does mention.

This is the shape a gadget construction wants. A reduction that builds one
component per cover element cannot cope with a short cover (the gadget would be
missing a piece) nor with an isolated one (there is no incidence for it to sit
on), and the hypothesis `k ≤ (touched l).length` is exactly what the
construction's degenerate branch leaves behind. -/
theorem exists_isVertexCover_card_eq [DecidableEq W] {l : List (W × W)} {c : Finset W}
    (hc : (ofEdgeList l).IsVertexCover ↑c) {k : ℕ} (hck : c.card ≤ k)
    (hk : k ≤ (touched l).length) :
    ∃ c' : Finset W, c'.card = k ∧ (∀ v ∈ c', v ∈ touched l) ∧
      (ofEdgeList l).IsVertexCover ↑c' := by
  classical
  set T : Finset W := (touched l).toFinset with hT
  have hTcard : T.card = (touched l).length := List.toFinset_card_of_nodup (nodup_touched l)
  have hmemT : ∀ v : W, v ∈ T ↔ v ∈ touched l := by simp [hT]
  -- Drop the isolated members: they meet no adjacency, so the rest still covers.
  have hsub : c ∩ T ⊆ T := Finset.inter_subset_right
  have hcov₁ : (ofEdgeList l).IsVertexCover ↑(c ∩ T) := by
    intro u w hadj
    obtain ⟨hu, hw⟩ := mem_touched_of_adj hadj
    refine (hc hadj).imp (fun h ↦ ?_) (fun h ↦ ?_) <;>
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at *
    exacts [⟨h, (hmemT u).mpr hu⟩, ⟨h, (hmemT w).mpr hw⟩]
  -- Pad up to exactly `k` from the mentioned vertices.
  obtain ⟨c', hc'₁, hc'₂, hc'₃⟩ :=
    Finset.exists_subsuperset_card_eq hsub
      ((Finset.card_le_card Finset.inter_subset_left).trans hck) (by rw [hTcard]; exact hk)
  exact ⟨c', hc'₃, fun v hv ↦ (hmemT v).mp (hc'₂ hv),
    isVertexCover_mono (by exact_mod_cast hc'₁) hcov₁⟩

/-- **The enumerated form of a normalized cover.** What a gadget construction
that builds one component per cover element actually consumes: an *injective*
listing `w : Fin k → W` of `k` mentioned vertices meeting every entry.

Injectivity is not a convenience — a construction that threads a chain through
each `w i` and joins the chains to selectors would attach two selectors to the
same chain if two indices named the same vertex, and the degree count would be
wrong. It comes for free from enumerating a `Finset`, which is why the
normalization goes through one. -/
theorem exists_injective_cover_enumeration [DecidableEq W] {l : List (W × W)} {c : Finset W}
    (hc : (ofEdgeList l).IsVertexCover ↑c) {k : ℕ} (hck : c.card ≤ k)
    (hk : k ≤ (touched l).length) (hloop : ∀ p ∈ l, p.1 ≠ p.2) :
    ∃ w : Fin k → W, Function.Injective w ∧ (∀ i, w i ∈ touched l) ∧
      ∀ j : Fin l.length, ∃ i, w i = endpt l (j, false) ∨ w i = endpt l (j, true) := by
  obtain ⟨c', hcard, hmem, hcov⟩ := exists_isVertexCover_card_eq hc hck hk
  have hfin : Fintype.card ↥c' = k := by rwa [Fintype.card_coe]
  set e := Fintype.equivFinOfCardEq hfin with he
  refine ⟨fun i ↦ (e.symm i : W), fun i i' hii ↦ e.symm.injective (Subtype.ext hii),
    fun i ↦ hmem _ (e.symm i).2, fun j ↦ ?_⟩
  -- The `j`-th entry is a genuine adjacency, so the cover meets it.
  have hj : (l[j].1, l[j].2) ∈ l := by simp
  have hadj : (ofEdgeList l).Adj l[j].1 l[j].2 :=
    adj_of_mem_ofEdgeList (hloop _ hj) hj
  rcases hcov hadj with h | h
  · exact ⟨e ⟨_, h⟩, Or.inl (by simp [endpt])⟩
  · exact ⟨e ⟨_, h⟩, Or.inr (by simp [endpt])⟩

/-! ## Faithful lists

`fromRel`'s forgiveness — a repeated entry, a reversed duplicate and a loop all
collapse — is exactly what a *counting* client cannot afford. A vertex cover or
a degree bound only ever needs an inequality, and reads the collapse as slack;
an objective that counts edges of the graph needs to know that the list names
each of them exactly once.

So a counting client owes two facts about its list, and they are spent in
different places: loop-freeness alone identifies the edge *set*
(`edgeFinset_ofEdgeList`), and `Nodup` on the symmetrized list is what turns
that set's cardinality back into a length. Both are properties a construction
proves of its own families, family by family. -/

/-- The edges a list names, as unoriented pairs. -/
def edgeSyms (l : List (W × W)) : List (Sym2 W) := l.map fun p ↦ s(p.1, p.2)

theorem mem_edgeSyms {l : List (W × W)} {u w : W} :
    s(u, w) ∈ edgeSyms l ↔ (u, w) ∈ l ∨ (w, u) ∈ l := by
  rw [edgeSyms, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hp, hab⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨(u, w), h, rfl⟩
    · exact ⟨(w, u), h, Sym2.eq_swap⟩

/-- Adjacency against the *symmetrized* list — the form to reach for when a
proof has to rule out whole families at once, since it says "this unoriented
edge is not named" instead of chasing two orientations through every family. -/
theorem adj_ofEdgeList_iff (l : List (W × W)) (u w : W) :
    (ofEdgeList l).Adj u w ↔ u ≠ w ∧ s(u, w) ∈ edgeSyms l := by
  rw [ofEdgeList_adj, mem_edgeSyms]

/-- **The edges of a loop-free list are the pairs it names.** No `Nodup` is
needed: a repeated entry names the same edge twice and the edge set does not
notice. -/
theorem edgeFinset_ofEdgeList [Fintype W] [DecidableEq W] {l : List (W × W)}
    (hne : ∀ p ∈ l, p.1 ≠ p.2) :
    (ofEdgeList l).edgeFinset = (edgeSyms l).toFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u w =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ofEdgeList_adj,
      List.mem_toFinset, mem_edgeSyms]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rcases h with hp | hp
    · exact hne _ hp
    · exact (hne _ hp).symm

/-- **Orientation discipline makes `Sym2` equality componentwise.** Under a rank
function for which every emitted entry is strictly ascending, the swapped case
of `Sym2.eq_iff` is arithmetic nonsense, and equality of edges is equality of
pairs. A construction that fixes one orientation per vertex shape (rails before
ladders, say) gets every `Nodup` and disjointness obligation of its families
down to constructor injectivity — the one family this cannot serve is a family
joining two vertices of the *same* shape, which must bring its own
distinctness. -/
theorem sym2_eq_iff_of_rank {r : W → ℕ} {u v u' v' : W} (h : r u < r v)
    (h' : r u' < r v') : s(u, v) = s(u', v') ↔ u = u' ∧ v = v' := by
  constructor
  · intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## Degrees -/

/-- Every neighbour of `v` is the far endpoint of an entry touching `v`. -/
theorem neighborFinset_ofEdgeList_subset [Fintype W] [DecidableEq W]
    (l : List (W × W)) (v : W) :
    (ofEdgeList l).neighborFinset v ⊆
      ((l.filter fun p ↦ decide (p.1 = v ∨ p.2 = v)).map
        fun p ↦ if p.1 = v then p.2 else p.1).toFinset := by
  intro w hw
  rw [SimpleGraph.mem_neighborFinset, ofEdgeList_adj] at hw
  obtain ⟨hne, hor⟩ := hw
  rw [List.mem_toFinset, List.mem_map]
  rcases hor with h | h
  · exact ⟨(v, w), List.mem_filter.mpr ⟨h, by simp⟩, by simp⟩
  · refine ⟨(w, v), List.mem_filter.mpr ⟨h, by simp⟩, ?_⟩
    change (if w = v then v else w) = w
    rw [if_neg fun hc ↦ hne hc.symm]

/-- **The degree bound**: a vertex has at most as many neighbours as there are
entries touching it. The inequality is the point — a repeated entry, a reversed
duplicate and a loop are all counted, and none of them contributes a
neighbour. -/
theorem degree_ofEdgeList_le [Fintype W] [DecidableEq W] (l : List (W × W)) (v : W) :
    (ofEdgeList l).degree v ≤ l.countP fun p ↦ decide (p.1 = v ∨ p.2 = v) := by
  refine le_trans (Finset.card_le_card (neighborFinset_ofEdgeList_subset l v)) ?_
  refine le_trans (List.toFinset_card_le _) ?_
  rw [List.length_map, ← List.countP_eq_length_filter]

/-- **The exact degree of a faithful list**: with no loops and no repeated
edges, a vertex's degree *is* the number of entries touching it — the form the
local forcing arguments of a Hamiltonicity gadget consume, where a bound is not
enough. -/
theorem degree_ofEdgeList [Fintype W] [DecidableEq W] {l : List (W × W)}
    (hloop : ∀ p ∈ l, p.1 ≠ p.2) (hnd : (edgeSyms l).Nodup) (v : W) :
    (ofEdgeList l).degree v = l.countP fun p ↦ decide (p.1 = v ∨ p.2 = v) := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.incidenceFinset_eq_filter, edgeFinset_ofEdgeList hloop]
  have hfilter : {e ∈ (edgeSyms l).toFinset | v ∈ e}
      = ((edgeSyms l).filter fun e ↦ decide (v ∈ e)).toFinset := by
    ext e
    simp
  rw [hfilter, List.toFinset_card_of_nodup (hnd.filter _),
    ← List.countP_eq_length_filter, edgeSyms, List.countP_map]
  refine List.countP_congr fun p _ ↦ ?_
  simp only [Function.comp_apply, Sym2.mem_iff, decide_eq_true_eq]
  tauto

end Hardness

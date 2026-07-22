import HardnessReductions.Graph.HamiltonianCircuit
import HardnessReductions.Graph.HamiltonianPath

/-!
# HAMILTONIAN CIRCUIT → HAMILTONIAN PATH

Garey–Johnson [GT39]. The classical vertex-splitting gadget: pick a vertex `v₀`,
add a *duplicate* of it (a new vertex joined to exactly `v₀`'s neighbours), and
hang one pendant vertex off `v₀` and another off the duplicate.

```
      tipV — v₀ — (the graph) — dup — tipDup
```

A circuit through `v₀` is cut open at `v₀` and its two ends are pulled apart —
one stays at `v₀`, the other lands on the duplicate — and the two pendants cap
the result off. Conversely a Hamiltonian path *must* end at the two pendants,
since a pendant has a single neighbour and only an end of a path may
(`eq_end_of_ncard_neighborSet_le_one`); stripping the pendants leaves a path
from `v₀` to the duplicate, and gluing the duplicate back onto `v₀` closes it
into a circuit.

## Three vertices, and why the bound is real

The glued walk is a *cycle* only if it has length at least three, so the
construction is correct only for `3 ≤ Fintype.card V` — and not vacuously: on
the two-vertex graph with an edge, `tipV — v₀ — w — dup — tipDup` is a
Hamiltonian path while the source has no circuit (the back-and-forth `v₀ w v₀`
repeats an edge). Under three vertices HAMILTONIAN CIRCUIT is uniformly false
(`not_hamiltonianCircuit_of_card_lt_three`), so that range is a degenerate
branch of the reduction, emitting the empty graph.

## The layer split

`hpGraph` is defined over an *arbitrary* graph and an arbitrary distinguished
vertex, and `exists_isHamiltonian_hpGraph_iff` is the whole mathematical
content. The bundled reduction below and the certificate annex are two
applications of it: the annex takes `v₀` to be vertex `0` of the decoded
instance, which no statement here has to know.
-/

namespace Hardness

open SimpleGraph SimpleGraph.Walk

variable {V : Type*}

/-! ## The gadget -/

/-- The vertex type of the gadget: the original vertices, plus three new ones —
the duplicate of the distinguished vertex and the two pendants. An `abbrev`, so
`DecidableEq` and `Fintype` are found by instance search. -/
abbrev HPVtx (V : Type*) : Type _ := V ⊕ Fin 3

/-- An original vertex. -/
def hpOrig (x : V) : HPVtx V := Sum.inl x

/-- The duplicate of the distinguished vertex. -/
def hpDup : HPVtx V := Sum.inr 0

/-- The pendant hanging off the distinguished vertex. -/
def hpTipV : HPVtx V := Sum.inr 1

/-- The pendant hanging off the duplicate. -/
def hpTipDup : HPVtx V := Sum.inr 2

@[simp] theorem hpOrig_inj {x y : V} : (hpOrig x : HPVtx V) = hpOrig y ↔ x = y := by
  simp [hpOrig]

@[simp] theorem hpOrig_ne_dup (x : V) : (hpOrig x : HPVtx V) ≠ hpDup := by simp [hpOrig, hpDup]
@[simp] theorem hpOrig_ne_tipV (x : V) : (hpOrig x : HPVtx V) ≠ hpTipV := by simp [hpOrig, hpTipV]
@[simp] theorem hpOrig_ne_tipDup (x : V) : (hpOrig x : HPVtx V) ≠ hpTipDup := by
  simp [hpOrig, hpTipDup]
@[simp] theorem hpDup_ne_tipV : (hpDup : HPVtx V) ≠ hpTipV := by simp [hpDup, hpTipV]
@[simp] theorem hpDup_ne_tipDup : (hpDup : HPVtx V) ≠ hpTipDup := by simp [hpDup, hpTipDup]
@[simp] theorem hpTipV_ne_tipDup : (hpTipV : HPVtx V) ≠ hpTipDup := by simp [hpTipV, hpTipDup]

/-- **The four shapes.** Case analysis on a gadget vertex, phrased in the named
constructors — `rcases` alone leaves raw `Sum.inr` values that the faces below
do not match syntactically. -/
@[elab_as_elim]
theorem hpVtx_cases {V : Type*} {motive : HPVtx V → Prop} (u : HPVtx V)
    (orig : ∀ x, motive (hpOrig x)) (dup : motive hpDup) (tipV : motive hpTipV)
    (tipDup : motive hpTipDup) : motive u := by
  rcases u with x | r
  · exact orig x
  · fin_cases r
    exacts [dup, tipV, tipDup]

/-- The gadget's adjacency relation, before symmetrization: the original
adjacencies, the duplicate joined to the neighbours of `v₀`, and one pendant at
`v₀`, one at the duplicate. -/
def hpRel (G : SimpleGraph V) (v₀ : V) : HPVtx V → HPVtx V → Prop
  | Sum.inl x, Sum.inl y => G.Adj x y
  | Sum.inl x, Sum.inr 0 => G.Adj v₀ x
  | Sum.inl x, Sum.inr 1 => x = v₀
  | Sum.inr 0, Sum.inl x => G.Adj v₀ x
  | Sum.inr 1, Sum.inl x => x = v₀
  | Sum.inr 0, Sum.inr 2 => True
  | Sum.inr 2, Sum.inr 0 => True
  | _, _ => False

instance instDecidableHpRel (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (v₀ : V) :
    DecidableRel (hpRel G v₀) := fun a b ↦ by
  unfold hpRel
  split <;> infer_instance

/-- The gadget graph. -/
def hpGraph (G : SimpleGraph V) (v₀ : V) : SimpleGraph (HPVtx V) :=
  SimpleGraph.fromRel (hpRel G v₀)

instance instDecidableRelHpGraph (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (v₀ : V) : DecidableRel (hpGraph G v₀).Adj := by
  unfold hpGraph
  infer_instance

variable {G : SimpleGraph V} {v₀ : V}

theorem hpGraph_adj (a b : HPVtx V) :
    (hpGraph G v₀).Adj a b ↔ a ≠ b ∧ (hpRel G v₀ a b ∨ hpRel G v₀ b a) :=
  SimpleGraph.fromRel_adj _ _ _

/-! ### The adjacency faces

One per pair of shapes; every proof about the gadget goes through these and
never unfolds `hpRel` again. -/

@[simp] theorem hpGraph_adj_orig_orig (x y : V) :
    (hpGraph G v₀).Adj (hpOrig x) (hpOrig y) ↔ G.Adj x y := by
  rw [hpGraph]
  refine ⟨fun h ↦ (h.2.elim id fun hh ↦ hh.symm : G.Adj x y), fun h ↦ ?_⟩
  exact ⟨by simpa using h.ne, Or.inl h⟩

@[simp] theorem hpGraph_adj_orig_dup (x : V) :
    (hpGraph G v₀).Adj (hpOrig x) hpDup ↔ G.Adj v₀ x :=
  ⟨fun h ↦ h.2.elim id id, fun h ↦ ⟨by simp, Or.inl h⟩⟩

@[simp] theorem hpGraph_adj_orig_tipV (x : V) :
    (hpGraph G v₀).Adj (hpOrig x) hpTipV ↔ x = v₀ :=
  ⟨fun h ↦ h.2.elim id id, fun h ↦ ⟨by simp, Or.inl h⟩⟩

@[simp] theorem hpGraph_adj_orig_tipDup (x : V) :
    ¬ (hpGraph G v₀).Adj (hpOrig x) hpTipDup := fun h ↦ h.2.elim id id

@[simp] theorem hpGraph_adj_dup_tipDup : (hpGraph G v₀).Adj hpDup hpTipDup :=
  ⟨by simp, Or.inl trivial⟩

@[simp] theorem hpGraph_adj_dup_tipV : ¬ (hpGraph G v₀).Adj (hpDup : HPVtx V) hpTipV :=
  fun h ↦ h.2.elim id id

@[simp] theorem hpGraph_adj_tipV_tipDup : ¬ (hpGraph G v₀).Adj (hpTipV : HPVtx V) hpTipDup :=
  fun h ↦ h.2.elim id id

/-- **The pendant at `v₀` names its neighbour**: only `v₀`. -/
theorem hpGraph_adj_tipV_iff (z : HPVtx V) :
    (hpGraph G v₀).Adj hpTipV z ↔ z = hpOrig v₀ := by
  rcases z with x | r
  · rw [adj_comm]
    exact (hpGraph_adj_orig_tipV x).trans (by simp [hpOrig])
  · fin_cases r <;>
      simp [hpGraph_adj, hpRel, hpTipV, hpOrig]

/-- **The pendant at the duplicate names its neighbour**: only the duplicate. -/
theorem hpGraph_adj_tipDup_iff (z : HPVtx V) :
    (hpGraph G v₀).Adj hpTipDup z ↔ z = hpDup := by
  rcases z with x | r
  · rw [adj_comm]
    exact iff_of_false (hpGraph_adj_orig_tipDup x) (by simp [hpDup])
  · fin_cases r <;>
      simp [hpGraph_adj, hpRel, hpDup, hpTipDup]

/-- The pendant at `v₀` has exactly one neighbour. -/
theorem neighborSet_hpTipV : (hpGraph G v₀).neighborSet hpTipV = {hpOrig v₀} := by
  ext z; exact hpGraph_adj_tipV_iff z

/-- The pendant at the duplicate has exactly one neighbour. -/
theorem neighborSet_hpTipDup : (hpGraph G v₀).neighborSet hpTipDup = {hpDup} := by
  ext z; exact hpGraph_adj_tipDup_iff z

/-- The inclusion of the original graph into the gadget. -/
def hpHom (G : SimpleGraph V) (v₀ : V) : G →g hpGraph G v₀ :=
  ⟨hpOrig, fun {x y} h ↦ (hpGraph_adj_orig_orig x y).mpr h⟩

/-! ## Forward: a circuit becomes a path

Rotate the circuit to start at `v₀` and drop its first edge: what is left is a
Hamiltonian path of `G` from `v₀` to a neighbour `w` of `v₀`. Read in the
gadget it runs from `hpOrig v₀` to `hpOrig w`; the duplicate is a neighbour of
`w` too, so the path extends onto it, and the two pendants cap the ends. -/

theorem exists_isHamiltonian_hpGraph [DecidableEq V]
    (h : ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle) :
    ∃ (a b : HPVtx V) (p : (hpGraph G v₀).Walk a b), p.IsHamiltonian := by
  obtain ⟨a, p, hp⟩ := h
  have hq : (p.rotate v₀ (hp.mem_support v₀)).IsHamiltonianCycle := hp.rotate _
  obtain ⟨w, hadj, r, hr⟩ := Walk.not_nil_iff.mp hq.isCycle.not_nil
  have hrham : r.IsHamiltonian := by
    have h' := hq.isHamiltonian_tail
    rw [hr] at h'
    simpa [Walk.IsHamiltonian] using h'
  have hD : r.reverse.IsHamiltonian := isHamiltonian_reverse_iff.mpr hrham
  have hsupp : (Walk.cons ((hpGraph_adj_tipV_iff (G := G) (v₀ := v₀) _).mpr rfl)
      (((r.reverse.map (hpHom G v₀)).concat ((hpGraph_adj_orig_dup w).mpr hadj)).concat
        hpGraph_adj_dup_tipDup)).support
      = hpTipV :: (r.reverse.support.map hpOrig ++ [hpDup, hpTipDup]) := by
    simp [Walk.support_concat, Walk.support_map, hpHom]
  have hpath : (Walk.cons ((hpGraph_adj_tipV_iff (G := G) (v₀ := v₀) _).mpr rfl)
      (((r.reverse.map (hpHom G v₀)).concat ((hpGraph_adj_orig_dup w).mpr hadj)).concat
        hpGraph_adj_dup_tipDup)).IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [hsupp]
    simp [List.nodup_append, hrham.isPath.support_nodup.map fun _ _ h ↦ hpOrig_inj.mp h,
      hpOrig, hpDup, hpTipV, hpTipDup]
  refine ⟨hpTipV, hpTipDup, _, hpath.isHamiltonian_of_mem fun z ↦ ?_⟩
  rw [hsupp]
  rcases z with x | s
  · exact List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem (hD.mem_support x)))
  · fin_cases s <;> simp [hpTipV, hpDup, hpTipDup]

/-! ## Backward: a path becomes a circuit

The two pendants have a single neighbour each, so each is an *end* of the path
(`eq_end_of_ncard_neighborSet_le_one`); the path therefore runs
`tipV — v₀ — ⋯ — w — dup — tipDup`, and peeling the three named vertices off
leaves a walk covering exactly the copies of `V`. Collapsing the gadget back
onto `G` turns it into a Hamiltonian path from `w` to `v₀`, and the edge
`v₀ — w` (which the duplicate's adjacency to `w` records) closes it. -/

/-- The collapse map: forget the gadget. The duplicate goes back onto `v₀`,
which is the point; the pendants go there too, as junk that no walk peeled
down to the copies of `V` ever meets. -/
def hpCollapse (v₀ : V) : HPVtx V → V := Sum.elim id fun _ ↦ v₀

variable [Fintype V] [DecidableEq V]

/-- **The backward direction, with the ends already identified.** -/
theorem exists_isHamiltonianCycle_of_isHamiltonian_tips (h3 : 3 ≤ Fintype.card V)
    {P : (hpGraph G v₀).Walk hpTipV hpTipDup} (hP : P.IsHamiltonian) :
    ∃ (c : V) (p : G.Walk c c), p.IsHamiltonianCycle := by
  -- Peel the pendant at `v₀`, then the pendant at the duplicate, then the duplicate.
  obtain ⟨y₀, hadj₀, q, rfl⟩ :=
    Walk.not_nil_iff.mp (Walk.not_nil_of_ne (p := P) (by simp))
  obtain rfl : y₀ = hpOrig v₀ := (hpGraph_adj_tipV_iff y₀).mp hadj₀
  obtain ⟨y₁, hadj₁, r, hqr⟩ :=
    Walk.not_nil_iff.mp (Walk.not_nil_of_ne (p := q.reverse) (by simp [hpOrig, hpTipDup]))
  obtain rfl : y₁ = hpDup := (hpGraph_adj_tipDup_iff y₁).mp hadj₁
  obtain ⟨y₂, hadj₂, r', hrr⟩ :=
    Walk.not_nil_iff.mp (Walk.not_nil_of_ne (p := r) (by simp [hpOrig, hpDup]))
  have hq : q = (Walk.cons hadj₁ r).reverse := by rw [← hqr, Walk.reverse_reverse]
  -- The support, peeled: the copies of `V`, then the duplicate, then the two pendants.
  have hsupp : (Walk.cons hadj₀ q).support
      = hpTipV :: (r'.support.reverse ++ [hpDup, hpTipDup]) := by
    rw [Walk.support_cons, hq, hrr]
    simp [Walk.support_append]
  have hnodup := hP.isPath.support_nodup
  rw [hsupp] at hnodup
  have htail := (List.nodup_cons.mp hnodup).2
  have htipV : hpTipV ∉ r'.support := fun hz ↦
    (List.nodup_cons.mp hnodup).1 (List.mem_append_left _ (List.mem_reverse.mpr hz))
  have hr'nodup : r'.support.Nodup := List.nodup_reverse.mp (List.nodup_append.mp htail).1
  have hdup : hpDup ∉ r'.support := fun hz ↦
    (List.nodup_append.mp htail).2.2 _ (List.mem_reverse.mpr hz) _ (by simp) rfl
  have htipDup : hpTipDup ∉ r'.support := fun hz ↦
    (List.nodup_append.mp htail).2.2 _ (List.mem_reverse.mpr hz) _ (by simp) rfl
  -- Everything the peeled walk visits is a copy of an original vertex.
  have hshape : ∀ z ∈ r'.support, ∃ x : V, z = hpOrig x := by
    intro z hz
    rcases z with x | s
    · exact ⟨x, rfl⟩
    · fin_cases s
      exacts [absurd hz hdup, absurd hz htipV, absurd hz htipDup]
  obtain ⟨w, rfl⟩ := hshape y₂ r'.start_mem_support
  have hG : G.Adj v₀ w := (hpGraph_adj_orig_dup w).mp hadj₂.symm
  -- Collapse the peeled walk onto `G`.
  have hedges : ∀ e ∈ r'.edges, e ∈ (G.comap (hpCollapse v₀)).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ z₁ z₂ =>
      obtain ⟨x₁, rfl⟩ := hshape z₁ (r'.fst_mem_support_of_mem_edges he)
      obtain ⟨x₂, rfl⟩ := hshape z₂ (r'.snd_mem_support_of_mem_edges he)
      exact (hpGraph_adj_orig_orig x₁ x₂).mp (r'.edges_subset_edgeSet he)
  have hcollapse : ∀ x : V, hpCollapse v₀ (hpOrig x) = x := fun _ ↦ rfl
  have hDraw : ((r'.transfer (G.comap (hpCollapse v₀)) hedges).map
      (SimpleGraph.Hom.comap (hpCollapse v₀) G)).support = r'.support.map (hpCollapse v₀) := by
    rw [Walk.support_map, Walk.support_transfer]
    rfl
  -- The endpoints only *compute* to `w` and `v₀`, so the walk is copied onto them.
  set D : G.Walk w v₀ := ((r'.transfer (G.comap (hpCollapse v₀)) hedges).map
    (SimpleGraph.Hom.comap (hpCollapse v₀) G)).copy rfl rfl with hDdef
  have hDsupp : D.support = r'.support.map (hpCollapse v₀) := by
    rw [hDdef, Walk.support_copy, hDraw]
  -- It is a Hamiltonian path of `G`: injective on the copies, and it meets them all.
  have hDham : D.IsHamiltonian := by
    refine (Walk.IsPath.mk' ?_).isHamiltonian_of_mem fun x ↦ ?_
    · rw [hDsupp]
      refine hr'nodup.map_on fun z₁ hz₁ z₂ hz₂ h ↦ ?_
      obtain ⟨x₁, rfl⟩ := hshape z₁ hz₁
      obtain ⟨x₂, rfl⟩ := hshape z₂ hz₂
      rw [hcollapse, hcollapse] at h
      exact congrArg hpOrig h
    · have hx := hP.mem_support (hpOrig x)
      rw [hsupp] at hx
      have hx' : hpOrig x ∈ r'.support := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h (by simp [hpOrig, hpTipV])
        · rcases List.mem_append.mp h with h | h
          · exact List.mem_reverse.mp h
          · exact absurd h (by simp [hpOrig, hpDup, hpTipDup])
      rw [hDsupp]
      exact List.mem_map_of_mem hx'
  -- Closing the path into a circuit: the shortcut edge is not already on it.
  refine ⟨v₀, Walk.cons hG D, ?_⟩
  rw [Walk.isHamiltonianCycle_isCycle_and_isHamiltonian_tail]
  refine ⟨(Walk.cons_isCycle_iff D hG).mpr ⟨hDham.isPath, fun hmem ↦ ?_⟩, by
    simpa [Walk.IsHamiltonian] using hDham⟩
  have hadjD : D.toSubgraph.Adj w v₀ :=
    (adj_toSubgraph_iff_mem_edges D).mpr (by rwa [Sym2.eq_swap] at hmem)
  have hsnd : D.getVert 1 = D.getVert D.length := by
    have h1 : D.getVert 1 = v₀ := hDham.isPath.snd_of_toSubgraph_adj hadjD
    rw [h1, D.getVert_length]
  have hlen : D.length = Fintype.card V - 1 := hDham.length_eq
  have := hDham.isPath.getVert_injOn (by simp; omega) (by simp) hsnd
  omega

/-- **The backward direction.** A Hamiltonian path of the gadget yields a
Hamiltonian circuit of the original graph: the two pendants force the ends, and
which end is which is settled by reversing. -/
theorem exists_isHamiltonianCycle_of_isHamiltonian (h3 : 3 ≤ Fintype.card V)
    {a b : HPVtx V} {P : (hpGraph G v₀).Walk a b} (hP : P.IsHamiltonian) :
    ∃ (c : V) (p : G.Walk c c), p.IsHamiltonianCycle := by
  have hncV : ((hpGraph G v₀).neighborSet hpTipV).ncard ≤ 1 := by
    rw [neighborSet_hpTipV]; simp
  have hncD : ((hpGraph G v₀).neighborSet hpTipDup).ncard ≤ 1 := by
    rw [neighborSet_hpTipDup]; simp
  have h1 := eq_end_of_ncard_neighborSet_le_one hP.isPath (hP.mem_support hpTipV) hncV
  have h2 := eq_end_of_ncard_neighborSet_le_one hP.isPath (hP.mem_support hpTipDup) hncD
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact absurd h2.symm (by simp)
  · subst h2
    exact exists_isHamiltonianCycle_of_isHamiltonian_tips h3 hP
  · subst h2
    exact exists_isHamiltonianCycle_of_isHamiltonian_tips h3 (isHamiltonian_reverse_iff.mpr hP)
  · exact absurd h2.symm (by simp)

/-- **The gadget is correct**: the graph has a Hamiltonian circuit exactly when
the gadget has a Hamiltonian path. -/
theorem exists_isHamiltonian_hpGraph_iff (h3 : 3 ≤ Fintype.card V) :
    (∃ (a b : HPVtx V) (p : (hpGraph G v₀).Walk a b), p.IsHamiltonian) ↔
      ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle :=
  ⟨fun ⟨_, _, _, hP⟩ ↦ exists_isHamiltonianCycle_of_isHamiltonian h3 hP,
    exists_isHamiltonian_hpGraph⟩

/-! ## The reduction

One degenerate branch, and it is the *source* side that forces it: under three
vertices HAMILTONIAN CIRCUIT is uniformly false, so those instances go to the
empty graph — which is where the choice of `v₀` also comes from, since fewer
than three vertices may mean none at all. -/

open scoped Classical in
/-- The gadget instance of a graph, with the degenerate branch. -/
noncomputable def hpInstance (x : GraphInstance) : GraphInstance :=
  if h : ∃ _ : x.V, 3 ≤ Fintype.card x.V then
    { V := HPVtx x.V, G := hpGraph x.G h.choose }
  else emptyInstance

/-- **HAMILTONIAN CIRCUIT → HAMILTONIAN PATH** (Garey–Johnson [GT39]). -/
noncomputable def hamiltonianCircuitToHamiltonianPath :
    HAMILTONIAN_CIRCUIT ⟶ᵣ HAMILTONIAN_PATH where
  map := hpInstance
  correct x := by
    classical
    rw [hpInstance]
    by_cases h : ∃ _ : x.V, 3 ≤ Fintype.card x.V
    · rw [dif_pos h]
      exact (exists_isHamiltonian_hpGraph_iff h.choose_spec).symm
    · rw [dif_neg h]
      refine iff_of_false (fun hc ↦ ?_) not_hamiltonianPath_emptyInstance
      have hlt : Fintype.card x.V < 3 := by
        by_contra hle
        push Not at hle
        obtain ⟨v⟩ : Nonempty x.V := Fintype.card_pos_iff.mp (by omega)
        exact h ⟨v, hle⟩
      exact not_hamiltonianCircuit_of_card_lt_three hlt hc

end Hardness

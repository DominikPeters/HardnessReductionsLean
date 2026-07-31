import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Logic.Relation

/-!
# Acyclicity of digraphs, and deletion

Mathlib's `Digraph` is a lattice-theory file: no walks, no cycles, no
connectivity. The feedback problems need none of that. A digraph has a cycle
exactly when some vertex reaches itself, so acyclicity is irreflexivity of the
transitive closure,

`Digraph.Acyclic D := ∀ v, ¬ Relation.TransGen D.Adj v v`,

and the two obligations a feedback reduction generates consume it in opposite
modes, neither of which ever takes a cycle apart:

* **Refuting** acyclicity means exhibiting one `TransGen v v`, and a gadget
  always knows a short explicit loop to exhibit — two steps for a bidirected
  edge, four for the split-vertex square of FEEDBACK ARC SET. Nothing is
  extracted *from* a hypothetical cycle, so no case analysis on its shape
  arises.
* **Establishing** acyclicity means exhibiting a rank: a function to `ℕ` that
  every surviving arc increases (`acyclic_of_rank`). A rank is a finite table
  in practice, and checking it is one case split per arc shape.

That asymmetry is why no walk type is needed here. Should some later proof
genuinely have to walk a cycle, the route is mathlib's
`List.Chain` bridge (`exists_isChain_cons_of_relationReflTransGen` and
`relationReflTransGen_of_exists_isChain`), which converts a reachability proof
into an explicit chain list — not a bespoke `Digraph.Walk` type.

Deletion is **spanning**: the vertex type is fixed and the deleted vertices are
merely isolated, so nothing has to be transported across a subtype. This is
sound for feedback problems because an isolated vertex lies on no cycle. Both
deletions shrink the digraph in the lattice order, and `Acyclic` is antitone
(`Digraph.Acyclic.mono`), which is what makes the deletion form of the two
problems agree with Garey–Johnson's "meets every cycle" form.
-/

namespace Hardness

variable {V W : Type*}

/-- A digraph is **acyclic** when no vertex reaches itself along a nonempty
directed path. A self-loop is a cycle, being a one-step such path. -/
def Digraph.Acyclic (D : Digraph V) : Prop := ∀ v, ¬ Relation.TransGen D.Adj v v

/-- **Rank certificate**: a digraph whose arcs all increase some `ℕ`-valued
function is acyclic. Every proof in this library that a constructed digraph is
acyclic goes through this lemma; the rank is a finite table on the gadget's
vertex shapes. -/
theorem Digraph.acyclic_of_rank {D : Digraph V} (f : V → ℕ)
    (h : ∀ a b, D.Adj a b → f a < f b) : Digraph.Acyclic D := fun v hv ↦
  absurd (Relation.transGen_minimal (r' := fun a b ↦ f a < f b) h v v hv) (lt_irrefl _)

/-- A digraph with no arcs at all is acyclic — the rank certificate with a
constant rank, whose hypothesis is vacuous. -/
theorem Digraph.acyclic_of_isEmpty_adj {D : Digraph V} (h : ∀ a b, ¬ D.Adj a b) :
    Digraph.Acyclic D :=
  Digraph.acyclic_of_rank (fun _ ↦ 0) fun a b hab ↦ absurd hab (h a b)

/-- Acyclicity pulls back along any arc-preserving map. Both the lattice
antitonicity and the renaming invariance of the feedback problems are
instances. -/
theorem Digraph.Acyclic.comap {D : Digraph V} {E : Digraph W} (h : Digraph.Acyclic E) (f : V → W)
    (hf : ∀ a b, D.Adj a b → E.Adj (f a) (f b)) : Digraph.Acyclic D := fun v hv ↦
  h (f v) (Relation.TransGen.lift f (fun a b hab ↦ hf a b hab) v v hv)

/-- **Antitonicity**: a subgraph of an acyclic digraph is acyclic. Deleting
vertices or arcs is the case this library uses. -/
theorem Digraph.Acyclic.mono {D D' : Digraph V} (h : Digraph.Acyclic D) (hle : D' ≤ D) :
    Digraph.Acyclic D' :=
  h.comap id fun _ _ hab ↦ hle hab

/-- An acyclic digraph has no self-loop. This is the whole operational content
of allowing loops: they are cycles, so a feedback set must break them. -/
theorem Digraph.Acyclic.not_adj_self {D : Digraph V} (h : Digraph.Acyclic D) (v : V) :
    ¬ D.Adj v v := fun hv ↦ h v (Relation.TransGen.single hv)

/-- **Renaming invariance**: acyclicity transfers across a bijection matching
the two adjacency relations. Stated with the correspondence as a hypothesis
rather than as a bundled isomorphism, because that is the form both the
certificate annexes and the representation layer produce. -/
theorem Digraph.acyclic_iff_of_equiv {D : Digraph V} {E : Digraph W} (e : V ≃ W)
    (hadj : ∀ a b : V, D.Adj a b ↔ E.Adj (e a) (e b)) :
    Digraph.Acyclic D ↔ Digraph.Acyclic E :=
  ⟨fun h ↦ h.comap e.symm fun a b hab ↦ (hadj _ _).mpr (by simpa using hab),
    fun h ↦ h.comap e fun a b hab ↦ (hadj a b).mp hab⟩

/-- Delete a set of vertices, keeping the vertex type: the deleted vertices
survive as isolated vertices, which lie on no cycle. -/
def Digraph.deleteVerts (D : Digraph V) (S : Set V) : Digraph V :=
  ⟨fun a b ↦ a ∉ S ∧ b ∉ S ∧ D.Adj a b⟩

@[simp]
theorem Digraph.deleteVerts_adj {D : Digraph V} {S : Set V} {a b : V} :
    (Digraph.deleteVerts D S).Adj a b ↔ a ∉ S ∧ b ∉ S ∧ D.Adj a b := Iff.rfl

theorem Digraph.deleteVerts_le (D : Digraph V) (S : Set V) : Digraph.deleteVerts D S ≤ D :=
  fun _ _ h ↦ h.2.2

/-- Delete a set of arcs. -/
def Digraph.deleteArcs (D : Digraph V) (F : Set (V × V)) : Digraph V :=
  ⟨fun a b ↦ D.Adj a b ∧ (a, b) ∉ F⟩

@[simp]
theorem Digraph.deleteArcs_adj {D : Digraph V} {F : Set (V × V)} {a b : V} :
    (Digraph.deleteArcs D F).Adj a b ↔ D.Adj a b ∧ (a, b) ∉ F := Iff.rfl

theorem Digraph.deleteArcs_le (D : Digraph V) (F : Set (V × V)) : Digraph.deleteArcs D F ≤ D :=
  fun _ _ h ↦ h.1

end Hardness

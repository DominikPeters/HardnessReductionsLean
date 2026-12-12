import HardnessReductions.Core
import HardnessReductions.Digraph.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# DIRECTED HAMILTONIAN CIRCUIT

Does the digraph have a directed cycle visiting every vertex exactly once?
Garey–Johnson [GT38].

The witness lists the vertices in traversal order. Repeating the first vertex
only for the adjacency check makes the closing arc mandatory without counting
the first vertex twice. The empty digraph has no starting vertex. A loop
suffices on one vertex, and two opposite arcs suffice on two vertices: unlike
an undirected edge traversed twice, they are distinct arcs.

Hardness proof (in `DirectedHamiltonianCircuit/`): from HAMILTONIAN CIRCUIT
(`FromHamiltonianCircuit.lean`, bidirect every edge on at least three vertices
and send smaller graphs to the empty digraph; certified in
`FromHamiltonianCircuit/Code.lean` and `FromHamiltonianCircuit/Adequacy.lean`).
-/

namespace Hardness

variable {V W : Type*}

/-- A directed Hamiltonian circuit is a nonempty enumeration of the vertices
without repetition, with an arc at every step including the return to the start. -/
def DigraphHamiltonian (D : Digraph V) : Prop :=
  ∃ (a : V) (tail : List V), (a :: tail).Nodup ∧ (∀ v : V, v ∈ a :: tail) ∧
    (a :: (tail ++ [a])).IsChain D.Adj

/-- DIRECTED HAMILTONIAN CIRCUIT: is there a directed cycle through every
vertex exactly once? -/
def DIRECTED_HAMILTONIAN_CIRCUIT : Problem DigraphInstance :=
  fun x ↦ DigraphHamiltonian x.D

/-- An arc-preserving bijection carries a circuit to a circuit: injectivity
preserves distinctness, surjectivity preserves coverage. -/
theorem DigraphHamiltonian.map {D : Digraph V} {E : Digraph W} (h : DigraphHamiltonian D)
    (e : V ≃ W) (hadj : ∀ a b : V, D.Adj a b → E.Adj (e a) (e b)) : DigraphHamiltonian E := by
  obtain ⟨a, tail, hnd, hall, hchain⟩ := h
  refine ⟨e a, tail.map e, hnd.map e.injective, ?_, ?_⟩
  · intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    exact List.mem_map_of_mem (f := e) (hall v)
  · simpa only [List.map_cons, List.map_append, List.map_nil] using
      List.isChain_map_of_isChain e hadj hchain

/-- **Renaming invariance**: a bijection matching the two adjacency relations
preserves and reflects existence of a directed Hamiltonian circuit. -/
theorem digraphHamiltonian_iff_of_equiv {D : Digraph V} {E : Digraph W} (e : V ≃ W)
    (hadj : ∀ a b : V, D.Adj a b ↔ E.Adj (e a) (e b)) :
    DigraphHamiltonian D ↔ DigraphHamiltonian E :=
  ⟨fun h ↦ h.map e fun a b ↦ (hadj a b).mp,
    fun h ↦ h.map e.symm fun a b hab ↦ (hadj _ _).mpr (by simpa using hab)⟩

end Hardness

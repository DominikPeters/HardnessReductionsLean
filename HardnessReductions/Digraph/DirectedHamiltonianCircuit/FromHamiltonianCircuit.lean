import HardnessReductions.Digraph.DirectedHamiltonianCircuit
import HardnessReductions.Digraph.DirectedHamiltonianCircuit.WalkBridge
import HardnessReductions.Graph.HamiltonianCircuit

/-!
# HAMILTONIAN CIRCUIT → DIRECTED HAMILTONIAN CIRCUIT

Replace each edge by the two corresponding arcs. On at least three vertices
a spanning directed circuit in the resulting digraph is exactly a simple
undirected Hamiltonian cycle, with a direction chosen for traversal.

The size guard is necessary. Bidirecting a single edge gives a directed
two-cycle, but the undirected walk would repeat an edge. The reduction
sends every source instance with fewer than three vertices to the empty
digraph. The directed problem itself retains its ordinary short circuits.
-/

namespace Hardness

/-- Bidirection preserves and reflects spanning circuits at size at least
three. The relation on consecutive vertices is unchanged; the size bound
rules out repeating an undirected edge when closing the list. -/
theorem digraphHamiltonian_ofSimpleGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h : 3 ≤ Fintype.card V) :
    DigraphHamiltonian (Digraph.ofSimpleGraph G) ↔
      ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle :=
  (exists_isHamiltonianCycle_iff_exists_list h).symm

private def emptyDirectedHcInstance : DigraphInstance where
  V := Fin 0
  D := ⟨fun _ _ ↦ False⟩

private def bidirectedHcInstance (x : GraphInstance) : DigraphInstance where
  V := x.V
  D := Digraph.ofSimpleGraph x.G

/-- Bidirection on graphs with at least three vertices, and a fixed empty
digraph otherwise. The two-vertex case cannot use unguarded bidirection. -/
def hcToDirectedHc : HAMILTONIAN_CIRCUIT ⟶ᵣ DIRECTED_HAMILTONIAN_CIRCUIT where
  map x := if 3 ≤ Fintype.card x.V then bidirectedHcInstance x else emptyDirectedHcInstance
  correct x := by
    by_cases h : 3 ≤ Fintype.card x.V
    · rw [if_pos h]
      exact (digraphHamiltonian_ofSimpleGraph_iff h).symm
    · rw [if_neg h]
      refine iff_of_false (not_hamiltonianCircuit_of_card_lt_three (Nat.lt_of_not_ge h)) ?_
      rintro ⟨a, -⟩
      exact Fin.elim0 a

end Hardness

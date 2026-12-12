import HardnessReductions.Digraph.DirectedHamiltonianCircuit.FromHamiltonianCircuit
import HardnessReductions.Digraph.DirectedHamiltonianCircuit.FromHamiltonianCircuit.Code

/-!
# Adequacy of the directed Hamiltonian circuit reduction

On the main branch both decoders use exactly the same vertex positions and
the reused bidirection theorem identifies adjacency. The exceptional branch
is the empty digraph, which cannot supply a starting vertex.
-/

namespace Hardness.Cert

/-- The guarded bidirection program is a correct reduction from undirected
to directed HAMILTONIAN CIRCUIT. -/
def hcToDirectedHcCertified :
    CertifiedReduction Concrete.HAMILTONIAN_CIRCUIT Concrete.DIRECTED_HAMILTONIAN_CIRCUIT where
  code := hcToDirectedHcCode
  correct x := by
    by_cases h : 3 ≤ x.1.length
    · rw [hcToDirectedHcCode_eval_main h]
      have hV : 3 ≤ Fintype.card (decodeGraph x).V := by
        change 3 ≤ Fintype.card (Fin x.1.length)
        simpa using h
      change Hardness.HAMILTONIAN_CIRCUIT (decodeGraph x).forgetThreshold ↔
        DigraphHamiltonian (decodeDigraph (bidirectGraphCode.eval x)).D
      rw [decodeDigraph_bidirectGraphCode_D]
      exact (digraphHamiltonian_ofSimpleGraph_iff hV).symm
    · rw [hcToDirectedHcCode_eval_empty h]
      have hV : Fintype.card (decodeGraph x).V < 3 := by
        change Fintype.card (Fin x.1.length) < 3
        simpa using Nat.lt_of_not_ge h
      refine iff_of_false (not_hamiltonianCircuit_of_card_lt_three
        (x := (decodeGraph x).forgetThreshold) hV) ?_
      rintro ⟨a, -⟩
      exact Fin.elim0 a

end Hardness.Cert

import HardnessReductions.Digraph.Bidirection

/-!
# Program: Hamiltonian Circuit → Directed Hamiltonian Circuit

A single edge on two vertices would bidirect to a directed Hamiltonian
circuit, but is not an undirected circuit. Test the length of the explicit
vertex list first. From three vertices on, reuse the sanitized bidirection
`bidirectGraphCode` and its decoding theorem `decodeDigraph_bidirectGraphCode_D`.
Neither problem reads the threshold. The cost and output-size bounds follow
from `Code.cost_size_le_polyBound`.
-/

namespace Hardness
namespace Cert

/-- Bidirect the graph on at least three vertices; otherwise emit the empty digraph. -/
def hcToDirectedHcCode : Code GraphTy DigraphTy :=
  .branch (.comp (.pair (.const .nat 3) gNumVertices) .natLe)
    bidirectGraphCode (.const DigraphTy ([], ([], 0)))

/-- The positions form a triangle even when all three labels coincide. -/
example : hcToDirectedHcCode.eval ([7, 7, 7], ([(0, 1), (1, 2), (2, 0)], 9)) =
    ([7, 7, 7], ([(0, 1), (1, 2), (2, 0), (1, 0), (2, 1), (0, 2)], 9)) := by rfl

/-- A diagonal and out-of-range endpoints disappear before bidirection. -/
example : hcToDirectedHcCode.eval ([4, 5, 6], ([(0, 0), (3, 1), (2, 0), (1, 4)], 0)) =
    ([4, 5, 6], ([(2, 0), (0, 2)], 0)) := by rfl

/-- Two vertices joined by a single edge: do not introduce a directed two-cycle. -/
example : hcToDirectedHcCode.eval ([5, 7], ([(0, 1)], 3)) = ([], ([], 0)) := by rfl

theorem hcToDirectedHcCode_eval_main {x : GraphTy.denote} (h : 3 ≤ x.1.length) :
    hcToDirectedHcCode.eval x = bidirectGraphCode.eval x := by
  apply branch_eval_true
  exact decide_eq_true h

theorem hcToDirectedHcCode_eval_empty {x : GraphTy.denote} (h : ¬ 3 ≤ x.1.length) :
    hcToDirectedHcCode.eval x = ([], ([], 0)) := by
  apply branch_eval_false
  exact decide_eq_false h

end Cert
end Hardness

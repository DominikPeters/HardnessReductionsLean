import HardnessReductions.Core
import HardnessReductions.Graph.Defs
import HardnessReductions.Hamiltonicity

/-!
# HAMILTONIAN CIRCUIT

Does the graph have a cycle visiting every vertex exactly once?

Hardness proof (in `HamiltonianCircuit/`): from VERTEX COVER
(`FromVertexCover.lean`, Garey–Johnson's Theorem 3.4 — a twelve-vertex
cover-testing component per edge, threaded into one chain per vertex, plus `k`
selector vertices).

## The predicate

Deliberately *not* mathlib's `SimpleGraph.IsHamiltonian`, which reads
`Fintype.card α ≠ 1 → ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle`. That guard
makes the one-vertex graph a yes-instance — a sensible convention for a graph
theory library, an edge case leaking into every gadget proof here. Under the
definition below the empty and one-vertex graphs are no-instances (no cycle is
shorter than a triangle) and the triangle is the smallest yes-instance, which
is what the reduction's degenerate branches want to emit.

The mathlib API is still what proves things about it: the reduction's forward
direction goes through `exists_isHamiltonianCycle_of_isCycles` and
`exists_isHamiltonianCycle_mono` (`Hamiltonicity.lean`), and its backward
direction through the local degree-2 forcing lemma of the same file. Note that
`Walk.IsHamiltonianCycle` carries `[DecidableEq]` in its signature; the instance
bundle supplies it.
-/

namespace Hardness

/-- HAMILTONIAN CIRCUIT: is there a cycle through every vertex exactly once? -/
def HAMILTONIAN_CIRCUIT : Problem GraphInstance :=
  fun x ↦ ∃ (a : x.V) (p : x.G.Walk a a), p.IsHamiltonianCycle

/-- **Renaming invariance**: having a Hamiltonian circuit transfers across a
bijection matching the two adjacency relations. The witness is transported by
`Walk.IsHamiltonianCycle.map`, which asks exactly for bijectivity. -/
theorem exists_isHamiltonianCycle_iff_of_equiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ a b : V, G.Adj a b ↔ H.Adj (e a) (e b)) :
    (∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle) ↔
      ∃ (a : W) (p : H.Walk a a), p.IsHamiltonianCycle := by
  constructor
  · rintro ⟨a, p, hp⟩
    exact ⟨e a, p.map ⟨e, fun {u v} h ↦ (hadj u v).mp h⟩, hp.map e.bijective⟩
  · rintro ⟨a, p, hp⟩
    refine ⟨e.symm a, p.map ⟨e.symm, fun {u v} h ↦ ?_⟩, hp.map e.symm.bijective⟩
    exact (hadj _ _).mpr (by rwa [e.apply_symm_apply, e.apply_symm_apply])

end Hardness

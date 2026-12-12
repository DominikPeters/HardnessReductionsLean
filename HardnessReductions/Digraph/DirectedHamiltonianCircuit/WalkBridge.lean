import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Hamiltonian cycles as closed lists

A Hamiltonian cycle records its basepoint twice. Dropping the last copy
gives a list of distinct vertices; appending it again recovers the chain of
adjacencies.
-/

namespace Hardness

open SimpleGraph SimpleGraph.Walk

/-- On at least three vertices, a Hamiltonian cycle is exactly a listing of
all vertices without repetition that follows edges back to its start. With
two vertices an edge traversed both ways gives such a list but not a cycle. -/
theorem exists_isHamiltonianCycle_iff_exists_list {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h3 : 3 ≤ Fintype.card V) :
    (∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle) ↔
      ∃ (a : V) (tail : List V), (a :: tail).Nodup ∧ (∀ v : V, v ∈ a :: tail) ∧
        (a :: (tail ++ [a])).IsChain G.Adj := by
  constructor
  · rintro ⟨a, p, hp⟩
    refine ⟨a, p.dropLast.support.tail, ?_⟩
    rw [← List.cons_append, cons_tail_support, support_dropLast_concat hp.isCycle.not_nil]
    exact ⟨hp.isCycle.isPath_dropLast.support_nodup,
      fun v ↦ p.support_tail_perm_support_dropLast.mem_iff.mp (hp.isHamiltonian_tail.mem_support v),
      p.isChain_adj_support⟩
  · rintro ⟨a, tail, hn, hm, hc⟩
    let p : G.Walk a a :=
      (ofSupport ((a :: tail) ++ [a]) (by simp) hc).copy rfl List.getLast_concat
    have hs : p.support = a :: (tail ++ [a]) := by
      simp only [p, support_copy, support_ofSupport, List.cons_append]
    have hne : ¬ p.Nil := by rw [nil_iff_support_eq, hs]; simp
    -- The walk's tail visits the same vertices, now ending at the basepoint.
    have hrot : p.tail.support.Perm (a :: tail) := by
      rw [support_tail_of_not_nil p hne, hs, List.tail_cons]
      exact List.perm_append_comm (l₁ := tail) (l₂ := [a])
    have hham : p.tail.IsHamiltonian :=
      (IsPath.mk' (hrot.nodup_iff.mpr hn)).isHamiltonian_of_mem
        (fun v ↦ hrot.mem_iff.mpr (hm v))
    refine ⟨a, p, isCycle_iff_isPath_tail_and_le_length.mpr ⟨hham.isPath, ?_⟩, hham⟩
    rw [← length_tail_add_one hne, hham.length_eq]
    omega

end Hardness

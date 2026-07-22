import HardnessReductions.Graph.HamiltonianCircuit
import HardnessReductions.Networks.TravelingSalesman

/-!
# HAMILTONIAN CIRCUIT → TRAVELING SALESMAN

Garey–Johnson's [ND22], and Karp's: the cities are the vertices, an edge of the
graph costs `1`, a non-edge costs `2`, and the budget is the number of cities.
A tour spends at least `1` per city, so it comes in at budget exactly when
every step it takes is an edge — which is exactly a Hamiltonian circuit, read
as a cyclic enumeration.

## What the entry actually rests on

Two things, and neither is arithmetic:

* `exists_isHamiltonianCycle_iff_exists_equiv` (`Hamiltonicity.lean`) — the
  passage between a Hamiltonian cycle and a cyclic enumeration of the vertices.
  TSP quantifies over orderings, HAMILTONIAN CIRCUIT over walks, and this is
  the only place the two meet.
* `sum_ite_one_two_le_card` — the pigeonhole: `card V` terms, each `1` or `2`,
  sum to at most `card V` exactly when every one of them is `1`. This is the
  whole of "the tour comes in on budget iff it uses only edges".

## The three-vertex guard

The same guard as HAMILTONIAN PATH's, and for a related reason. On two adjacent
cities the enumeration `⟨c₁, c₂⟩` is a legal tour of length `1 + 1 = 2 = B`, so
the gadget says yes, while HAMILTONIAN CIRCUIT says no (mathlib's cycles have
length at least three). Below three vertices HAMILTONIAN CIRCUIT is uniformly
false, so that range is the degenerate branch, answering with `oneCityInstance`.
-/

namespace Hardness

open Finset

variable {n : ℕ}

/-- **The pigeonhole behind the budget.** `n` terms, each `1` or `2`, sum to at
most `n` exactly when every one of them is `1`: one failing term pushes the sum
strictly past `n`. -/
theorem sum_ite_one_two_le_card (P : Fin n → Prop) [DecidablePred P] :
    ∑ i, (if P i then 1 else 2) ≤ n ↔ ∀ i, P i := by
  constructor
  · intro h i
    by_contra hi
    have hlt : ∑ _j : Fin n, 1 < ∑ j, (if P j then 1 else 2) :=
      Finset.sum_lt_sum (fun j _ ↦ by split <;> omega)
        ⟨i, Finset.mem_univ i, by rw [if_neg hi]; omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hlt
    omega
  · intro h
    simp [h]

/-- The gadget: the vertices as cities, `1` along an edge and `2` across a
non-edge, and the number of cities as the budget. -/
def tspInstance (x : GraphInstance) : TSPInstance where
  V := x.V
  d := fun a b ↦ if x.G.Adj a b then 1 else 2
  dsymm := fun a b ↦ by simp only [SimpleGraph.adj_comm x.G a b]
  B := Fintype.card x.V

/-- **The gadget is correct** on three cities or more: a tour within budget is
one that only ever steps along an edge, and a cyclic enumeration by edges is a
Hamiltonian circuit. -/
theorem travelingSalesman_tspInstance_iff (x : GraphInstance) (h3 : 3 ≤ Fintype.card x.V) :
    TRAVELING_SALESMAN (tspInstance x) ↔ HAMILTONIAN_CIRCUIT x := by
  rw [HAMILTONIAN_CIRCUIT, exists_isHamiltonianCycle_iff_exists_equiv h3]
  refine exists_congr fun σ ↦ ?_
  exact sum_ite_one_two_le_card fun i ↦ x.G.Adj (σ i) (σ (finRotate _ i))

/-- **HAMILTONIAN CIRCUIT reduces to TRAVELING SALESMAN.** Garey–Johnson
[ND22]. Below three cities the source is uniformly false and the gadget is not,
so that range is answered with a fixed no-instance. -/
def hamiltonianCircuitToTravelingSalesman : HAMILTONIAN_CIRCUIT ⟶ᵣ TRAVELING_SALESMAN where
  map x := if 3 ≤ Fintype.card x.V then tspInstance x else oneCityInstance
  correct x := by
    by_cases h : 3 ≤ Fintype.card x.V
    · rw [if_pos h]
      exact (travelingSalesman_tspInstance_iff x h).symm
    · rw [if_neg h]
      exact iff_of_false (not_hamiltonianCircuit_of_card_lt_three (by omega))
        not_travelingSalesman_oneCityInstance

end Hardness

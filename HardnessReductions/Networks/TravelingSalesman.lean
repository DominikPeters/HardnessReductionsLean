import HardnessReductions.Core
import HardnessReductions.Networks.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# TRAVELING SALESMAN

Is there a tour through all the cities of length at most `B`?

Hardness proof (in `TravelingSalesman/`): from HAMILTONIAN CIRCUIT
(`FromHamiltonianCircuit.lean`, Garey–Johnson [ND22] — distance `1` along the
edges of the graph and `2` everywhere else, budget the number of cities;
certified in `FromHamiltonianCircuit/Certified.lean`).

## The predicate

Garey–Johnson asks for an *ordering* `⟨c_π(1), …, c_π(m)⟩` of the cities, and
that is what the predicate says: an enumeration `σ : Fin (card V) ≃ V`, its
length the sum of the distances between consecutive cities, the tour closing
from the last back to the first. The cyclic successor is `finRotate`, not
`· + 1`: the literal `1` of `Fin n` needs a `NeZero n` instance, which an
instance whose city type might be empty cannot supply, whereas `finRotate` is
total in `n`.

That the question is about orderings rather than about walks in a graph is the
gap this entry's reduction has to cross, and it crosses it once and for all
with `exists_isHamiltonianCycle_iff_exists_equiv` (`Hamiltonicity.lean`): a
graph on three vertices or more has a Hamiltonian cycle exactly when its
vertices enumerate cyclically along adjacencies.

Under this definition the *empty* instance is a yes-instance — the empty sum is
`0` — so the instance a reduction emits to say "no" cannot be the empty one; it
is `oneCityInstance`, one city at positive distance from itself with no budget.
-/

namespace Hardness

/-- TRAVELING SALESMAN: is there an ordering of the cities whose round trip has
length at most `B`? -/
def TRAVELING_SALESMAN : Problem TSPInstance :=
  fun x ↦ ∃ σ : Fin (Fintype.card x.V) ≃ x.V,
    ∑ i, x.d (σ i) (σ (finRotate _ i)) ≤ x.B

/-- A fixed no-instance: a single city, a positive distance from itself, and no
budget at all. (The *empty* instance is a yes-instance here, its tour being the
empty sum, so this is the small no-instance a branching reduction wants.) -/
def oneCityInstance : TSPInstance where
  V := Fin 1
  d := fun _ _ ↦ 1
  dsymm := fun _ _ ↦ rfl
  B := 0

theorem not_travelingSalesman_oneCityInstance : ¬ TRAVELING_SALESMAN oneCityInstance := by
  rintro ⟨σ, hσ⟩
  simp [oneCityInstance] at hσ

end Hardness

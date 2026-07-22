import HardnessReductions.Graph.Representation
import HardnessReductions.Networks.TravelingSalesman.FromHamiltonianCircuit.Certified

/-!
# Representation: the bundled network problems are their concrete encodings

The `Networks/` counterpart of `Graph/Representation.lean`: the concrete TSP
problem is *defined* as the pullback of the bundled one along `decodeTSP`, and
this file supplies the other leg — that encoding loses nothing.

`encodeTSP` numbers the cities by `Fintype.equivFin` and lists the distance of
*every* ordered pair under the key of its two numbers. Listing both
orientations is what makes the round trip a one-liner: the decoder looks up
`(min, max)`, and whichever of the two orientations that is, the entry is
there, carrying the same distance by `dsymm`.

The encode direction is noncomputable and deliberately not a `Code` program,
for the reason `Graph/Representation.lean` gives at length: a bundled instance
carries an arbitrary `Fintype`, which is not `Ty`-data, so encoding is not a
computational step of any pipeline but the statement that the concrete side
speaks about all instances.
-/

namespace Hardness
namespace Cert

/-! ## The encoding map -/

/-- Encode a bundled TSP instance concretely: number the cities, list every
ordered pair's distance under the pair of numbers, pass the bound through.
City labels are irrelevant under the decoding — only the length of the list
matters — so the list is a run of zeros. -/
noncomputable def encodeTSP (x : TSPInstance) : TSPTy.denote :=
  (List.replicate (Fintype.card x.V) 0,
    ((Finset.univ : Finset (x.V × x.V)).toList.map
        fun p ↦ (((Fintype.equivFin x.V p.1 : ℕ), (Fintype.equivFin x.V p.2 : ℕ)),
          x.d p.1 p.2),
      x.B))

theorem length_encodeTSP_cities (x : TSPInstance) :
    (encodeTSP x).1.length = Fintype.card x.V := by
  simp [encodeTSP]

/-- The city bijection underlying the encoding. -/
noncomputable def encodeEquivTSP (x : TSPInstance) : x.V ≃ Fin (encodeTSP x).1.length :=
  (Fintype.equivFin x.V).trans (finCongr (length_encodeTSP_cities x).symm)

@[simp] theorem encodeEquivTSP_val (x : TSPInstance) (v : x.V) :
    (encodeEquivTSP x v : ℕ) = (Fintype.equivFin x.V v : ℕ) := rfl

theorem mem_encodeTSP_weights (x : TSPInstance) (u v : x.V) :
    (((Fintype.equivFin x.V u : ℕ), (Fintype.equivFin x.V v : ℕ)), x.d u v) ∈
      (encodeTSP x).2.1 :=
  List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ (u, v)))

/-- The lookup finds what the encoding listed: the numbering is injective, so
the entry under a pair of numbers is the distance of exactly those two
cities. -/
theorem weightOf_encodeTSP (x : TSPInstance) (u v : x.V) :
    weightOf (encodeTSP x).2.1
        ((Fintype.equivFin x.V u : ℕ), (Fintype.equivFin x.V v : ℕ)) = x.d u v := by
  refine weightOf_eq_of_mem (mem_encodeTSP_weights x u v) ?_
  rintro q hq hkey
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hkey
  rw [show p.1 = u from (Fintype.equivFin x.V).injective (Fin.val_injective h1),
    show p.2 = v from (Fintype.equivFin x.V).injective (Fin.val_injective h2)]

/-- **The round trip**: the decoded encoding has the original distances, along
the city bijection. This is the renaming-invariance hypothesis
`travelingSalesman_iff_of_equiv` consumes. -/
theorem encodeTSP_d (x : TSPInstance) (u v : x.V) :
    x.d u v = (decodeTSP (encodeTSP x)).d (encodeEquivTSP x u) (encodeEquivTSP x v) := by
  rw [decodeTSP_d]
  rcases le_total (encodeEquivTSP x u : ℕ) (encodeEquivTSP x v : ℕ) with h | h
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
    exact (weightOf_encodeTSP x u v).symm
  · rw [Nat.min_eq_right h, Nat.max_eq_left h]
    exact (x.dsymm u v).trans (weightOf_encodeTSP x v u).symm

/-! ## The representation theorems -/

/-- TRAVELING SALESMAN is faithfully represented by its concrete encoding. -/
noncomputable def travelingSalesmanToConcrete :
    TRAVELING_SALESMAN ⟶ᵣ Concrete.TRAVELING_SALESMAN :=
  ⟨encodeTSP, fun x ↦ travelingSalesman_iff_of_equiv (encodeEquivTSP x) (encodeTSP_d x) rfl⟩

/-- …and represents it: decoding is the identity on the problem. -/
def concreteToTravelingSalesman : Concrete.TRAVELING_SALESMAN ⟶ᵣ TRAVELING_SALESMAN :=
  ⟨decodeTSP, fun _ ↦ Iff.rfl⟩

/-- The payoff, as in `Graph/Representation.lean`: the bundled reduction
HAMILTONIAN CIRCUIT → TRAVELING SALESMAN, recovered from the *certified*
program alone, by composing through the two representations. -/
noncomputable example : HAMILTONIAN_CIRCUIT ⟶ᵣ TRAVELING_SALESMAN :=
  hamiltonianCircuitToConcrete.comp
    (hamiltonianCircuitToTravelingSalesmanCertified.toReduction.comp
      concreteToTravelingSalesman)

end Cert
end Hardness

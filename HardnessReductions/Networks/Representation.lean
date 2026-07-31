import HardnessReductions.Graph.Representation
import HardnessReductions.Sets.Representation
import HardnessReductions.Networks.TravelingSalesman.FromHamiltonianCircuit.Certified
import HardnessReductions.Networks.SteinerTree.FromExactCover3.Adequacy

/-!
# Representation: the bundled network problems are their concrete encodings

The `Networks/` counterpart of `Graph/Representation.lean`: each concrete
network problem is *defined* as the pullback of the bundled one along its
decoder, and this file supplies the other leg — that encoding loses nothing.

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

/-! ## The encoding map for TSP -/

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

/-! ## Steiner instances

`encodeSteiner` numbers the vertices, lists *both* orientations of every edge
with that edge's weight, and lists the numbers of the required vertices. Both
orientations is what makes the two round trips one-liners: the decoder reads an
adjacency in either orientation and a weight under the normalized key, and
whichever of the two orientations the normalized key is, the entry is there
carrying the same weight — a weight is a function on `Sym2`, so the two
orientations cannot disagree.

The encoding is `Classical`: `SteinerInstance` carries no decidable adjacency
(`Networks/Defs.lean` says why), and this side of the layer is noncomputable
anyway. -/

open scoped Classical in
/-- Encode a bundled Steiner instance concretely. Vertex labels are irrelevant
under the decoding — only the length of the list matters — so the list is a run
of zeros. -/
noncomputable def encodeSteiner (x : SteinerInstance) : SteinerTy.denote :=
  (List.replicate (Fintype.card x.V) 0,
    (((Finset.univ : Finset (x.V × x.V)).filter fun p ↦ x.G.Adj p.1 p.2).toList.map
        fun p ↦ (((Fintype.equivFin x.V p.1 : ℕ), (Fintype.equivFin x.V p.2 : ℕ)),
          x.w s(p.1, p.2)),
      (x.R.toList.map fun v ↦ (Fintype.equivFin x.V v : ℕ), x.B)))

theorem length_encodeSteiner_vertices (x : SteinerInstance) :
    (encodeSteiner x).1.length = Fintype.card x.V := by
  simp [encodeSteiner]

/-- The vertex bijection underlying the encoding. -/
noncomputable def encodeEquivSteiner (x : SteinerInstance) :
    x.V ≃ Fin (encodeSteiner x).1.length :=
  (Fintype.equivFin x.V).trans (finCongr (length_encodeSteiner_vertices x).symm)

@[simp] theorem encodeEquivSteiner_val (x : SteinerInstance) (v : x.V) :
    (encodeEquivSteiner x v : ℕ) = (Fintype.equivFin x.V v : ℕ) := rfl

open scoped Classical in
theorem mem_encodeSteiner_edges {x : SteinerInstance} {u v : x.V} (h : x.G.Adj u v) :
    (((Fintype.equivFin x.V u : ℕ), (Fintype.equivFin x.V v : ℕ)), x.w s(u, v)) ∈
      (encodeSteiner x).2.1 :=
  List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), h⟩))

open scoped Classical in
/-- Every entry of the emitted list comes from an adjacent pair of vertices. -/
theorem adj_of_mem_encodeSteiner_edges {x : SteinerInstance} {q : (ℕ × ℕ) × ℕ}
    (hq : q ∈ (encodeSteiner x).2.1) :
    ∃ u v : x.V, x.G.Adj u v ∧
      q = (((Fintype.equivFin x.V u : ℕ), (Fintype.equivFin x.V v : ℕ)), x.w s(u, v)) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact ⟨p.1, p.2, (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2, rfl⟩

theorem weightOf_encodeSteiner {x : SteinerInstance} {u v : x.V} (h : x.G.Adj u v) :
    weightOf (encodeSteiner x).2.1
        ((Fintype.equivFin x.V u : ℕ), (Fintype.equivFin x.V v : ℕ)) = x.w s(u, v) := by
  refine weightOf_eq_of_mem (mem_encodeSteiner_edges h) ?_
  rintro q hq hkey
  obtain ⟨a, b, -, rfl⟩ := adj_of_mem_encodeSteiner_edges hq
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hkey
  rw [show a = u from (Fintype.equivFin x.V).injective (Fin.val_injective h1),
    show b = v from (Fintype.equivFin x.V).injective (Fin.val_injective h2)]

/-- **The round trip, on adjacencies.** -/
theorem encodeSteiner_adj (x : SteinerInstance) (a b : x.V) :
    x.G.Adj a b ↔ (decodeSteiner (encodeSteiner x)).G.Adj
      (encodeEquivSteiner x a) (encodeEquivSteiner x b) := by
  rw [decodeSteiner_adj]
  constructor
  · intro h
    exact ⟨fun hc ↦ h.ne ((encodeEquivSteiner x).injective hc),
      Or.inl (List.mem_map_of_mem (mem_encodeSteiner_edges h))⟩
  · rintro ⟨-, hm | hm⟩ <;> obtain ⟨q, hq, hkey⟩ := List.mem_map.mp hm <;>
      obtain ⟨u, v, huv, rfl⟩ := adj_of_mem_encodeSteiner_edges hq <;>
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hkey
    · rw [show a = u from ((Fintype.equivFin x.V).injective (Fin.val_injective h1)).symm,
        show b = v from ((Fintype.equivFin x.V).injective (Fin.val_injective h2)).symm]
      exact huv
    · rw [show b = u from ((Fintype.equivFin x.V).injective (Fin.val_injective h1)).symm,
        show a = v from ((Fintype.equivFin x.V).injective (Fin.val_injective h2)).symm]
      exact huv.symm

/-- **The round trip, on weights**, on the edges where it is read. -/
theorem encodeSteiner_w (x : SteinerInstance) (s : Sym2 x.V) (hs : s ∈ x.G.edgeSet) :
    x.w s = (decodeSteiner (encodeSteiner x)).w (Sym2.map (encodeEquivSteiner x) s) := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, decodeSteiner_w]
    rcases le_total (encodeEquivSteiner x a : ℕ) (encodeEquivSteiner x b : ℕ) with hle | hle
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
      exact (weightOf_encodeSteiner hs).symm
    · have hba : x.G.Adj b a := (show x.G.Adj a b from hs).symm
      rw [Nat.min_eq_right hle, Nat.max_eq_left hle]
      exact (congrArg x.w Sym2.eq_swap).trans (weightOf_encodeSteiner hba).symm

/-- **The round trip, on the required set.** -/
theorem encodeSteiner_R (x : SteinerInstance) (v : x.V) :
    v ∈ x.R ↔ encodeEquivSteiner x v ∈ (decodeSteiner (encodeSteiner x)).R := by
  rw [mem_decodeSteiner_R, encodeEquivSteiner_val]
  change _ ↔ (Fintype.equivFin x.V v : ℕ) ∈
    x.R.toList.map fun u ↦ (Fintype.equivFin x.V u : ℕ)
  rw [List.mem_map]
  constructor
  · exact fun h ↦ ⟨v, Finset.mem_toList.mpr h, rfl⟩
  · rintro ⟨u, hu, hval⟩
    rw [show u = v from (Fintype.equivFin x.V).injective (Fin.val_injective hval)] at hu
    exact Finset.mem_toList.mp hu

/-- The payoff, as in `Graph/Representation.lean`: the bundled reduction
HAMILTONIAN CIRCUIT → TRAVELING SALESMAN, recovered from the *certified*
program alone, by composing through the two representations. -/
noncomputable example : HAMILTONIAN_CIRCUIT ⟶ᵣ TRAVELING_SALESMAN :=
  hamiltonianCircuitToConcrete.comp
    (hamiltonianCircuitToTravelingSalesmanCertified.toReduction.comp
      concreteToTravelingSalesman)

/-- STEINER TREE IN GRAPHS is faithfully represented by its concrete
encoding. -/
noncomputable def steinerTreeToConcrete : STEINER_TREE ⟶ᵣ Concrete.STEINER_TREE :=
  ⟨encodeSteiner, fun x ↦ steinerTree_iff_of_equiv (encodeEquivSteiner x)
    (encodeSteiner_adj x) (encodeSteiner_w x) (encodeSteiner_R x) rfl⟩

/-- …and represents it: decoding is the identity on the problem. -/
def concreteToSteinerTree : Concrete.STEINER_TREE ⟶ᵣ STEINER_TREE :=
  ⟨decodeSteiner, fun _ ↦ Iff.rfl⟩

/-- The cross-domain payoff: EXACT COVER BY 3-SETS → STEINER TREE between the
*bundled* problems, from the certified program alone, composed through the
`Sets/` pair on the left and the `Networks/` pair on the right. -/
noncomputable example : EXACT_COVER_3 ⟶ᵣ STEINER_TREE :=
  exactCover3ToConcrete.comp
    (exactCover3ToSteinerTreeCertified.toReduction.comp concreteToSteinerTree)

end Cert
end Hardness

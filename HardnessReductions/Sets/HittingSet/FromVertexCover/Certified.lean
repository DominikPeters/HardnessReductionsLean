import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.VertexCover.FromSat.Certified
import HardnessReductions.Sets.Encoding
import HardnessReductions.Sets.HittingSet.FromVertexCover

/-!
# Vertex Cover → Hitting Set, certified

The change-of-vocabulary reduction (a vertex cover *is* a hitting set of the
edge system) as a program of the builder language, with its bridged correctness
on concrete instances. Polynomial cost and output-size bounds are free, from
`Code.cost_size_le_polyBound`.

The program is as small as the mathematics: the ground-element list is the
input's *vertex* list verbatim — so the decoded ground set is literally the
decoded graph's vertex type, and no renaming, transport or cardinality argument
appears anywhere — and the family is the *sanitized* edge list `goodEdges`
with each surviving pair `(a, b)` written as the two-element index list
`[a, b]`.

Sanitizing is obligatory here, as always when a program iterates over edges,
but it is worth noting what goes wrong without it. A junk pair contributes no
adjacency to the decoded graph, yet it would contribute a *set* to the family,
and an out-of-range endpoint names no ground element — so a junk pair with two
out-of-range endpoints would decode to the **empty** set, which nothing hits.
Every instance with junk would become a no-instance while its decoded graph
stayed satisfiable, and the `↔` would fail in the forward direction.
-/

namespace Hardness
namespace Cert

open SimpleGraph

/-! ## The program -/

namespace VcToHittingSetCode

/-- An index pair as the two-element index list of its endpoints. -/
def endsCode : Code (.pair .nat .nat) (.list .nat) :=
  Code.cons .fst (.comp .snd .listSingle)

/-- The family: one set per sanitized edge, namely its two endpoints. -/
def familyCode : Code GraphTy (.list (.list .nat)) :=
  .comp goodEdges (.listMap endsCode)

end VcToHittingSetCode

open VcToHittingSetCode

/-- The Vertex Cover → Hitting Set instance map as a program: hit the
(sanitized) edges by their endpoints, keeping the vertex list and the
threshold. -/
def vcToHittingSetCode : Code GraphTy SetSystemTy :=
  .pair gVertices (.pair familyCode gThreshold)

/-- Three vertices (labels `5, 7, 9` are ignored — ground elements are
positions), the in-range edge `0 — 1` and a junk edge `(2, 7)` that is
sanitized away. The ground-element list passes through unchanged and the
family has one two-element set, for the surviving edge. -/
example : vcToHittingSetCode.eval ([5, 7, 9], ([(0, 1), (2, 7)], 2)) =
    ([5, 7, 9], ([[0, 1]], 2)) := by rfl

/-! ## Decoding the output -/

namespace VcToHittingSetCode

/-- The decoded family, member by member: one endpoint set per sanitized edge.

Stated as a quantifier translation rather than a list equality, and proved by
`Iff.rfl` into the raw concrete lists before any rewriting: rewriting under
`decodeSetSystem` unfolds `Ty.denote` and leaves the goal ill-typed at instance
transparency. -/
theorem forall_mem_family (x : GraphTy.denote) (P : Finset (Fin x.1.length) → Prop) :
    (∀ S ∈ (decodeSetSystem (vcToHittingSetCode.eval x)).family, P S) ↔
      ∀ q ∈ goodEdges.eval x,
        P (Finset.univ.filter fun j : Fin x.1.length ↦ (j : ℕ) ∈ [q.1, q.2]) := by
  have h : (∀ S ∈ (decodeSetSystem (vcToHittingSetCode.eval x)).family, P S) ↔
      ∀ S ∈ ((goodEdges.eval x).map fun q ↦ [q.1, q.2]).map
          (fun ixs ↦ Finset.univ.filter fun j : Fin x.1.length ↦ (j : ℕ) ∈ ixs), P S := Iff.rfl
  rw [h, List.map_map, List.forall_mem_map]
  exact Iff.rfl

/-- Hitting every decoded family set is hitting every sanitized edge. -/
theorem hits_iff (x : GraphTy.denote) (c : Finset (Fin x.1.length)) :
    (∀ i : Fin (decodeSetSystem (vcToHittingSetCode.eval x)).family.length,
        ∃ u ∈ c, u ∈ (decodeSetSystem (vcToHittingSetCode.eval x)).family[i.1]'i.isLt) ↔
      ∀ q ∈ goodEdges.eval x, ∃ u ∈ c, (u : ℕ) = q.1 ∨ (u : ℕ) = q.2 := by
  refine (forall_getElem_iff_forall_mem _ fun S ↦ ∃ u ∈ c, u ∈ S).trans
    ((forall_mem_family x _).trans ?_)
  refine forall_congr' fun q ↦ forall_congr' fun _ ↦ exists_congr fun u ↦ and_congr_right' ?_
  exact (mem_univ_filter_mem_list _ u).trans (by simp)

end VcToHittingSetCode

/-! ## Correctness

`isVertexCover_iff_goodEdges` says a vertex cover of the decoded graph is
exactly a set of positions meeting every sanitized edge, and `hits_iff` says a
hitting set of the decoded family is exactly the same thing; the two conditions
are matched pair by pair. -/

/-- **The bridged reduction**: the program `vcToHittingSetCode` is a correct
VERTEX COVER → HITTING SET reduction on concrete instances. -/
def vcToHittingSetCertified :
    CertifiedReduction Concrete.VERTEX_COVER Concrete.HITTING_SET where
  code := vcToHittingSetCode
  correct x := by
    classical
    change (∃ c : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsVertexCover ↑c ∧ c.card ≤ x.2.2) ↔
      ∃ s : Finset (Fin x.1.length),
        (∀ i : Fin (decodeSetSystem (vcToHittingSetCode.eval x)).family.length,
            ∃ u ∈ s, u ∈ (decodeSetSystem (vcToHittingSetCode.eval x)).family[i.1]'i.isLt) ∧
          s.card ≤ x.2.2
    refine exists_congr fun c ↦ and_congr_left' ?_
    rw [isVertexCover_iff_goodEdges, hits_iff]
    constructor
    · intro hc q hq
      obtain ⟨-, h1, h2, -⟩ := goodEdges_spec x hq
      rcases hc q hq h1 h2 with h | h
      · exact ⟨⟨q.1, h1⟩, h, Or.inl rfl⟩
      · exact ⟨⟨q.2, h2⟩, h, Or.inr rfl⟩
    · intro h q hq h1 h2
      obtain ⟨u, hu, hor⟩ := h q hq
      rcases hor with heq | heq
      · left
        rw [show (⟨q.1, h1⟩ : (decodeGraph x).V) = u from Fin.ext heq.symm]
        exact hu
      · right
        rw [show (⟨q.2, h2⟩ : (decodeGraph x).V) = u from Fin.ext heq.symm]
        exact hu

/-- SAT reduces to HITTING SET, certified, through vertex cover. -/
def satToHittingSetCertified : CertifiedReduction Concrete.SAT Concrete.HITTING_SET :=
  satToVcCertified.comp vcToHittingSetCertified

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.VERTEX_COVER ⟶ᵣ Concrete.HITTING_SET :=
  vcToHittingSetCertified.toReduction

end Cert
end Hardness

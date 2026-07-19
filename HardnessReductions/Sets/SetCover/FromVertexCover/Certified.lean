import Mathlib.Data.Fin.SuccPred
import HardnessReductions.Cert.Bridge
import HardnessReductions.Sets.StarSystem.Code

/-!
# Vertex Cover → Set Cover, certified

The covering reading of the star-system program (`Sets/StarSystem/Code.lean`):
the ground elements are the sanitized edge positions and the family has one
star per vertex position, so "cover every edge of the decoded graph" and "cover
every ground element" are the same condition.

The decoded input graph is `fromRel` over raw index-pair membership, and
`goodEdges` keeps exactly the pairs that `fromRel` turns into adjacencies,
which is what `isVertexCover_iff_goodEdges` records. Correctness is proved
*directly* on the decoded instances; the abstract reduction's
`Finset.univ.toList` machinery (`Sets/SetCover/FromVertexCover.lean`) is
noncomputable and is not transported. Polynomial cost and output-size bounds
are free, from `Code.cost_size_le_polyBound`.
-/

namespace Hardness
namespace Cert

open SimpleGraph StarSystemCode

/-- **The bridged reduction**: the program `starSystemCode` is a correct
VERTEX COVER → SET COVER reduction on concrete instances. -/
def vcToSetCoverCertified :
    CertifiedReduction Concrete.VERTEX_COVER Concrete.SET_COVER where
  code := starSystemCode
  correct x := by
    classical
    have hfl : (decodeSetSystem (starSystemCode.eval x)).family.length = x.1.length :=
      family_length x
    have hUl : (starSystemCode.eval x).1.length = (goodEdges.eval x).length :=
      elements_length x
    change (∃ c : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsVertexCover ↑c ∧ c.card ≤ x.2.2) ↔
      ∃ s : Finset (Fin (decodeSetSystem (starSystemCode.eval x)).family.length),
        (∀ u : Fin (starSystemCode.eval x).1.length,
            ∃ i ∈ s, u ∈ (decodeSetSystem (starSystemCode.eval x)).family[i.1]) ∧
          s.card ≤ x.2.2
    constructor
    · rintro ⟨c, hc, hcard⟩
      rw [isVertexCover_iff_goodEdges] at hc
      refine ⟨c.map (finCongr hfl).symm.toEmbedding, ?_, ?_⟩
      · intro u
        have hu : (u : ℕ) < (goodEdges.eval x).length := hUl ▸ u.isLt
        have hmem : (goodEdges.eval x)[(u : ℕ)] ∈ goodEdges.eval x := List.getElem_mem hu
        obtain ⟨-, h1, h2, -⟩ := goodEdges_spec x hmem
        have hget : (goodEdges.eval x)[(u : ℕ)]? = some (goodEdges.eval x)[(u : ℕ)] :=
          List.getElem?_eq_getElem hu
        rcases hc _ hmem h1 h2 with hin | hin
        · refine ⟨(finCongr hfl).symm ⟨(goodEdges.eval x)[(u : ℕ)].1, h1⟩,
            Finset.mem_map_of_mem _ hin, ?_⟩
          rw [mem_decoded_family]
          exact ⟨(goodEdges.eval x)[(u : ℕ)], hget, Or.inl rfl⟩
        · refine ⟨(finCongr hfl).symm ⟨(goodEdges.eval x)[(u : ℕ)].2, h2⟩,
            Finset.mem_map_of_mem _ hin, ?_⟩
          rw [mem_decoded_family]
          exact ⟨(goodEdges.eval x)[(u : ℕ)], hget, Or.inr rfl⟩
      · rw [Finset.card_map]
        exact hcard
    · rintro ⟨s, hs, hcard⟩
      refine ⟨s.map (finCongr hfl).toEmbedding, ?_, ?_⟩
      · rw [isVertexCover_iff_goodEdges]
        intro q hq h1 h2
        obtain ⟨u0, hu0lt, hu0eq⟩ := List.getElem_of_mem hq
        have hu0 : (goodEdges.eval x)[u0]? = some q := by
          rw [List.getElem?_eq_getElem hu0lt, hu0eq]
        obtain ⟨i, his, hiu⟩ := hs ⟨u0, hUl ▸ hu0lt⟩
        rw [mem_decoded_family] at hiu
        obtain ⟨q', hq', hor⟩ := hiu
        have hqq : q' = q := by
          rw [show ((⟨u0, hUl ▸ hu0lt⟩ : Fin (starSystemCode.eval x).1.length) : ℕ)
            = u0 from rfl, hu0] at hq'
          exact (Option.some_inj.mp hq').symm
        subst hqq
        have hmapmem : (finCongr hfl) i ∈ s.map (finCongr hfl).toEmbedding :=
          Finset.mem_map_of_mem _ his
        rcases hor with h | h
        · left
          have heq : (⟨q'.1, h1⟩ : (decodeGraph x).V) = (finCongr hfl) i := Fin.ext h
          rw [heq]
          exact hmapmem
        · right
          have heq : (⟨q'.2, h2⟩ : (decodeGraph x).V) = (finCongr hfl) i := Fin.ext h
          rw [heq]
          exact hmapmem
      · rw [Finset.card_map]
        exact hcard

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.VERTEX_COVER ⟶ᵣ Concrete.SET_COVER :=
  vcToSetCoverCertified.toReduction

end Cert
end Hardness

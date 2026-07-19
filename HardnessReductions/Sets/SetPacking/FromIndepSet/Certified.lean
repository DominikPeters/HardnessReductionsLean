import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Clique.FromIndepSet.Certified
import HardnessReductions.Graph.Clique.FromSat.Adequacy
import HardnessReductions.Sets.StarSystem.Code

/-!
# Independent Set → Set Packing, certified

The packing reading of the star-system program (`Sets/StarSystem/Code.lean`).
There is no new program here: `starSystemCode` is the very same code that
certifies VERTEX COVER → SET COVER, and only the question asked of its output
changes — the situation of `complementCode`, which certifies both
complementation reductions.

The bridge is `exists_mem_both_iff`: two *distinct* vertex positions share a
star element exactly when they are adjacent in the decoded graph. Forward, a
shared element is a sanitized edge incident to both, and an edge incident to
two distinct positions is the edge joining them; backward, an adjacency is a
sanitized edge, which occupies some ground position lying in both stars.
Disjointness of the two stars is therefore non-adjacency, and a packing is an
independent set.

Sanitizing carries the same weight as everywhere else: a junk pair contributes
no adjacency to the decoded graph, but it would contribute a ground element to
the stars of its endpoints and so could make two non-adjacent positions'
stars meet — the `↔` would fail in the forward direction.
-/

namespace Hardness
namespace Cert

open SimpleGraph StarSystemCode

namespace StarSystemCode

/-- Two distinct vertex positions share a star element exactly when they are
adjacent in the decoded graph. -/
theorem exists_mem_both_iff (x : GraphTy.denote)
    (i j : Fin (decodeSetSystem (starSystemCode.eval x)).family.length) (hij : i ≠ j) :
    (∃ u : Fin (starSystemCode.eval x).1.length,
        u ∈ (decodeSetSystem (starSystemCode.eval x)).family[i.1]'i.isLt ∧
        u ∈ (decodeSetSystem (starSystemCode.eval x)).family[j.1]'j.isLt) ↔
      (decodeGraph x).G.Adj (finCongr (family_length x) i) (finCongr (family_length x) j) := by
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have hin : i.1 < x.1.length := family_length x ▸ i.isLt
  have hjn : j.1 < x.1.length := family_length x ▸ j.isLt
  have hadj : (decodeGraph x).G.Adj (finCongr (family_length x) i)
        (finCongr (family_length x) j) ↔
      ((i.1, j.1) ∈ x.2.1 ∨ (j.1, i.1) ∈ x.2.1) := by
    rw [decodeGraph_adj]
    exact and_iff_right fun h ↦ hne (congrArg (fun v : Fin x.1.length ↦ v.val) h)
  rw [hadj]
  constructor
  · rintro ⟨u, hu1, hu2⟩
    rw [mem_decoded_family x i.1 i.isLt u] at hu1
    rw [mem_decoded_family x j.1 j.isLt u] at hu2
    obtain ⟨q, hq, hor1⟩ := hu1
    obtain ⟨q', hq', hor2⟩ := hu2
    obtain rfl : q' = q := Option.some_inj.mp (hq'.symm.trans hq)
    obtain ⟨hmem, -, -, hqne⟩ :=
      goodEdges_spec x (List.mem_of_getElem? (l := goodEdges.eval x) hq)
    rcases hor1 with h1 | h1 <;> rcases hor2 with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · exact Or.inl (by rw [← h1, ← h2]; exact hmem)
    · exact Or.inr (by rw [← h1, ← h2]; exact hmem)
    · exact absurd (h1.symm.trans h2) hne
  · intro hor
    have hgood : ∃ q ∈ goodEdges.eval x, (q.1 = i.1 ∧ q.2 = j.1) ∨ (q.1 = j.1 ∧ q.2 = i.1) := by
      rcases hor with h | h
      · exact ⟨(i.1, j.1), (mem_goodEdges_eval x _ _).mpr ⟨h, hin, hjn, hne⟩,
          Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(j.1, i.1), (mem_goodEdges_eval x _ _).mpr ⟨h, hjn, hin, hne.symm⟩,
          Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨q, hq, hcases⟩ := hgood
    obtain ⟨u0, hu0lt, hu0eq⟩ := List.getElem_of_mem hq
    have hget : (goodEdges.eval x)[u0]? = some q := by
      rw [List.getElem?_eq_getElem hu0lt, hu0eq]
    refine ⟨⟨u0, elements_length x ▸ hu0lt⟩, ?_, ?_⟩
    · rw [mem_decoded_family x i.1 i.isLt]
      rcases hcases with ⟨ha, -⟩ | ⟨-, hb⟩
      · exact ⟨q, hget, Or.inl ha⟩
      · exact ⟨q, hget, Or.inr hb⟩
    · rw [mem_decoded_family x j.1 j.isLt]
      rcases hcases with ⟨-, hb⟩ | ⟨ha, -⟩
      · exact ⟨q, hget, Or.inr hb⟩
      · exact ⟨q, hget, Or.inl ha⟩

/-- Two distinct vertex positions have disjoint stars exactly when they are
non-adjacent — the concrete counterpart of `disjoint_vertexStar_iff`. -/
theorem disjoint_family_iff (x : GraphTy.denote)
    (i j : Fin (decodeSetSystem (starSystemCode.eval x)).family.length) (hij : i ≠ j) :
    Disjoint ((decodeSetSystem (starSystemCode.eval x)).family[i.1]'i.isLt)
        ((decodeSetSystem (starSystemCode.eval x)).family[j.1]'j.isLt) ↔
      ¬ (decodeGraph x).G.Adj (finCongr (family_length x) i)
        (finCongr (family_length x) j) := by
  constructor
  · intro hd hadj
    obtain ⟨u, h1, h2⟩ := (exists_mem_both_iff x i j hij).mpr hadj
    exact Finset.disjoint_left.mp hd h1 h2
  · intro hadj
    exact Finset.disjoint_left.mpr fun {u} h1 h2 ↦
      hadj ((exists_mem_both_iff x i j hij).mp ⟨u, h1, h2⟩)

end StarSystemCode

/-- **The bridged reduction**: the program `starSystemCode` is a correct
INDEPENDENT SET → SET PACKING reduction on concrete instances. Polynomial cost
and output-size bounds come from the generic theorem. -/
def isToSetPackingCertified :
    CertifiedReduction Concrete.INDEPENDENT_SET Concrete.SET_PACKING where
  code := starSystemCode
  correct x := by
    classical
    have hfl : (decodeSetSystem (starSystemCode.eval x)).family.length = x.1.length :=
      family_length x
    change (∃ s : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsIndepSet ↑s ∧ x.2.2 ≤ s.card) ↔
      ∃ t : Finset (Fin (decodeSetSystem (starSystemCode.eval x)).family.length),
        (∀ i ∈ t, ∀ j ∈ t, i ≠ j →
            Disjoint ((decodeSetSystem (starSystemCode.eval x)).family[i.1]'i.isLt)
              ((decodeSetSystem (starSystemCode.eval x)).family[j.1]'j.isLt)) ∧
          x.2.2 ≤ t.card
    constructor
    · rintro ⟨s, hs, hcard⟩
      refine ⟨s.map (finCongr hfl).symm.toEmbedding, ?_, ?_⟩
      · intro i hi j hj hij
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
        have hab : a ≠ b := fun h ↦ hij (congrArg _ h)
        rw [disjoint_family_iff x _ _ hij]
        change ¬ (decodeGraph x).G.Adj (finCongr hfl ((finCongr hfl).symm a))
          (finCongr hfl ((finCongr hfl).symm b))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
      · rw [Finset.card_map]
        exact hcard
    · rintro ⟨t, ht, hcard⟩
      refine ⟨t.map (finCongr hfl).toEmbedding, ?_, ?_⟩
      · intro a ha b hb hab
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
        have hij : i ≠ j := fun h ↦ hab (congrArg _ h)
        exact (disjoint_family_iff x i j hij).mp (ht i hi j hj hij)
      · rw [Finset.card_map]
        exact hcard

/-- CLIQUE reduces to SET PACKING, certified, through complementation. Unfolded,
this composite is Karp's original reduction: the ground elements are the
non-edges of the input graph. -/
def cliqueToSetPackingCertified :
    CertifiedReduction Concrete.CLIQUE Concrete.SET_PACKING :=
  cliqueToIsCertified.comp isToSetPackingCertified

/-- SAT reduces to SET PACKING, certified, through the occurrence graph. -/
def satToSetPackingCertified : CertifiedReduction Concrete.SAT Concrete.SET_PACKING :=
  satToCliqueCertified.comp cliqueToSetPackingCertified

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.INDEPENDENT_SET ⟶ᵣ Concrete.SET_PACKING :=
  isToSetPackingCertified.toReduction

/-- Sanity check, from CLIQUE. -/
example : Concrete.CLIQUE ⟶ᵣ Concrete.SET_PACKING :=
  cliqueToSetPackingCertified.toReduction

end Cert
end Hardness

import Mathlib.Algebra.BigOperators.Fin
import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Clique.FromSat
import HardnessReductions.Graph.Clique.FromSat.Code

/-!
# Adequacy of the SAT → Clique program

The certified reduction `Concrete.SAT ⟶ Concrete.CLIQUE`: the program
`satToCliqueCode` is a correct reduction with respect to the decoded semantics.
The proof transfers the abstract theorem `satisfiable_iff_exists_clique` across
the bijection between literal occurrences `CNF.Occ φ` and positions of the
occurrence list the program produces (`finSigmaFinEquiv`).
-/

namespace Hardness
namespace Cert

open SatCliqueCode

/-! ## Spec lemmas: the program's evaluation as plain list operations -/

/-- The occurrence list produced by `occs`: the literals of each clause tagged
with the clause index, in clause-by-clause order. -/
def occsList (x : SatTy.denote) : List OccTy.denote :=
  (x.zipIdx.map fun p ↦ p.1.map fun l ↦ (p.2, l)).flatten

theorem occs_eval (x : SatTy.denote) : occs.eval x = occsList x := rfl

/-- This reduction needs no more of an occurrence than its clause index and
its literal, so its list is the shared enumeration (`occPosList`) with the
position data dropped. Stated as an equation rather than taken as the
definition, because the definition above is what the program computes *on the
nose*, and several proofs below rely on that. Everything this file needs about
the occurrence list is inherited through this one equation. -/
theorem occsList_eq_map (x : SatTy.denote) :
    occsList x = (occPosList x).map fun q ↦ (q.1.1, q.2.2) := by
  rw [occsList, occPosList, occPosBlocks, List.map_flatten, List.map_map]
  refine congrArg List.flatten (List.map_congr_left fun p _ ↦ ?_)
  simp only [Function.comp_def, List.map_map]
  conv_lhs => rw [← List.zipIdx_map_fst 0 p.1]
  rw [List.map_map]
  rfl

theorem edges_eval (l : List OccTy.denote) :
    edges.eval l =
      (((Code.cross (σ := EOccTy) (τ := EOccTy)).eval (l.zipIdx, l.zipIdx)).filter
        fun q ↦ adjacent.eval q).map fun q ↦ (q.1.2, q.2.2) := rfl

theorem satToCliqueCode_eval (x : SatTy.denote) :
    satToCliqueCode.eval x =
      ((occsList x).map fun _ ↦ 0, (edges.eval (occsList x), x.length)) := rfl

/-! ## Membership characterizations -/

/-- The adjacency test, decoded to a proposition: different clause indices and
non-conflicting literals. -/
theorem adjacent_eval_true (p q : EOccTy.denote) :
    adjacent.eval (p, q) = true ↔
      p.1.1 ≠ q.1.1 ∧ ¬(p.1.2.1 = q.1.2.1 ∧ p.1.2.2 ≠ q.1.2.2) := by
  have h : adjacent.eval (p, q) =
      ((!decide (p.1.1 = q.1.1)) &&
        !(decide (p.1.2.1 = q.1.2.1) && Code.boolNe.eval (p.1.2.2, q.1.2.2))) := rfl
  rw [h]
  rcases Bool.eq_false_or_eq_true (Code.boolNe.eval (p.1.2.2, q.1.2.2)) with hb | hb <;>
    · have hbiff := boolNe_eval_true p.1.2.2 q.1.2.2
      rw [hb] at hbiff ⊢
      simp [← hbiff]

/-- Membership in the produced edge list: `(a, b)` is an edge iff positions
`a` and `b` of the occurrence list hold occurrences of distinct clauses whose
literals do not conflict. -/
theorem mem_edges_eval {l : List OccTy.denote} {a b : ℕ} :
    (a, b) ∈ edges.eval l ↔
      ∃ o₁ o₂ : OccTy.denote, l[a]? = some o₁ ∧ l[b]? = some o₂ ∧
        o₁.1 ≠ o₂.1 ∧ ¬(o₁.2.1 = o₂.2.1 ∧ o₁.2.2 ≠ o₂.2.2) := by
  rw [edges_eval, List.mem_map]
  constructor
  · rintro ⟨q, hq, heq⟩
    rw [List.mem_filter] at hq
    obtain ⟨hmem, hadj⟩ := hq
    rw [mem_cross_eval] at hmem
    obtain ⟨h₁, h₂⟩ := hmem
    rw [List.mem_zipIdx_iff_getElem?] at h₁ h₂
    have ha : q.1.2 = a := congrArg Prod.fst heq
    have hb : q.2.2 = b := congrArg Prod.snd heq
    have hadj' := (adjacent_eval_true q.1 q.2).mp hadj
    exact ⟨q.1.1, q.2.1, ha ▸ h₁, hb ▸ h₂, hadj'⟩
  · rintro ⟨o₁, o₂, h₁, h₂, hcond⟩
    refine ⟨((o₁, a), (o₂, b)), ?_, rfl⟩
    rw [List.mem_filter, mem_cross_eval]
    refine ⟨⟨?_, ?_⟩, (adjacent_eval_true (o₁, a) (o₂, b)).mpr hcond⟩
    · rw [List.mem_zipIdx_iff_getElem?]; exact h₁
    · rw [List.mem_zipIdx_iff_getElem?]; exact h₂

/-! ## The occurrence list, block by block -/

theorem length_occsList (x : SatTy.denote) :
    (occsList x).length = (x.map List.length).sum := by
  rw [occsList_eq_map, List.length_map, length_occPosList]

theorem length_decodeSat_φ (x : SatTy.denote) :
    (decodeSat x).φ.length = x.length := by
  simp [decodeSat]

/-- **The key indexing lemma**: position `finSigmaFinEquiv o` of the occurrence
list holds the clause index and literal of the occurrence `o`. Inherited from
the shared enumeration, which carries strictly more data. -/
theorem occsList_getElem?_finSigma (x : SatTy.denote) (o : CNF.Occ (decodeSat x).φ) :
    (occsList x)[(finSigmaFinEquiv o : ℕ)]? =
      some (o.1.val, (((decodeSat x).φ.occLit o).var,
        ((decodeSat x).φ.occLit o).polarity)) := by
  have hkey := occPosList_getElem?_finSigma x o
  rw [occsList_eq_map, List.getElem?_map]
  exact congrArg (Option.map fun q ↦ (q.1.1, q.2.2)) hkey

/-- The number of occurrences equals the number of vertices of the produced
graph, in the exact `Finset.sum` shape of `finSigmaFinEquiv`'s target. -/
theorem sum_clauseLengths (x : SatTy.denote) :
    (∑ i : Fin (decodeSat x).φ.length, ((decodeSat x).φ[i.1]'i.isLt).length)
      = ((occsList x).map fun _ ↦ (0 : ℕ)).length := by
  have hn : (decodeSat x).φ.length ≤ (x.map List.length).length := by
    simp [length_decodeSat_φ]
  have h := sum_take_eq_sum_fin ((decodeSat x).φ.length) (x.map List.length) hn
  rw [List.take_of_length_le (by simp [length_decodeSat_φ])] at h
  rw [List.length_map, length_occsList, h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [decodeSat]

/-- Adjacency in the abstract occurrence graph matches adjacency in the decoded
output graph, along any bijection that realizes `finSigmaFinEquiv` on indices. -/
theorem satCliqueGraph_adj_iff_fromRel {x : SatTy.denote} {M : ℕ}
    (E : CNF.Occ (decodeSat x).φ ≃ Fin M)
    (hval : ∀ o : CNF.Occ (decodeSat x).φ, ((E o : Fin M) : ℕ) = (finSigmaFinEquiv o : ℕ))
    (o₁ o₂ : CNF.Occ (decodeSat x).φ) :
    (satCliqueGraph (decodeSat x).φ).Adj o₁ o₂ ↔
      (SimpleGraph.fromRel fun a b : Fin M ↦
        (a.val, b.val) ∈ edges.eval (occsList x)).Adj (E o₁) (E o₂) := by
  have h₁ := occsList_getElem?_finSigma x o₁
  have h₂ := occsList_getElem?_finSigma x o₂
  simp only [SimpleGraph.fromRel_adj, hval]
  constructor
  · rintro ⟨hne, hnc⟩
    refine ⟨fun h ↦ hne (congrArg Sigma.fst (E.injective h)), Or.inl ?_⟩
    rw [mem_edges_eval]
    exact ⟨_, _, h₁, h₂, fun h ↦ hne (Fin.val_injective h), hnc⟩
  · rintro ⟨-, hor⟩
    rcases hor with hmem | hmem <;> rw [mem_edges_eval] at hmem
    · obtain ⟨p₁, p₂, hp₁, hp₂, hcne, hncf⟩ := hmem
      have e₁ := Option.some_injective _ (hp₁.symm.trans h₁)
      have e₂ := Option.some_injective _ (hp₂.symm.trans h₂)
      subst e₁ e₂
      exact ⟨fun h ↦ hcne (congrArg Fin.val h), hncf⟩
    · obtain ⟨p₁, p₂, hp₁, hp₂, hcne, hncf⟩ := hmem
      have e₁ := Option.some_injective _ (hp₁.symm.trans h₂)
      have e₂ := Option.some_injective _ (hp₂.symm.trans h₁)
      subst e₁ e₂
      exact ⟨fun h ↦ hcne (congrArg Fin.val h.symm),
        fun hc ↦ hncf ⟨hc.1.symm, hc.2.symm⟩⟩

/-! ## The certified reduction -/

/-- **The bridged reduction**: the program `satToCliqueCode` is a correct
SAT → CLIQUE reduction on concrete instances. Its polynomial cost and size
bounds come from the generic theorem; its correctness reuses the abstract
lemma `satisfiable_iff_exists_clique`, transferred across the occurrence
bijection `finSigmaFinEquiv`. -/
def satToCliqueCertified : CertifiedReduction Concrete.SAT Concrete.CLIQUE where
  code := satToCliqueCode
  correct := by
    intro x
    have habs := satisfiable_iff_exists_clique (decodeSat x).φ
    rw [length_decodeSat_φ] at habs
    have htrans := exists_clique_iff_of_equiv
      (finSigmaFinEquiv.trans (finCongr (sum_clauseLengths x)))
      (satCliqueGraph_adj_iff_fromRel _ fun o ↦ rfl) x.length
    exact habs.trans htrans

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.SAT ⟶ᵣ Concrete.CLIQUE :=
  satToCliqueCertified.toReduction

end Cert
end Hardness

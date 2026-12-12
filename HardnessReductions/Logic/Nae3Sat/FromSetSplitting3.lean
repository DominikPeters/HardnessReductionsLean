import HardnessReductions.Logic.Nae3Sat
import HardnessReductions.Sets.SetSplitting.Uniform3

/-!
# SET SPLITTING on 3-sets → NOT-ALL-EQUAL 3SAT

Read each set as one all-positive clause. Enumerate the ground set once
without repetition and retain the members of the set, so the clause width
is its cardinality. A set of any other size is rejected by the target's
width restriction, even when it admits a splitting. The enumeration is a
parameter: the certificate uses positions in the ground-element list.
-/

namespace Hardness

variable {U : Type*} [DecidableEq U]

/-- The positive literals of the elements of a set, in enumeration order. -/
def positiveSplittingClause (us : List U) (S : Finset U) : Clause U :=
  (us.filter fun u ↦ decide (u ∈ S)).map fun u ↦ ⟨u, true⟩

/-- Each member contributes exactly one literal. -/
theorem length_positiveSplittingClause (us : List U) (hn : us.Nodup) (hu : ∀ u, u ∈ us)
    (S : Finset U) : (positiveSplittingClause us S).length = S.card := by
  have h : (us.filter fun u ↦ decide (u ∈ S)).toFinset = S := by
    ext u
    simp [hu]
  rw [positiveSplittingClause, List.length_map, ← List.toFinset_card_of_nodup (hn.filter _), h]

/-- A positive clause is not-all-equal exactly when both colours occur. -/
theorem nae_positiveSplittingClause_iff (us : List U) (hu : ∀ u, u ∈ us)
    (S : Finset U) (f : U → Bool) :
    Clause.Nae f (positiveSplittingClause us S) ↔
      (∃ u ∈ S, f u = true) ∧ ∃ u ∈ S, f u = false := by
  simp [Clause.Nae, positiveSplittingClause, Literal.Holds, hu]

/-- The width test reflects three-uniformity, while the assignment is
literally the splitting. The two equivalences hold independently. -/
theorem splitting3_iff_nae3 (us : List U) (hn : us.Nodup) (hu : ∀ u, u ∈ us)
    (F : List (Finset U)) :
    ((∀ S ∈ F, S.card = 3) ∧
      ∃ f : U → Bool, ∀ i : Fin F.length,
        (∃ u ∈ F[i.1]'i.isLt, f u = true) ∧ ∃ u ∈ F[i.1]'i.isLt, f u = false) ↔
      (∀ c ∈ F.map (positiveSplittingClause us), c.length = 3) ∧
        CNF.NaeSatisfiable (F.map (positiveSplittingClause us)) := by
  refine and_congr ?_ (exists_congr fun f ↦ ?_)
  · simp only [List.forall_mem_map, length_positiveSplittingClause us hn hu]
  · simp only [CNF.NaeSat, List.forall_mem_map, nae_positiveSplittingClause_iff us hu]
    exact forall_getElem_iff_forall_mem F fun S ↦
      (∃ u ∈ S, f u = true) ∧ ∃ u ∈ S, f u = false

/-- SET SPLITTING on 3-sets reduces to NAE3SAT by reading sets as clauses. -/
noncomputable def setSplitting3ToNae3Sat : SET_SPLITTING3 ⟶ᵣ NAE_SAT3 where
  map x :=
    { V := x.U
      φ := x.family.map (positiveSplittingClause Finset.univ.toList) }
  correct x :=
    splitting3_iff_nae3 _ (Finset.nodup_toList Finset.univ)
      (fun u ↦ Finset.mem_toList.mpr (Finset.mem_univ u)) x.family

end Hardness

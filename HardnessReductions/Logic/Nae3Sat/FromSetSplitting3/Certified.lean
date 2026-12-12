import HardnessReductions.Logic.Nae3Sat.FromSetSplitting3
import HardnessReductions.Logic.Sat.Encoding
import HardnessReductions.Sets.Encoding

/-!
# SET SPLITTING on 3-sets → NOT-ALL-EQUAL 3SAT, certified

For each raw row, test the positions of the element list for membership in
that row. In particular, repeated indices contribute just one literal and
out-of-range indices none, exactly as in `decodeSetSystem`. The program sees
neither the element labels nor the threshold. Its cost and output size are
polynomial by `Code.cost_size_le_polyBound`.
-/

namespace Hardness
namespace Cert

namespace SplittingClausesCode

/-- A position occurs in the row if the equal entries form a nonempty list. -/
def occurs : Code (.pair (.list .nat) .nat) .bool :=
  .comp (Code.isNil (.comp Code.swap (Code.filterEnv .natEq))) .boolNot

theorem occurs_eval_true (row : List ℕ) (i : ℕ) :
    occurs.eval (row, i) = true ↔ i ∈ row := by
  have h : occurs.eval (row, i) =
      !((Code.isNil (Code.filterEnv .natEq)).eval (i, row)) := rfl
  rw [h, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isNil_eval_true, filterEnv_eval]
  simp [Code.eval, List.filter_eq_nil_iff]

/-- Read a row as a clause, given the list of available positions. -/
def readRow : Code (.pair (.list .nat) (.list .nat)) ClauseTy :=
  .comp Code.swap (Code.filterMapEnv occurs (.pair .snd (.const .bool true)))

end SplittingClausesCode

open SplittingClausesCode

/-- One positive clause for each decoded set, including sets of the wrong size. -/
def positiveSplittingClausesCode : Code SetSystemTy SatTy :=
  .comp (.pair (.comp .fst Code.indices) (.comp .snd .fst)) (.listMapEnv readRow)

/-- The first row denotes a 3-set despite its five entries. The second has
three entries but denotes a 2-set, which NAE3SAT rejects by width. -/
example : positiveSplittingClausesCode.eval ([7, 7, 7], ([[2, 0, 2, 9, 1], [0, 0, 2]], 37)) =
    [[(0, true), (1, true), (2, true)], [(0, true), (2, true)]] := by rfl

example : positiveSplittingClausesCode.eval ([], ([[], [1]], 0)) = [[], []] := by rfl

namespace SplittingClausesCode

/-- The row reader agrees with the abstract clause after labelling positions
by their natural-number values. -/
theorem readRow_eval (n : ℕ) (row : List ℕ) :
    (readRow.eval (List.range n, row)).map litOf =
      (positiveSplittingClause (List.finRange n)
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ row)).map
          (Literal.relabel Fin.val) := by
  have h : readRow.eval (List.range n, row) =
      (Code.filterMapEnv occurs (.pair .snd (.const .bool true))).eval
        (row, List.range n) := rfl
  rw [h, filterMapEnv_eval, ← List.map_coe_finRange_eq_range, List.filter_map,
    positiveSplittingClause, List.map_map, List.map_map, List.map_map]
  refine congrArg (List.map _) (List.filter_congr fun i _ ↦ ?_)
  exact Bool.eq_iff_iff.mpr ((occurs_eval_true row i.1).trans
    ((mem_univ_filter_mem_list row i).symm.trans decide_eq_true_iff.symm))

/-- The program reads the decoded sets as clauses, up to injective labelling. -/
theorem decode_positiveSplittingClausesCode (x : SetSystemTy.denote) :
    decodeCNF (positiveSplittingClausesCode.eval x) =
      CNF.relabel
        Fin.val
        ((decodeSetSystem x).family.map (positiveSplittingClause (List.finRange x.1.length))) := by
  have h : positiveSplittingClausesCode.eval x =
      x.2.1.map fun row ↦ readRow.eval ((Code.indices (τ := .nat)).eval x.1, row) := rfl
  rw [decodeCNF, h, indices_eval, CNF.relabel]
  simp only [decodeSetSystem, List.map_map]
  exact List.map_congr_left fun row _ ↦ readRow_eval _ row

end SplittingClausesCode

/-- The certified reduction from SET SPLITTING on 3-sets to NAE3SAT. -/
def setSplitting3ToNae3SatCertified :
    CertifiedReduction Concrete.SET_SPLITTING3 Concrete.NAE_SAT3 where
  code := positiveSplittingClausesCode
  correct x := by
    have h := splitting3_iff_nae3 (List.finRange x.1.length) (List.nodup_finRange _)
      List.mem_finRange (decodeSetSystem x).family
    have hr : Concrete.NAE_SAT3 (positiveSplittingClausesCode.eval x) ↔
        (∀ c ∈ decodeCNF (positiveSplittingClausesCode.eval x), c.length = 3) ∧
          (decodeCNF (positiveSplittingClausesCode.eval x)).NaeSatisfiable := Iff.rfl
    rw [hr, decode_positiveSplittingClausesCode, CNF.forall_length_relabel (P := (· = 3)),
      CNF.naeSatisfiable_relabel Fin.val_injective]
    exact h

example : Concrete.SET_SPLITTING3 ⟶ᵣ Concrete.NAE_SAT3 :=
  setSplitting3ToNae3SatCertified.toReduction

end Cert
end Hardness

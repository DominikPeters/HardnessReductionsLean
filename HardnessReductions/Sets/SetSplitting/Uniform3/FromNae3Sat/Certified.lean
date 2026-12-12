import HardnessReductions.Sets.SetSplitting.Uniform3.FromAtMostThree.Adequacy
import HardnessReductions.Sets.SetSplitting.FromNae3Sat.Adequacy
import HardnessReductions.Sets.SetSplitting.Uniform3.FromNae3Sat

/-!
# The certified literal system has rank at most three

The existing program already computes the desired map. Its ground-set
bijection also transfers the cardinality bound, even when literal positions
are repeated in the emitted lists.
-/

namespace Hardness.Cert

open SplitSystemCode

/-- The bound on the literal system, transported to the decoded program
output along the same bijection that transfers the splitting. -/
theorem splitSystemCode_isAtMostThree (x : SatTy.denote)
    (hw : ∀ c ∈ decodeCNF x, c.length ≤ 3) :
    (decodeSetSystem (splitSystemCode.eval x)).forgetThreshold.IsAtMostThree :=
  (forall_family_card_iff_of_equiv (litEquiv x) (family_length_eq x)
    (fun i hi u ↦ mem_family_iff x i hi _ u) (· ≤ 3)).mp
      (splittingFamily_card_le_three _ _ hw)

/-- The width test keeps the whole formula if every clause has length three,
otherwise it returns the fixed formula consisting of the empty clause. -/
theorem nae3SatToSetSplittingCertified_isAtMostThree (x : SatTy.denote) :
    (decodeSetSystem
      (nae3SatToSetSplittingCertified.code.eval x)).forgetThreshold.IsAtMostThree := by
  apply splitSystemCode_isAtMostThree (nae3ToNaeSatCertified.code.eval x)
  have he : nae3ToNaeSatCertified.code.eval x =
      if width3Test.eval x = true then x else [[]] := rfl
  rw [he]
  split
  · rename_i hw
    exact fun c hc ↦ ((width3Test_eval_true x).mp hw c hc).le
  · simp [decodeCNF]

/-- NAE3SAT reduces to the restriction to sets of size at most three, with
the very same program as for unrestricted SET SPLITTING. -/
def nae3SatToSetSplittingLe3Certified :
    CertifiedReduction Concrete.NAE_SAT3 Concrete.SET_SPLITTING_LE3 where
  code := nae3SatToSetSplittingCertified.code
  correct x :=
    (nae3SatToSetSplittingCertified.correct x).trans
      (and_iff_right (nae3SatToSetSplittingCertified_isAtMostThree x)).symm

/-- The clause `(x, x, ¬x)` has the right width but only two distinct
literals. Its decoded set is a pair, just like the two slot sets. -/
example : (decodeSetSystem (nae3SatToSetSplittingLe3Certified.code.eval
    [[(7, true), (7, true), (7, false)]])).family.map Finset.card = [2, 2, 2] := by rfl

/-- The clause `(x, ¬x)` has the same literal set but the wrong width:
the test replaces the formula by the empty clause. -/
example : (decodeSetSystem (nae3SatToSetSplittingLe3Certified.code.eval
    [[(7, true), (7, false)]])).family.map Finset.card = [2, 0] := by rfl

/-- The composite certificate from width-three NAE formulas to three-uniform
set splitting. -/
def nae3SatToSetSplitting3Certified :
    CertifiedReduction Concrete.NAE_SAT3 Concrete.SET_SPLITTING3 :=
  nae3SatToSetSplittingLe3Certified.comp setSplittingLe3ToSetSplitting3Certified

end Hardness.Cert

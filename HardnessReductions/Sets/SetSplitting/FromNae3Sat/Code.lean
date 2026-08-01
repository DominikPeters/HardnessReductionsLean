import HardnessReductions.Logic.Sat.Encoding
import HardnessReductions.Sets.Encoding

/-!
# NAE3SAT → SET SPLITTING as a certified program

The literal set system of `Sets/SetSplitting/FromNae3Sat.lean`, expressed as a
`Code` program over concrete instances. By the generic theorem
(`Code.cost_size_le_polyBound`) it is polynomial-cost and polynomial-size with
no further proof.

*The ground set.* Variables are named by their slot in the deduplicated
variable list `vsOf`, padded with the dummy slot (`slotList`); the ground
elements are the two literals of each slot, emitted as two entries per slot so
that literal `(slot, b)` sits at position `2 * slot` for `b = true` and
`2 * slot + 1` for `b = false`. That is the row-major layout
`(Numbering.fin _).prod Numbering.boolRev`, which is what `Adequacy.lean`
reads it off as — the labels themselves are ignored, only their number matters.

*The family.* One pair `[2 * i, 2 * i + 1]` per slot, then one set per clause,
each literal replaced by its position. Both blocks are emitted in the order the
mathematical layer lists them, so matching the two amounts to a case split on
which block an index falls in.

*The width restriction.* The gadget is width-blind, so the catalog entry's
restriction is discharged separately: `width3Test` decides it and
`nae3ToNaeSatCertified` sends offenders to the empty clause, exactly as
`sat3ToSatCertified` does for 3SAT.
-/

namespace Hardness
namespace Cert

namespace SplitSystemCode

/-! ### The slots and the ground elements -/

/-- The variable list, padded with the dummy slot: one slot per entry, in the
order `varSlot` numbers them. -/
def slotsCode : Code SatTy (.list .nat) :=
  Code.append varsCode (.const (.list .nat) [0])

/-- The padded slot list. -/
def slotList (x : SatTy.denote) : List ℕ := vsOf x ++ [0]

theorem slotsCode_eval (x : SatTy.denote) : slotsCode.eval x = slotList x := by
  have h : slotsCode.eval x = varsCode.eval x ++ [0] := rfl
  rw [h, varsCode_eval]
  rfl

theorem length_slotList (x : SatTy.denote) : (slotList x).length = (vsOf x).length + 1 := by
  simp [slotList]

/-- The ground elements: two per slot, so that slot `i` owns positions `2 * i`
and `2 * i + 1`. The labels are ignored under the decoding; only the length
matters. -/
def elemsCode : Code SatTy (.list .nat) :=
  .comp slotsCode (.comp (.listMap (Code.append .listSingle .listSingle)) .listJoin)

/-- The ground-element list. -/
def elemList (x : SatTy.denote) : List ℕ := ((slotList x).map fun v ↦ [v, v]).flatten

theorem elemsCode_eval (x : SatTy.denote) : elemsCode.eval x = elemList x := by
  have h : elemsCode.eval x = ((slotsCode.eval x).map fun v ↦ [v, v]).flatten := rfl
  rw [h, slotsCode_eval]
  rfl

theorem length_elemList (x : SatTy.denote) :
    (elemList x).length = (slotList x).length * 2 := by
  rw [elemList, List.length_flatten, List.map_map]
  induction slotList x with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply,
      List.length_nil]
    omega

/-! ### The two blocks of the family -/

/-- The complementary pair of an enumerated slot `(label, i)`:
`[2 * i, 2 * i + 1]`. -/
def pairEntry : Code (.pair .nat .nat) (.list .nat) :=
  Code.cons (Code.mul (.const .nat 2) .snd)
    (.comp (Code.add (Code.mul (.const .nat 2) .snd) (.const .nat 1)) .listSingle)

/-- The pair block: one complementary pair per slot. -/
def pairsCode : Code SatTy (.list (.list .nat)) :=
  .comp slotsCode (.comp .listEnum (.listMap pairEntry))

/-- The pair block, as a list. -/
def pairList (x : SatTy.denote) : List (List ℕ) :=
  (slotList x).zipIdx.map fun q ↦ [2 * q.2, 2 * q.2 + 1]

theorem pairsCode_eval (x : SatTy.denote) : pairsCode.eval x = pairList x := by
  have h : pairsCode.eval x = (slotsCode.eval x).zipIdx.map fun q ↦ [2 * q.2, 2 * q.2 + 1] :=
    rfl
  rw [h, slotsCode_eval]
  rfl

/-- The position of a concrete literal `(label, polarity)`, against a variable
list in the environment. -/
def litPosCode : Code (.pair (.list .nat) LitTy) .nat :=
  Code.add (Code.mul (.const .nat 2) (.comp (.pair .fst (.comp .snd .fst)) slotOfCode))
    (.branch (.comp .snd .snd) (.const .nat 0) (.const .nat 1))

/-- The position a concrete literal occupies: twice its variable's slot, plus
one when the literal is negative. -/
def litPosOf (vs : List ℕ) (p : LitTy.denote) : ℕ :=
  2 * (varSlot vs p.1).1 + (if p.2 = true then 0 else 1)

theorem litPosCode_eval (vs : List ℕ) (p : LitTy.denote) :
    litPosCode.eval (vs, p) = litPosOf vs p := by
  have h : litPosCode.eval (vs, p)
      = 2 * slotOfCode.eval (vs, p.1) + (if p.2 = true then 0 else 1) := rfl
  rw [h, slotOfCode_eval]
  rfl

/-- The clause block: one set per clause, each literal replaced by its
position. -/
def clausesCode : Code SatTy (.list (.list .nat)) :=
  .comp (.pair varsCode .id) (.listMapEnv (.listMapEnv litPosCode))

/-- The clause block, as a list. -/
def clauseList (x : SatTy.denote) : List (List ℕ) :=
  x.map fun c ↦ c.map (litPosOf (vsOf x))

theorem clausesCode_eval (x : SatTy.denote) : clausesCode.eval x = clauseList x := by
  have h : clausesCode.eval x
      = x.map fun c ↦ c.map fun p ↦ litPosCode.eval (varsCode.eval x, p) := rfl
  rw [h, varsCode_eval]
  exact List.map_congr_left fun _ _ ↦
    List.map_congr_left fun p _ ↦ litPosCode_eval _ p

/-- The family: the complementary pairs, then the clauses' literal sets. -/
def familyCode : Code SatTy (.list (.list .nat)) :=
  Code.append pairsCode clausesCode

/-- The family, as a list. -/
def familyList (x : SatTy.denote) : List (List ℕ) := pairList x ++ clauseList x

theorem familyCode_eval (x : SatTy.denote) : familyCode.eval x = familyList x := by
  have h : familyCode.eval x = pairsCode.eval x ++ clausesCode.eval x := rfl
  rw [h, pairsCode_eval, clausesCode_eval]
  rfl

end SplitSystemCode

open SplitSystemCode

/-- NAE-SAT → SET SPLITTING as a program of the builder language: the ground
set is the literals of the padded slot list, the family is the complementary
pairs followed by the clauses' literal sets. The threshold is unread by SET
SPLITTING, and `0` is emitted for it. -/
def splitSystemCode : Code SatTy SetSystemTy :=
  .pair elemsCode (.pair familyCode (.const .nat 0))

/-- Two variables, one clause `(x₀ ∨ ¬x₁)`. The slot list is `[0, 1]` padded
with the dummy, so six ground elements; the family lists the three
complementary pairs and then the clause, whose positive literal at slot `0` is
element `0` and whose negative literal at slot `1` is element `3`. -/
example : splitSystemCode.eval [[(0, true), (1, false)]] =
    ([0, 0, 1, 1, 0, 0], ([[0, 1], [2, 3], [4, 5], [0, 3]], 0)) := by rfl

/-- A variable and its negation in one clause: the clause set *is* that
variable's complementary pair, and the system splits. -/
example : splitSystemCode.eval [[(7, true), (7, false)]] =
    ([7, 7, 0, 0], ([[0, 1], [2, 3], [0, 1]], 0)) := by rfl

/-- The empty formula still has the dummy slot's pair, and nothing else. -/
example : splitSystemCode.eval [] = ([0, 0], ([[0, 1]], 0)) := by rfl

/-- The empty clause contributes the empty set, which no partition splits —
the fixed no-instance that the width test sends offenders to. -/
example : splitSystemCode.eval [[]] = ([0, 0], ([[0, 1], []], 0)) := by rfl

/-! ### Deciding the width restriction

NAE3SAT's restriction is clause width *exactly* three, where 3SAT's is at most
three, so it needs its own test; `sat3Test` (`Logic/Sat/Encoding.lean`) is the
model, with the comparison replaced by an equality and negated. -/

/-- The width test: no clause of width other than three. -/
def width3Test : Code SatTy .bool :=
  .comp (.listFilter (.comp (.comp (.pair (.const .nat 3) .listLen) .natEq) .boolNot))
    (.comp .listLen (.comp (.pair .id (.const .nat 0)) .natEq))

/-- `width3Test` decides the width restriction of `Concrete.NAE_SAT3`. -/
theorem width3Test_eval_true (x : SatTy.denote) :
    width3Test.eval x = true ↔ ∀ c ∈ decodeCNF x, c.length = 3 := by
  have h : width3Test.eval x
      = decide ((x.filter fun c ↦ !decide (3 = c.length)).length = 0) := rfl
  rw [h, decide_eq_true_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff,
    decodeSat_lengths_iff (P := (· = 3))]
  constructor
  · intro hf c hc
    have := hf c hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at this
    omega
  · intro hf c hc
    have := hf c hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
    omega

/-- The empty clause is not not-all-equal satisfiable, concretely. -/
theorem not_naeSat_concrete_emptyClause : ¬ Concrete.NAE_SAT ([[]] : SatTy.denote) := by
  rintro ⟨σ, hσ⟩
  obtain ⟨⟨l, hl, -⟩, -⟩ := hσ [] (List.mem_singleton_self _)
  exact absurd hl (List.not_mem_nil)

/-- NAE3SAT weakens to NAE-SAT, certifiedly: test the width, and send
offenders to the fixed no-instance `[[]]`. -/
def nae3ToNaeSatCertified : CertifiedReduction Concrete.NAE_SAT3 Concrete.NAE_SAT :=
  CertifiedReduction.ofRestrict
    (R := fun x ↦ ∀ c ∈ (decodeSat x).φ, c.length = 3)
    width3Test width3Test_eval_true [[]] not_naeSat_concrete_emptyClause

end Cert
end Hardness

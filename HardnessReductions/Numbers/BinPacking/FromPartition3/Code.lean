import HardnessReductions.Numbers.Encoding
import HardnessReductions.Numbers.BinPacking.FromPartition3

/-!
# 3-Partition → Bin Packing: the program

The instance map of `BinPacking/FromPartition3.lean` as a `Code` program, unary
at both ends: the source is the unary number-target type and the target is the
unary bin-packing type, so this is a link of the strong-hardness chain. The
numbers themselves are passed through untouched — the reduction rescales
nothing — and the program's whole substance is two computations.

*The window test.* The source is 3-PARTITION *restricted* to the Garey–Johnson
window, so the map must decide the window and send offenders to a fixed
no-instance. Deciding it is a filter and two comparisons: collect the numbers
violating `B < 4a ∧ 2a < B`, demand there be none, and demand `3·sum = n·B`. The
comparisons read a numeral's value with `unaryToNat`, the certified direction.

*The bin count.* `n/3`, and the language has no division primitive — by design,
since a length materialized from a binary value would break the size model. The
count is taken the way `Partition3/FromPartition4/Code.lean` takes `m/4`: keep
the enumerated positions `i` with `3i + 2 < n`, which are exactly the first
`⌊n/3⌋` of them, and let the surviving *list* be the answer. Here the list is
the answer twice over — the emitted bin count is unary, so the filtered list,
with its entries forgotten, **is** the numeral, and no crossing is needed.
-/

namespace Hardness
namespace Cert

namespace BpCode

/-! ## The window test -/

/-- A number's value, read from an environment carrying the bound's value. -/
def numValEnv : Code (.pair .nat Ty.unary) .nat := .comp .snd unaryToNat

/-- The per-number window condition `B < 4a ∧ 2a < B`, with `B`'s value in the
environment. -/
def inWindow : Code (.pair .nat Ty.unary) .bool :=
  .comp (.pair (Code.lt .fst (Code.mul (.const .nat 4) numValEnv))
      (Code.lt (Code.mul (.const .nat 2) numValEnv) .fst))
    .boolAnd

/-- The numbers that violate the window. -/
def offenders : Code NumberTargetUnaryTy (.list Ty.unary) :=
  .comp (.pair ntuTargetVal ntuNums) (Code.filterEnv (.comp inWindow .boolNot))

/-- The window test: no number violates the two-sided bound, and the numbers
total `m·B` — the second condition phrased as `3·sum = n·B`, exactly as
`ThreePartitionWindow` phrases it, so that no division appears on either
side. -/
def windowTest : Code NumberTargetUnaryTy .bool :=
  .comp (.pair (Code.isNil offenders)
      (.comp (.pair (Code.mul (.const .nat 3) ntuTotal)
        (Code.mul ntuLen ntuTargetVal)) .natEq))
    .boolAnd

/-! ## The bin count, without a division primitive -/

/-- The test behind `thirdList`: an enumerated position `i` with `3i + 2` below
the count carried in the environment — that is, `i < n/3`. -/
def thirdTest : Code (.pair .nat (.pair Ty.unary .nat)) .bool :=
  Code.lt (Code.add (Code.mul (.const .nat 3) (.comp .snd .snd)) (.const .nat 2))
    .fst

/-- The enumerated positions `i` with `i < n/3` — the first `⌊n/3⌋ of them. -/
def thirdList : Code NumberTargetUnaryTy (.list (.pair Ty.unary .nat)) :=
  .comp (.pair ntuLen (.comp ntuNums .listEnum)) (Code.filterEnv thirdTest)

/-- The bin count, as the unary numeral the target type wants: the filtered
positions with their entries forgotten. -/
def binCountU : Code NumberTargetUnaryTy Ty.unary := .comp thirdList unaryOfList

theorem thirdList_eval (x : NumberTargetUnaryTy.denote) :
    thirdList.eval x
      = x.1.zipIdx.filter fun q ↦ decide (3 * q.2 + 2 < x.1.length) := by
  have h : thirdList.eval x
      = (Code.filterEnv thirdTest).eval (x.1.length, x.1.zipIdx) := rfl
  rw [h, filterEnv_eval]
  refine List.filter_congr fun q _ ↦ ?_
  have h2 : thirdTest.eval (x.1.length, q)
      = Code.natLt.eval (3 * q.2 + 2, x.1.length) := rfl
  rw [h2, natLt_eval]

@[simp] theorem binCountU_eval (x : NumberTargetUnaryTy.denote) :
    unaryVal (binCountU.eval x) = x.1.length / 3 := by
  have h : unaryVal (binCountU.eval x) = (thirdList.eval x).length :=
    unaryOfList_eval _
  rw [h, thirdList_eval,
    List.filter_congr (q := fun q : (List Bool) × ℕ ↦ decide (q.2 < x.1.length / 3))
      fun q _ ↦ by rw [decide_eq_decide]; omega,
    length_filter_zipIdx_lt]
  omega

/-! ## The program -/

/-- A fixed no-instance of the unary bin-packing type: one item of size one, and
one bin of capacity zero — the encoding of `binPackingNoInstance`. -/
def noInstance : BinPackingUnaryTy.denote := ([[true]], ([], [true]))

/-- The 3-Partition → Bin Packing instance map as a program: inside the window,
pass the numbers and the bound through and emit `n/3` bins; outside it, emit the
fixed no-instance. -/
def code : Code NumberTargetUnaryTy BinPackingUnaryTy :=
  .branch windowTest
    (.pair ntuNums (.pair ntuTarget binCountU))
    (.const BinPackingUnaryTy noInstance)

/-- Six numbers in the window for `B = 3`: two bins of capacity three. -/
example :
    decodeBinPackingUnary (code.eval (List.replicate 6 [true], [true, true, true]))
      = ⟨[1, 1, 1, 1, 1, 1], 3, 2⟩ := by
  rfl

/-- An instance outside the window takes the branch to the no-instance. -/
example : decodeBinPackingUnary (code.eval ([[true]], [true])) = ⟨[1], 0, 1⟩ := by
  rfl

/-! ## The window test decides the window -/

theorem offenders_eval (x : NumberTargetUnaryTy.denote) :
    offenders.eval x
      = x.1.filter fun a ↦ !decide (unaryVal x.2 < 4 * unaryVal a
          ∧ 2 * unaryVal a < unaryVal x.2) := by
  have h : offenders.eval x
      = (Code.filterEnv (.comp inWindow .boolNot)).eval (unaryVal x.2, x.1) := rfl
  rw [h, filterEnv_eval]
  refine List.filter_congr fun a _ ↦ ?_
  have h2 : (Code.comp inWindow Code.boolNot).eval (unaryVal x.2, a)
      = !(Code.boolAnd.eval
          (Code.natLt.eval (unaryVal x.2, 4 * unaryVal a),
            Code.natLt.eval (2 * unaryVal a, unaryVal x.2))) := rfl
  rw [h2, natLt_eval, natLt_eval]
  change (!(decide _ && decide _)) = _
  simp

/-- **The branch test decides the window**: the program's boolean is `true`
exactly on the instances whose decoding satisfies `ThreePartitionWindow`. -/
theorem windowTest_eval (x : NumberTargetUnaryTy.denote) :
    windowTest.eval x = true ↔ ThreePartitionWindow (decodeNumberTargetUnary x) := by
  have hsplit : windowTest.eval x
      = ((Code.isNil offenders).eval x
          && Code.natEq.eval (3 * (x.1.map unaryVal).sum,
            x.1.length * unaryVal x.2)) := rfl
  have hnat : Code.natEq.eval (3 * (x.1.map unaryVal).sum,
      x.1.length * unaryVal x.2) = true
      ↔ 3 * (x.1.map unaryVal).sum = x.1.length * unaryVal x.2 :=
    Iff.of_eq decide_eq_true_eq
  have hoffiff : offenders.eval x = []
      ↔ ∀ a ∈ x.1, unaryVal x.2 < 4 * unaryVal a ∧ 2 * unaryVal a < unaryVal x.2 := by
    rw [offenders_eval, List.filter_eq_nil_iff]
    refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
  rw [hsplit, Bool.and_eq_true, isNil_eval_true, hoffiff, hnat]
  change _ ↔ (∀ a ∈ x.1.map unaryVal, _) ∧
    3 * (x.1.map unaryVal).sum = (x.1.map unaryVal).length * unaryVal x.2
  rw [List.length_map]
  refine and_congr (Iff.intro ?_ ?_) Iff.rfl
  · intro h a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact h u hu
  · intro h u hu
    exact h (unaryVal u) (List.mem_map_of_mem hu)

end BpCode

end Cert
end Hardness

import HardnessReductions.Counting
import HardnessReductions.Numbers.Encoding
import HardnessReductions.Scheduling.Encoding
import HardnessReductions.Scheduling.Sequencing.FromBinPacking

/-!
# Bin Packing → Sequencing: the program

The instance map of `Sequencing/FromBinPacking.lean` as a `Code` program, unary
at both ends — the link that carries strong hardness into the sequencing entry.
Every number the program emits is `O(m·B)`, built from the input numerals by the
unary arithmetic of `Numbers/Unary/Code.lean` and never by decoding a number and
re-materializing it.

Two things are worth pointing at.

*The enforcer indices.* The construction wants the numbers `1, …, m - 1`, and the
program has the bin count only as a numeral of length `m`. Enumerating that
numeral's positions gives `0, …, m - 1` (`Code.indices`), and filtering out the
zero leaves exactly what is wanted — a list of the right length whose *entries*
are the indices themselves. No division, no arithmetic on lengths, and the
filter's test needs no environment.

*Crossing back to unary.* An enforcer's release and deadline are `i(B+1) - 1` and
`i(B+1)`, so the index `i` — which arrives in binary, as a list position — has to
become a numeral. That is what `unaryOfBounded` is for: the crossing is licensed
by a bounding list, here the bin numeral itself, and `i < m` makes the truncation
inert.
-/

namespace Hardness
namespace Cert

namespace SqCode

/-! ## Reading the instance -/

/-- The block width `B + 1`: a bin's capacity plus its enforcer's instant. -/
def capPlus1 : Code BinPackingUnaryTy Ty.unary := uadd bpuCapacity (unaryConst 1)

/-- The horizon `m(B+1) - 1`, where the last block ends. -/
def horizon : Code BinPackingUnaryTy Ty.unary :=
  usub (umul bpuBins capPlus1) (unaryConst 1)

/-! ## The item tasks -/

/-- One task per item: its size, released at once, due at the horizon. -/
def itemTasks : Code BinPackingUnaryTy SequencingUnaryTy :=
  .comp (.pair .id bpuSizes)
    (.listMapEnv (.pair .snd (.pair (unaryConst 0) (.comp .fst horizon))))

/-! ## The enforcer tasks -/

/-- The enforcer indices `1, …, m - 1`: the positions of the bin numeral, with
the zero filtered out. -/
def enforcerIdx : Code BinPackingUnaryTy (.list .nat) :=
  .comp (.comp bpuBins Code.indices) (.listFilter (Code.lt (.const .nat 0) .id))

/-- An enforcer's index as a numeral, crossed over against the bin numeral. -/
def idxU : Code (.pair BinPackingUnaryTy .nat) Ty.unary :=
  .comp (.pair .snd (.comp .fst bpuBins)) unaryOfBounded

/-- One enforcer per gap: unit length, due at `i(B+1)`, released one instant
earlier. -/
def enforcerTasks : Code BinPackingUnaryTy SequencingUnaryTy :=
  .comp (.pair .id enforcerIdx)
    (.listMapEnv (.pair (unaryConst 1)
      (.pair (usub (umul idxU (.comp .fst capPlus1)) (unaryConst 1))
        (umul idxU (.comp .fst capPlus1)))))

/-! ## The program -/

/-- The tasks emitted when there are no bins: unit lengths, due at time zero, so
that the instance is feasible exactly when there is nothing to schedule. -/
def unitTasks : Code BinPackingUnaryTy SequencingUnaryTy :=
  .comp bpuSizes
    (.listMap (.pair (unaryConst 1) (.pair (unaryConst 0) (unaryConst 0))))

/-- The Bin Packing → Sequencing instance map as a program. -/
def code : Code BinPackingUnaryTy SequencingUnaryTy :=
  .branch (Code.isNil bpuBins) unitTasks
    (.comp (.pair itemTasks enforcerTasks) .listAppend)

/-- Two items of size two in two bins of capacity two: the horizon is
`2·3 - 1 = 5` and the single enforcer occupies the instant `[2, 3)`. -/
example :
    decodeSequencingUnary (code.eval ([[true, true], [true, true]],
        ([true, true], [true, true])))
      = ⟨[(2, 0, 5), (2, 0, 5), (1, 2, 3)]⟩ := by
  rfl

/-- With no bins, every task has unit length and is due at once. -/
example :
    decodeSequencingUnary (code.eval ([[true]], ([true], [])))
      = ⟨[(1, 0, 0)]⟩ := by
  rfl

/-! ## What the program emits -/

@[simp] theorem capPlus1_eval (y : BinPackingUnaryTy.denote) :
    unaryVal (capPlus1.eval y) = unaryVal y.2.1 + 1 := by
  simp [capPlus1]

@[simp] theorem horizon_eval (y : BinPackingUnaryTy.denote) :
    unaryVal (horizon.eval y) = unaryVal y.2.2 * (unaryVal y.2.1 + 1) - 1 := by
  simp [horizon]

/-- The item block, decoded. -/
theorem decode_itemTasks (y : BinPackingUnaryTy.denote) :
    (itemTasks.eval y).map (fun t ↦ (unaryVal t.1, unaryVal t.2.1, unaryVal t.2.2))
      = y.1.map fun a ↦
          (unaryVal a, 0, unaryVal y.2.2 * (unaryVal y.2.1 + 1) - 1) := by
  have h : itemTasks.eval y = y.1.map fun a ↦ (a, ([], horizon.eval y)) := rfl
  rw [h, List.map_map]
  refine List.map_congr_left fun a _ ↦ ?_
  simp only [Function.comp_apply, horizon_eval]
  rfl

theorem enforcerIdx_eval (y : BinPackingUnaryTy.denote) :
    enforcerIdx.eval y
      = (List.range (unaryVal y.2.2)).filter fun j ↦ decide (0 < j) := by
  have h : enforcerIdx.eval y
      = ((Code.indices (τ := .bool)).eval y.2.2).filter
          fun j ↦ (Code.lt (.const .nat 0) (Code.id : Code .nat .nat)).eval j := rfl
  rw [h, indices_eval]
  refine List.filter_congr fun j _ ↦ ?_
  have h2 : (Code.lt (.const .nat 0) (Code.id : Code .nat .nat)).eval j
      = Code.natLt.eval (0, j) := rfl
  rw [h2, natLt_eval]

@[simp] theorem idxU_eval (y : BinPackingUnaryTy.denote) (j : ℕ) :
    unaryVal (idxU.eval (y, j)) = min j (unaryVal y.2.2) := by
  have h : idxU.eval (y, j) = (unaryOfBounded (τ := .bool)).eval (j, y.2.2) := rfl
  rw [h, unaryOfBounded_eval]
  rfl

/-- The enforcer block, decoded: one triple per index `1, …, m - 1`. -/
theorem decode_enforcerTasks (y : BinPackingUnaryTy.denote) :
    (enforcerTasks.eval y).map (fun t ↦ (unaryVal t.1, unaryVal t.2.1, unaryVal t.2.2))
      = (List.range (unaryVal y.2.2 - 1)).map fun j ↦
          (1, (j + 1) * (unaryVal y.2.1 + 1) - 1, (j + 1) * (unaryVal y.2.1 + 1)) := by
  have h : enforcerTasks.eval y
      = (enforcerIdx.eval y).map fun j ↦
          ([true], ((usub (umul idxU (.comp .fst capPlus1)) (unaryConst 1)).eval (y, j),
            (umul idxU (.comp .fst capPlus1)).eval (y, j))) := rfl
  rw [h, List.map_map, enforcerIdx_eval, filter_pos_range, List.map_map]
  refine List.map_congr_left fun j hj ↦ ?_
  have hjm : j + 1 ≤ unaryVal y.2.2 := by
    have := List.mem_range.mp hj
    omega
  have hidx : unaryVal (idxU.eval (y, j + 1)) = j + 1 := by
    rw [idxU_eval, Nat.min_eq_left hjm]
  have hcap : unaryVal ((Code.comp Code.fst capPlus1 :
      Code (.pair BinPackingUnaryTy .nat) Ty.unary).eval (y, j + 1))
      = unaryVal y.2.1 + 1 := capPlus1_eval y
  simp only [Function.comp_apply, usub_eval, umul_eval, hidx, hcap, unaryConst_eval]
  rfl

end SqCode

end Cert
end Hardness

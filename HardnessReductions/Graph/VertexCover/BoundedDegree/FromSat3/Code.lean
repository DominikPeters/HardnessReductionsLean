import HardnessReductions.Graph.Encoding
import HardnessReductions.Logic.Sat.Encoding

/-!
# 3SAT → degree-bounded VERTEX COVER as a certified program

The circuit-and-triangle gadget of `BoundedDegree/FromSat3.lean`, expressed as a
`Code` program over concrete instances. This file establishes *expressibility*
(the program, with evaluation tests); the adequacy proof is in `Adequacy.lean`.

## The numbering

Slots are a rectangle — three per clause — so the numbering is mixed radix and
needs no sigma bijection: slot `(i, t)` is number `3i + t`, its two circuit
vertices are `2(3i + t)` and `2(3i + t) + 1`, and its clause vertex is
`6p + 3i + t`. Three contiguous blocks, all of them arithmetic.

## The slot table

Every family is a pass over one table, built once: an entry per slot holding the
clause index, the position, whether the slot reads a literal at all, and — if it
does — the literal's label and polarity. The reads-a-literal bit is what keeps
the slots of an empty clause out of the circuits: they would otherwise join the
group of label `0` and add edges the mathematical layer does not have.

Reading the literal is `listNth`, which returns a one-or-zero element list, and
the scalar fields are recovered from it with `listSum` — the language has no
`head`, but a singleton list of numbers is its own sum, and an empty one sums to
the `0` that a slot reading nothing is entitled to.

## The circuits

The one pass that is not slot-local: for each variable label, filter the table
down to the slots reading it, take their numbers, and chain them. The cyclic
successor is `listNth` at the index `val_finRotate` computes — the successor,
wrapping to zero at the end — scalarized by `listSum` again.
-/

namespace Hardness
namespace Cert

namespace VcCode

/-! ## The slot table -/

/-- A slot entry: `((clause index, position), (reads a literal, (label, polarity
bit)))`. -/
abbrev SlotTy : Ty := .pair (.pair .nat .nat) (.pair .bool (.pair .nat .nat))

/-- The clause index of an entry. -/
def eClause : Code SlotTy .nat := .comp .fst .fst

/-- The position of an entry. -/
def ePos : Code SlotTy .nat := .comp .fst .snd

/-- Whether the entry's slot reads a literal. -/
def eFound : Code SlotTy .bool := .comp .snd .fst

/-- The label the entry's slot reads. -/
def eVar : Code SlotTy .nat := .comp .snd (.comp .snd .fst)

/-- The polarity bit the entry's slot reads. -/
def ePolBit : Code SlotTy .nat := .comp .snd (.comp .snd .snd)

/-- The slot number of an entry: `3i + t`. -/
def eNum : Code SlotTy .nat := Code.add (Code.mul (.const .nat 3) eClause) ePos

/-- The position of clause `c` that slot `t` reads: its own, or zero when the
clause is shorter. -/
def readPos (t : ℕ) : Code (.pair ClauseTy .nat) .nat :=
  .branch (Code.lt (.const .nat t) (.comp .fst .listLen)) (.const .nat t) (.const .nat 0)

/-- The one-or-zero element list of literals slot `t` of the clause reads. -/
def readLit (t : ℕ) : Code (.pair ClauseTy .nat) (.list LitTy) :=
  .comp (.pair .fst (readPos t)) Code.listNth

/-- Whether slot `t` of the clause reads a literal at all. -/
def readFound (t : ℕ) : Code (.pair ClauseTy .nat) .bool :=
  .comp (.pair (.const .nat 1) (.comp (readLit t) .listLen)) .natLe

/-- A literal's polarity as a bit. -/
def polBit : Code LitTy .nat := .branch .snd (.const .nat 1) (.const .nat 0)

/-- The entry for slot `t` of an enumerated clause `(c, i)`. -/
def slotEntry (t : ℕ) : Code (.pair ClauseTy .nat) SlotTy :=
  .pair (.pair .snd (.const .nat t))
    (.pair (readFound t)
      (.pair (.comp (.comp (readLit t) (.listMap .fst)) .listSum)
        (.branch (readFound t)
          (.comp (.comp (readLit t) (.listMap polBit)) .listSum)
          (.const .nat 1))))

/-- The three entries of one enumerated clause. -/
def slotBlock : Code (.pair ClauseTy .nat) (.list SlotTy) :=
  Code.cons (slotEntry 0)
    (Code.cons (slotEntry 1) (Code.cons (slotEntry 2) (.const (.list SlotTy) [])))

/-- The slot table: three entries per clause, clause by clause. -/
def slotData : Code SatTy (.list SlotTy) :=
  .comp .listEnum (.comp (.listMap slotBlock) .listJoin)

/-! ## The vertex blocks -/

/-- The number of slots, `3p`. -/
def nSlots : Code SatTy .nat := Code.mul (.const .nat 3) .listLen

/-- Where the clause-vertex block starts, `6p`. -/
def vBase : Code SatTy .nat := Code.mul (.const .nat 2) nSlots

/-- One (ignored) label per slot. -/
def slotUnits : Code SatTy (.list .nat) :=
  .comp (.listMap (.const (.list .nat) [0, 0, 0])) .listJoin

/-- The vertex list: two circuit vertices per slot, then one clause vertex per
slot. Labels are ignored under the decoding — only the length matters. -/
def vertsCode : Code SatTy (.list .nat) :=
  Code.append (Code.append slotUnits slotUnits) slotUnits

/-! ## The slot-local edge families -/

/-- The environment of a slot-local pass: the clause-vertex base, alongside one
slot entry. -/
abbrev SlotEnvTy : Ty := .pair .nat SlotTy

/-- The entry. -/
def envEntry : Code SlotEnvTy SlotTy := .snd

/-- The base. -/
def envBase : Code SlotEnvTy .nat := .fst

/-- The circuit vertex of this slot at polarity bit `b`. -/
def circAt (b : Code SlotEnvTy .nat) : Code SlotEnvTy .nat :=
  Code.add (Code.mul (.const .nat 2) (.comp envEntry eNum)) b

/-- The clause vertex of this slot. -/
def clauseAt : Code SlotEnvTy .nat :=
  Code.add envBase (.comp envEntry eNum)

/-- The clause vertex of the next position of this slot's clause, cyclically:
`3i + (t + 1 mod 3)`. -/
def clauseNextAt : Code SlotEnvTy .nat :=
  Code.add (Code.add envBase (Code.mul (.const .nat 3) (.comp envEntry eClause)))
    (.branch (.comp (.pair (Code.add (.comp envEntry ePos) (.const .nat 1)) (.const .nat 3)) .natEq)
      (.const .nat 0)
      (Code.add (.comp envEntry ePos) (.const .nat 1)))

/-- A slot's two polarities disagree. -/
def slotPairOf : Code SlotEnvTy (.pair .nat .nat) :=
  .pair (circAt (.const .nat 1)) (circAt (.const .nat 0))

/-- A clause triangle, as the three-cycle on its slots' clause vertices. -/
def trianglePairOf : Code SlotEnvTy (.pair .nat .nat) :=
  .pair clauseAt clauseNextAt

/-- A slot's clause vertex is joined to the circuit vertex asserting its
literal. -/
def connPairOf : Code SlotEnvTy (.pair .nat .nat) :=
  .pair (circAt (.comp envEntry ePolBit)) clauseAt

/-- A slot-local pass over the table. -/
def slotPass (f : Code SlotEnvTy (.pair .nat .nat)) : Code SatTy (.list (.pair .nat .nat)) :=
  .comp (.pair vBase slotData) (.listMapEnv f)

/-! ## The circuits -/

/-- The keep-test of the group pass: does this entry read the wanted label? -/
def groupKeep : Code (.pair .nat SlotTy) .bool :=
  .comp (.pair (.comp .snd eFound)
    (.comp (.pair (.comp .snd eVar) .fst) .natEq)) .boolAnd

/-- The slot numbers reading the wanted label, in order. -/
def groupNums : Code (.pair (.list SlotTy) .nat) (.list .nat) :=
  .comp (.comp (.pair .snd .fst) (Code.filterEnv groupKeep)) (.listMap eNum)

/-- The environment of the chaining pass: the group's slot numbers, alongside
one enumerated member. -/
abbrev LinkEnvTy : Ty := .pair (.list .nat) (.pair .nat .nat)

/-- The cyclic successor's slot number: read the group list at the successor
index, wrapping to zero at the end, and scalarize the singleton. -/
def linkNext : Code LinkEnvTy .nat :=
  .comp
    (.comp (.pair .fst
      (.branch (.comp (.pair (Code.add (.comp .snd .snd) (.const .nat 1))
          (.comp .fst .listLen)) .natEq)
        (.const .nat 0)
        (Code.add (.comp .snd .snd) (.const .nat 1))))
      Code.listNth)
    .listSum

/-- One link of a circuit: the `false` vertex of a slot to the `true` vertex of
the next. -/
def linkPairOf : Code LinkEnvTy (.pair .nat .nat) :=
  .pair (Code.mul (.const .nat 2) (.comp .snd .fst))
    (Code.add (Code.mul (.const .nat 2) linkNext) (.const .nat 1))

/-- The circuit of one variable label. -/
def groupBlock : Code (.pair (.list SlotTy) .nat) (.list (.pair .nat .nat)) :=
  .comp (.pair groupNums (.comp groupNums .listEnum)) (.listMapEnv linkPairOf)

/-- The labels the slots read, without duplicates: the groups to chain. Read off
the slot table rather than off the formula, exactly as the mathematical layer's
`slotKeys` is. -/
def groupKeys : Code SatTy (.list .nat) :=
  .comp slotData (.comp (.comp (.listFilter eFound) (.listMap eVar)) (Code.dedupBy .natEq))

/-- All the circuits: one per label the slots read. -/
def linkEdges : Code SatTy (.list (.pair .nat .nat)) :=
  .comp (.pair slotData groupKeys) (.comp (.listMapEnv groupBlock) .listJoin)

/-! ## The edge list and the threshold -/

/-- The edge list: the four families, in the order `vcEdges` lists them. -/
def edgesCode : Code SatTy (.list (.pair .nat .nat)) :=
  Code.append (slotPass slotPairOf)
    (Code.append linkEdges
      (Code.append (slotPass trianglePairOf) (slotPass connPairOf)))

/-- Is this clause of a width the construction is built for? -/
def widthBad : Code ClauseTy .bool :=
  .comp (.comp (.pair (.comp (.pair (.const .nat 1) .listLen) .natLe)
    (.comp (.pair .listLen (.const .nat 3)) .natLe)) .boolAnd) .boolNot

/-- Are all the widths as the construction needs them? -/
def widthsOkTest : Code SatTy .bool :=
  .comp (.comp (.listFilter widthBad) .listLen) (.comp (.pair .id (.const .nat 0)) .natEq)

/-- The threshold: `5` per clause, or one less — below the graph's cover number,
hence unreachable — on the inputs the construction is not built for. -/
def thresholdCode : Code SatTy .nat :=
  .branch widthsOkTest
    (Code.mul (.const .nat 5) .listLen)
    (.comp (.pair (Code.mul (.const .nat 5) .listLen) (.const .nat 1)) .natSub)

end VcCode

open VcCode in
/-- 3SAT → degree-bounded VERTEX COVER as a program of the builder language. By
the generic theorem it is polynomial-cost and polynomial-size with no further
proof. -/
def sat3ToVcDeg3Code : Code SatTy GraphTy :=
  .pair vertsCode (.pair edgesCode thresholdCode)

/-- A single clause `(x₀)`. One clause means three slots, so nine vertices;
slot `0` reads `x₀`, slots `1` and `2` read it again (the duplication). The
three slots share a circuit, and the triangle is `6, 7, 8`. -/
example : sat3ToVcDeg3Code.eval [[(0, true)]] =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0],
      ([(1, 0), (3, 2), (5, 4),
        (0, 3), (2, 5), (4, 1),
        (6, 7), (7, 8), (8, 6),
        (1, 6), (3, 7), (5, 8)], 5)) := by
  rfl

/-- The empty clause: the slots read nothing, so there are no circuits at all,
and the threshold drops to `4` — one below the cover number, making it the
no-instance it should be. -/
example : sat3ToVcDeg3Code.eval [[]] =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0],
      ([(1, 0), (3, 2), (5, 4),
        (6, 7), (7, 8), (8, 6),
        (1, 6), (3, 7), (5, 8)], 4)) := by
  rfl

/-- `(x₀ ∨ ¬x₀)`: the two literals of one clause carry opposite polarities, so
the connection edges leave the slots' circuit vertices on opposite sides —
slot `0` from vertex `1`, slot `1` from vertex `2`. The third slot duplicates
the first literal. -/
example : sat3ToVcDeg3Code.eval [[(0, true), (0, false)]] =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0],
      ([(1, 0), (3, 2), (5, 4),
        (0, 3), (2, 5), (4, 1),
        (6, 7), (7, 8), (8, 6),
        (1, 6), (2, 7), (5, 8)], 5)) := by
  rfl

end Cert
end Hardness

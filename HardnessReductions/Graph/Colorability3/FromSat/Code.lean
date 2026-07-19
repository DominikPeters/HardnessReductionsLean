import HardnessReductions.Graph.Encoding
import HardnessReductions.Logic.Sat.Encoding

/-!
# SAT → 3-colorability as a certified program

The palette / variable / chained-OR gadget of `Colorability3/FromSat.lean`,
expressed as a `Code` program over concrete instances. Vertices are numbered in
three blocks — four palette vertices, then two per variable slot, then three
per literal occurrence — and the edge list is the concatenation of the five
families the mathematical layer's `colorEdges` names.

This file establishes *expressibility* (the program, with evaluation tests);
the adequacy proof — `CertifiedReduction Concrete.SAT Concrete.GRAPH_3_COLORABILITY`
— is in `Adequacy.lean`.

## Why the chain costs nothing here

Each clause's occurrences form a chain, and the chain edge of an occurrence
points at the *previous* occurrence of the same clause. Recovering "previous of
its clause" from a flat enumeration would need a clause's starting offset, and
the language has no prefix-sum scan. It is not needed: `occPos`
(`Logic/Sat/Encoding.lean`) carries each occurrence's position within its
clause and its clause's width, so "first of its clause" is `j = 0` and "last of
its clause" is `j + 1 = width` — pure arithmetic — and the previous occurrence
of the same clause is simply the previous *number*, since occurrences are
enumerated clause by clause. The chain is one `branch`, not a scan.
-/

namespace Hardness
namespace Cert

namespace SatColorCode

/-! ## The vertex numbering

Positions in three blocks: the four palette vertices `T`, `F`, `B`, `S` at
`0, 1, 2, 3`; then two per variable slot, polarity `true` above `false`; then
three per occurrence. The blocks are laid out so that each is a contiguous
range, which is what makes the numbering injective by plain arithmetic. -/

/-- The position of the variable-slot vertex of slot `k` at polarity `b`. -/
def varN (k : ℕ) (b : Bool) : ℕ := 4 + 2 * k + (if b then 1 else 0)

/-- The position of vertex `r` of the OR component at occurrence number `g`,
in a formula whose variable list has length `nv`. -/
def gadN (nv g r : ℕ) : ℕ := 4 + 2 * (nv + 1) + 3 * g + r

/-- `varN` as a program: the slot and the polarity bit are computed. -/
def varIdxOf {σ : Ty} (k b : Code σ .nat) : Code σ .nat :=
  Code.add (Code.add (.const .nat 4) (Code.mul (.const .nat 2) k)) b

/-- `gadN` as a program. -/
def gadIdxOf {σ : Ty} (nv g r : Code σ .nat) : Code σ .nat :=
  Code.add
    (Code.add
      (Code.add (.const .nat 4) (Code.mul (.const .nat 2) (Code.add nv (.const .nat 1))))
      (Code.mul (.const .nat 3) g))
    r

/-! ## The occurrence pass

Every gadget edge of an occurrence is a function of the occurrence's data and
the variable list, so one environment-carrying pass over the enumerated
occurrence list emits all of them. -/

/-- An enumerated occurrence: its position data together with its number. -/
abbrev EOccPosTy : Ty := .pair OccPosTy .nat

/-- The environment of the occurrence pass: the variable list, alongside one
enumerated occurrence. -/
abbrev OccEnvTy : Ty := .pair (.list .nat) EOccPosTy

/-- The variable list. -/
def envVars : Code OccEnvTy (.list .nat) := .fst

/-- The number of variables — the radix of the gadget block. -/
def envNv : Code OccEnvTy .nat := .comp .fst .listLen

/-- The occurrence's position data. -/
def oData : Code OccEnvTy OccPosTy := .comp .snd .fst

/-- The occurrence's number. -/
def oNum : Code OccEnvTy .nat := .comp .snd .snd

/-- The occurrence's position within its clause. -/
def oPos : Code OccEnvTy .nat := .comp oData (.comp .fst .snd)

/-- The width of the occurrence's clause. -/
def oWidth : Code OccEnvTy .nat := .comp oData (.comp .snd .fst)

/-- The occurrence's variable label. -/
def oVar : Code OccEnvTy .nat := .comp oData (.comp .snd (.comp .snd .fst))

/-- The occurrence's polarity. -/
def oPol : Code OccEnvTy .bool := .comp oData (.comp .snd (.comp .snd .snd))

/-- The polarity as the bit `varN` adds. -/
def oBit : Code OccEnvTy .nat := .branch oPol (.const .nat 1) (.const .nat 0)

/-- The variable slot of the occurrence's literal. -/
def oSlot : Code OccEnvTy .nat := .comp (.pair envVars oVar) slotOfCode

/-- Vertex `r` of this occurrence's OR component. -/
def gadAt (r : ℕ) : Code OccEnvTy .nat := gadIdxOf envNv oNum (.const .nat r)

/-- The output vertex of the *previous* occurrence's OR component. Occurrences
are enumerated clause by clause, so within a clause the previous occurrence is
the previous number. -/
def gadPrev : Code OccEnvTy .nat :=
  gadIdxOf envNv (.comp (.pair oNum (.const .nat 1)) .natSub) (.const .nat 2)

/-- The chain input of this occurrence: the seed vertex `S` when the occurrence
opens its clause, the previous OR component's output otherwise. -/
def chainSrc : Code OccEnvTy .nat :=
  .branch (.comp (.pair oPos (.const .nat 0)) .natEq) (.const .nat 3) gadPrev

/-- The vertex carrying this occurrence's literal. -/
def litPos : Code OccEnvTy .nat := varIdxOf oSlot oBit

/-- Whether the occurrence closes its clause. -/
def isLastTest : Code OccEnvTy .bool :=
  .comp (.pair (Code.add oPos (.const .nat 1)) oWidth) .natEq

/-! ## The edge families

One per family of `colorEdges`, in the same order and the same orientation, so
that the adequacy proof matches them off one by one. -/

/-- The palette triangle `T—F`, `T—B`, `F—B` and the seed's `S—T`, `S—B`: a
constant, since the palette vertices have constant positions. -/
def palEdges : Code SatTy (.list (.pair .nat .nat)) :=
  .const (.list (.pair .nat .nat)) [(0, 1), (0, 2), (1, 2), (3, 0), (3, 2)]

/-- The three edges of one variable slot: its two polarities disagree, and
neither wears `B`'s colour. -/
def slotEdgeBlock : Code .nat (.list (.pair .nat .nat)) :=
  Code.cons (.pair (varIdxOf .id (.const .nat 1)) (varIdxOf .id (.const .nat 0)))
    (Code.cons (.pair (varIdxOf .id (.const .nat 1)) (.const .nat 2))
      (Code.cons (.pair (varIdxOf .id (.const .nat 0)) (.const .nat 2))
        (.const (.list (.pair .nat .nat)) [])))

/-- The six edges of one occurrence: the OR triangle, its output off `B`, and
its two inputs — the occurrence's literal and the chain so far. -/
def occEdgeBlock : Code OccEnvTy (.list (.pair .nat .nat)) :=
  Code.cons (.pair (gadAt 0) (gadAt 1))
    (Code.cons (.pair (gadAt 0) (gadAt 2))
      (Code.cons (.pair (gadAt 1) (gadAt 2))
        (Code.cons (.pair (gadAt 2) (.const .nat 2))
          (Code.cons (.pair litPos (gadAt 1))
            (Code.cons (.pair chainSrc (gadAt 0))
              (.const (.list (.pair .nat .nat)) []))))))

/-! ## The lists the program builds -/

/-- The variable slots: one per variable, plus the dummy slot that literals of
absent variables land on. Length `nv + 1`. -/
def slotUnits : Code SatTy (.list .nat) :=
  .comp (.pair varsCode (.const (.list .nat) [0])) .listAppend

/-- One (ignored) label per occurrence. -/
def occUnits : Code SatTy (.list .nat) := .comp occPos (.listMap (.const .nat 0))

/-- The enumerated occurrence list, with the variable list as environment. -/
def occEnv : Code SatTy (.pair (.list .nat) (.list EOccPosTy)) :=
  .pair varsCode (.comp occPos .listEnum)

/-- The vertex list. Labels are ignored under the decoding — only the length
matters — so the blocks are built by repeating lists already in hand: four
palette vertices, the slot list twice, the occurrence list three times. -/
def vertsCode : Code SatTy (.list .nat) :=
  Code.append (.const (.list .nat) [0, 0, 0, 0])
    (Code.append (Code.append slotUnits slotUnits)
      (Code.append occUnits (Code.append occUnits occUnits)))

/-- The variable-slot edges. -/
def slotEdges : Code SatTy (.list (.pair .nat .nat)) :=
  .comp (.comp slotUnits Code.indices) (.comp (.listMap slotEdgeBlock) .listJoin)

/-- The occurrence edges. -/
def occEdges : Code SatTy (.list (.pair .nat .nat)) :=
  .comp occEnv (.comp (.listMapEnv occEdgeBlock) .listJoin)

/-- The chain-closing edge of every *non-empty* clause: the output of its last
occurrence must wear `T`'s colour. -/
def lastEdges : Code SatTy (.list (.pair .nat .nat)) :=
  .comp occEnv (Code.filterMapEnv isLastTest (.pair (gadAt 2) (.const .nat 1)))

/-- The chain-closing edge of every *empty* clause. Its chain never leaves the
seed, so the edge joins `S` to `F` — completing the palette to a `K₄`, which is
how an empty clause makes the graph uncolourable. -/
def emptyEdges : Code SatTy (.list (.pair .nat .nat)) :=
  .comp (.listFilter (.comp (.pair .listLen (.const .nat 0)) .natEq))
    (.listMap (.const (.pair .nat .nat) (3, 1)))

/-- The edge list: the five families in the order `colorEdges` lists them, the
last split by whether the clause is empty. -/
def edgesCode : Code SatTy (.list (.pair .nat .nat)) :=
  Code.append palEdges
    (Code.append slotEdges
      (Code.append occEdges (Code.append lastEdges emptyEdges)))

end SatColorCode

open SatColorCode in
/-- SAT → 3-COLORABILITY as a program of the builder language. By the generic
theorem it is polynomial-cost and polynomial-size with no further proof. -/
def satToColorCode : Code SatTy GraphTy :=
  .pair vertsCode (.pair edgesCode (.const .nat 3))

/-- A single empty clause. Six vertices — the palette and one (unused)
variable slot — and the seed picks up the edge `S—F` on top of `S—T`, `S—B`,
completing the palette to a `K₄`: not 3-colourable, matching unsatisfiability.
-/
example : satToColorCode.eval [[]] =
    ([0, 0, 0, 0, 0, 0],
      ([(0, 1), (0, 2), (1, 2), (3, 0), (3, 2), (5, 4), (5, 2), (4, 2), (3, 1)], 3)) := by
  rfl

/-- `(x₀)`: one variable, one occurrence. Its OR component is `8, 9, 10`; the
literal vertex `5` (slot `0` at polarity `true`) feeds `9`, the seed `3` feeds
`8`, and the output `10` is joined to `F`. -/
example : satToColorCode.eval [[(0, true)]] =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ([(0, 1), (0, 2), (1, 2), (3, 0), (3, 2),
        (5, 4), (5, 2), (4, 2), (7, 6), (7, 2), (6, 2),
        (8, 9), (8, 10), (9, 10), (10, 2), (5, 9), (3, 8), (10, 1)], 3)) := by
  rfl

/-- `(x₀ ∨ ¬x₀)`: two occurrences of one clause, so the chain has two links.
The second occurrence's chain input is `10`, the *first* occurrence's output —
the previous number, which is the whole point of the positional data. Its
literal vertex is `4`, slot `0` at polarity `false`. -/
example : satToColorCode.eval [[(0, true), (0, false)]] =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ([(0, 1), (0, 2), (1, 2), (3, 0), (3, 2),
        (5, 4), (5, 2), (4, 2), (7, 6), (7, 2), (6, 2),
        (8, 9), (8, 10), (9, 10), (10, 2), (5, 9), (3, 8),
        (11, 12), (11, 13), (12, 13), (13, 2), (4, 12), (10, 11), (13, 1)], 3)) := by
  rfl

end Cert
end Hardness

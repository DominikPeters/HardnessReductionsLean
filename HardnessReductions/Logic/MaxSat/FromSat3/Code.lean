import HardnessReductions.Logic.MaxSat.Encoding
import HardnessReductions.Logic.Slots.Code

/-!
# 3SAT → MAX 2SAT as a certified program

The ten-clause gadget of `MaxSat/FromSat3.lean`, expressed as a `Code` program
over concrete instances. This file establishes *expressibility* (the program,
with evaluation tests); the adequacy proof is in `Adequacy.lean`.

## No numbering at all

Unusually for this library, the program has nothing to number. The output of a
graph gadget is a set of vertices, and its certificate spends most of its length
proving that some arithmetic naming of them is a bijection. Here the output is
another *formula*, so the only naming is of variables, and the shared label
scheme of `Sat/Encoding.lean` supplies it: original variables are doubled, and
the fresh variable of clause `i` gets the odd label `2 * ⟨i, 0⟩ + 1`. Injectivity
is a parity argument, and there is no coordinate bijection anywhere.

## The clause as a one-element list

Every clause of the gadget is one or two literals, and each literal is produced
by `Code.listNth`, which returns its result already wrapped in a *list* — that
is, already a clause. So the ten clauses are assembled by appending these
one-element lists, and the `getD` a slot needs (the literal it reads, or the
clause's fresh literal when it reads nothing) is the documented idiom: append
the default, then read position zero.

Negation is a pass over such a clause with `negLit`, which flips the polarity
bit and leaves the label alone — so `¬a` costs one `listMap` and no new
reasoning, `Literal.neg` being the same operation on the mathematical side.
-/

namespace Hardness
namespace Cert

namespace MaxSatCode

/-! ## Literals -/

/-- A literal's negation: same label, opposite polarity. -/
def negLit : Code LitTy LitTy := .pair .fst (.comp .snd .boolNot)

/-- Negate every literal of a clause. -/
def negClause {σ : Ty} (c : Code σ ClauseTy) : Code σ ClauseTy :=
  .comp c (.listMap negLit)

/-- The fresh variable of the enumerated clause `(c, i)`: the odd label
`2 * ⟨i, 0⟩ + 1` of the shared scheme. -/
def dVar : Code (.pair ClauseTy .nat) .nat :=
  .comp (.pair .snd (.const .nat 0)) oddVar

/-- The one-literal clause `(d)`. -/
def dClause : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp (.pair dVar (.const .bool true)) Code.listSingle

/-- The literal slot `t` reads, doubled, as a one-or-zero element clause. -/
def readLitE (t : ℕ) : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp (.pair .fst (readPos t)) nthLit

/-- The one-literal clause slot `t` contributes: the literal it reads, or the
clause's fresh literal when it reads nothing. The `getD` idiom — append the
default, read position zero. -/
def slotClause (t : ℕ) : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp (.pair (Code.append (readLitE t) dClause) (.const .nat 0)) Code.listNth

/-! ## The block -/

/-- The ten clauses of one enumerated source clause. -/
def blockCode : Code (.pair ClauseTy .nat) (.list ClauseTy) :=
  Code.cons (slotClause 0)
    (Code.cons (slotClause 1)
      (Code.cons (slotClause 2)
        (Code.cons dClause
          (Code.cons (Code.append (negClause (slotClause 0)) (negClause (slotClause 1)))
            (Code.cons (Code.append (negClause (slotClause 0)) (negClause (slotClause 2)))
              (Code.cons (Code.append (negClause (slotClause 1)) (negClause (slotClause 2)))
                (Code.cons (Code.append (slotClause 0) (negClause dClause))
                  (Code.cons (Code.append (slotClause 1) (negClause dClause))
                    (Code.cons (Code.append (slotClause 2) (negClause dClause))
                      (.const (.list ClauseTy) []))))))))))

/-- The constructed formula: ten clauses per source clause, clause by clause. -/
def formulaCode : Code SatTy SatTy :=
  .comp .listEnum (.comp (.listMap blockCode) .listJoin)

/-- The threshold: seven per source clause, or one more — above the largest
attainable count, hence unreachable — on the inputs the slots do not cover. -/
def thresholdCode : Code SatTy .nat :=
  .branch (widthsOkTest 3)
    (Code.mul (.const .nat 7) .listLen)
    (.comp (.pair (Code.mul (.const .nat 7) .listLen) (.const .nat 1)) .natAdd)

end MaxSatCode

open MaxSatCode in
/-- 3SAT → MAX 2SAT as a program of the builder language. By the generic theorem
it is polynomial-cost and polynomial-size with no further proof. -/
def sat3ToMaxSat2Code : Code SatTy MaxSatTy := .pair formulaCode thresholdCode

/-! ## Evaluation tests

Three inputs, chosen for the branches: a unit clause (where two of the three
slots re-read position zero), a full three-literal clause, and the empty clause
(where every slot falls back on the fresh literal and the threshold is raised).
Note in the first that the gadget's `a`, `b`, `c` are the *same* literal three
times — the paper's duplication, done positionally. -/

/-- A unit clause `(x₀)`: the three slots all read it, and the threshold is
seven. -/
example : sat3ToMaxSat2Code.eval [[(0, true)]] =
    ([[(0, true)], [(0, true)], [(0, true)], [(1, true)],
      [(0, false), (0, false)], [(0, false), (0, false)], [(0, false), (0, false)],
      [(0, true), (1, false)], [(0, true), (1, false)], [(0, true), (1, false)]], 7) := by
  rfl

/-- A three-literal clause: the three slots read the three literals, and the
labels are doubled against the fresh variable's odd label. -/
example : sat3ToMaxSat2Code.eval [[(0, true), (1, false), (2, true)]] =
    ([[(0, true)], [(2, false)], [(4, true)], [(1, true)],
      [(0, false), (2, true)], [(0, false), (4, false)], [(2, true), (4, false)],
      [(0, true), (1, false)], [(2, false), (1, false)], [(4, true), (1, false)]], 7) := by
  rfl

/-- The empty clause: every slot falls back on the fresh literal, and the
threshold is raised to eight, above anything attainable. -/
example : sat3ToMaxSat2Code.eval [[]] =
    ([[(1, true)], [(1, true)], [(1, true)], [(1, true)],
      [(1, false), (1, false)], [(1, false), (1, false)], [(1, false), (1, false)],
      [(1, true), (1, false)], [(1, true), (1, false)], [(1, true), (1, false)]], 8) := by
  rfl

end Cert
end Hardness

import HardnessReductions.Logic.OneInThree3Sat.FalseBlock.Code

/-!
# 3SAT → ONE-IN-THREE 3SAT as a certified program

The chain gadget of `sat3ToOneInThree3Sat`, expressed as a `Code` program over
concrete instances. By the generic theorem (`Code.cost_size_le_polyBound`) it
is polynomial-cost and polynomial-size with no further proof.

The construction is flat — a fixed forcing block, then three clauses per input
clause, no recursion and no scan — so only two things have to be arranged.

*Padding and negation.* Two of the three emitted clauses read a padded literal
*negated*. `padLit` (`Sat/Encoding.lean`) returns the padded literal as a
one-element clause, so flipping its polarity is a `listMap` over that clause
and the result is still ready to be concatenated.

*Numbers instead of tags.* The mathematical layer names the fresh variables
`(none, u)` (the forcing block) and `(some i, u)` (clause `i`'s chain); a
concrete instance carries `ℕ` labels only. Original variables are doubled and
the tags take odd labels — `2u + 1` for the block, so `1, 3, 5, 7`, and
`8i + 2u + 9` for clause `i`, so `9, 11, 13, 15` for the first clause. Parity
separates the fresh labels from the original ones and the two blocks of odd
labels do not meet; the naming map is injective, which is all the adequacy
proof asks (`Adequacy.lean`).
-/

namespace Hardness
namespace Cert

namespace OneCode

/-! ### Labels -/

/-- The label of clause `i`'s chain variable with tag `u`. The blocks of four
are laid end to end above the forcing block's own (`FalseBlock/Code.lean`). -/
def freshLabel (i u : ℕ) : ℕ := 8 * i + (2 * u + 9)

/-! ### The pieces of one emitted clause -/

/-- The global variable's literal `(1, true)`, as a one-element clause: the
program's stand-in for the constant `false`. -/
def sLit : Code (.pair ClauseTy .nat) ClauseTy := .const ClauseTy [(globalLabel 0, true)]

/-- Flip the polarity of the literals of a one-element clause. -/
def negLits (p : Code (.pair ClauseTy .nat) ClauseTy) : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp p (.listMap (.pair .fst (.comp .snd .boolNot)))

/-- The chain variable with tag `u` of the clause being processed, as a
one-element clause. -/
def freshLit (u : ℕ) : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp
    (.pair (Code.add (Code.mul (.const .nat 8) .snd) (.const .nat (2 * u + 9)))
      (.const .bool true))
    .listSingle

/-- The three emitted clauses, given three programs producing the padded
literals: `ONE(¬u, a, b)`, `ONE(v, b, c)`, `ONE(¬w, c, d)`. Both branches of
`oneClauseCode` are this, and differ only in what they pass. -/
def gadgetOf (p₀ p₁ p₂ : Code (.pair ClauseTy .nat) ClauseTy) :
    Code (.pair ClauseTy .nat) (.list ClauseTy) :=
  Code.cons (Code.append (negLits p₀) (Code.append (freshLit 0) (freshLit 1)))
    (Code.cons (Code.append p₁ (Code.append (freshLit 1) (freshLit 2)))
      (.comp (Code.append (negLits p₂) (Code.append (freshLit 2) (freshLit 3)))
        .listSingle))

/-- The gadget on one indexed clause. A clause of width at most three is padded
position by position; a wider one — a no-instance of the source problem, whose
first three literals must not be allowed to speak for it — collapses to the
constant triple, whose chain is unsatisfiable once the forcing block has held
the global variable false. -/
def oneClauseCode : Code (.pair ClauseTy .nat) (.list ClauseTy) :=
  .branch (.comp (.pair (.comp .fst .listLen) (.const .nat 3)) .natLe)
    (gadgetOf (padLit (globalLabel 0, true) 0) (padLit (globalLabel 0, true) 1)
      (padLit (globalLabel 0, true) 2))
    (gadgetOf sLit sLit sLit)

end OneCode

open OneCode in
/-- 3SAT → ONE-IN-THREE 3SAT as a program of the builder language: the forcing
block, then three clauses per clause. -/
def oneCode : Code SatTy SatTy :=
  Code.append (.const SatTy blockConst)
    (.comp .listEnum (.comp (.listMap oneClauseCode) .listJoin))

/-- A full-width clause `(x₀ ∨ x₁ ∨ ¬x₂)` becomes the chain
`ONE(¬x₀, a, b)`, `ONE(x₁, b, c)`, `ONE(x₂, c, d)`, with the original labels
doubled and clause `0`'s chain labelled `9, 11, 13, 15` — under the forcing
block, whose three clauses come first. -/
example : oneCode.eval [[(0, true), (1, true), (2, false)]] =
    [[(1, true), (3, true), (5, true)], [(1, true), (3, true), (7, true)],
     [(3, true), (5, true), (7, true)],
     [(0, false), (9, true), (11, true)], [(2, true), (11, true), (13, true)],
     [(4, true), (13, true), (15, true)]] := by rfl

/-- A short clause is padded with the global variable's literal, which the
forcing block holds false. -/
example : oneCode.eval [[(0, true)]] =
    [[(1, true), (3, true), (5, true)], [(1, true), (3, true), (7, true)],
     [(3, true), (5, true), (7, true)],
     [(0, false), (9, true), (11, true)], [(1, true), (11, true), (13, true)],
     [(1, false), (13, true), (15, true)]] := by rfl

/-- The empty clause is padded all the way: every padded literal is the global
one, and its chain is then unsatisfiable. -/
example : oneCode.eval [[]] =
    [[(1, true), (3, true), (5, true)], [(1, true), (3, true), (7, true)],
     [(3, true), (5, true), (7, true)],
     [(1, false), (9, true), (11, true)], [(1, true), (11, true), (13, true)],
     [(1, false), (13, true), (15, true)]] := by rfl

/-- A wide clause is *not* truncated — it collapses to the same unsatisfiable
chain as the empty clause, which is what makes the width restriction of the
source reflected rather than merely preserved. -/
example : oneCode.eval [[(0, true), (1, true), (2, true), (3, true)]] =
    [[(1, true), (3, true), (5, true)], [(1, true), (3, true), (7, true)],
     [(3, true), (5, true), (7, true)],
     [(1, false), (9, true), (11, true)], [(1, true), (11, true), (13, true)],
     [(1, false), (13, true), (15, true)]] := by rfl

/-- Chains of distinct clauses are distinct: the second clause's chain is
labelled `17, 19, 21, 23`, so the two copies do not interfere. -/
example : oneCode.eval [[(0, true)], [(0, true)]] =
    [[(1, true), (3, true), (5, true)], [(1, true), (3, true), (7, true)],
     [(3, true), (5, true), (7, true)],
     [(0, false), (9, true), (11, true)], [(1, true), (11, true), (13, true)],
     [(1, false), (13, true), (15, true)],
     [(0, false), (17, true), (19, true)], [(1, true), (19, true), (21, true)],
     [(1, false), (21, true), (23, true)]] := by rfl

end Cert
end Hardness

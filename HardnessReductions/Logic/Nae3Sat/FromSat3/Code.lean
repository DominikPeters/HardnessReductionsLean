import HardnessReductions.Logic.Sat.Encoding

/-!
# 3SAT → NAE3SAT as a certified program

The two-clause gadget of `sat3ToNae3Sat`, expressed as a `Code` program over
concrete instances. By the generic theorem (`Code.cost_size_le_polyBound`) it
is polynomial-cost and polynomial-size with no further proof.

The construction is flat — two clauses per clause, no recursion and no scan —
so only two things have to be arranged.

*Padding, in a language without indexing.* `nthLit` returns the literal at a
position as a *one-element list*, empty when the position is out of range
(`Sat/Encoding.lean`). Appending the default and reading position `0` of the
result is therefore exactly `List.getD`, and that is all `padLit` is. The
one-element-list shape is then reused verbatim: an emitted clause is the
concatenation of three such lists.

*Numbers instead of tags.* The mathematical layer names the fresh variables
`Sum.inr none` (global) and `Sum.inr (some i)` (clause `i`); a concrete
instance carries `ℕ` labels only. Original variables are doubled, the global
variable is `1`, and clause `i`'s variable is `2 * i + 3` — parity separates
the fresh labels from the original ones, and `1` from `2 * i + 3` by size. No
pairing function is needed here, the tag space being one-dimensional; the
naming map is injective, which is all the adequacy proof asks
(`Adequacy.lean`).
-/

namespace Hardness
namespace Cert

namespace Nae3Code

/-! ### The pieces of one emitted clause -/

/-- The global variable's literal `(1, true)`, as a one-element clause: the
program's stand-in for the constant `false`. -/
def sLit : Code (.pair ClauseTy .nat) ClauseTy := .const ClauseTy [(1, true)]

/-- The `k`-th literal of the clause, doubled, falling back on the global
variable's literal when the clause is shorter — the language's `getD`, built
from `nthLit` and a default. -/
def padLit (k : ℕ) : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp
    (.pair (Code.append (.comp (.pair .fst (.const .nat k)) nthLit) sLit)
      (.const .nat 0))
    Code.listNth

/-- The clause's own fresh variable with the given polarity, as a one-element
clause: the odd label `2 * i + 3`. -/
def aLit (b : Bool) : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp
    (.pair (Code.add (Code.mul (.const .nat 2) .snd) (.const .nat 3))
      (.const .bool b))
    .listSingle

/-- The two emitted clauses, given three programs producing the padded
literals: `[u, v, a]` and `[¬a, w, s]`. Both branches of `naeClauseCode` are
this, and differ only in what they pass. -/
def gadgetOf (p₀ p₁ p₂ : Code (.pair ClauseTy .nat) ClauseTy) :
    Code (.pair ClauseTy .nat) (.list ClauseTy) :=
  Code.cons (Code.append p₀ (Code.append p₁ (aLit true)))
    (.comp (Code.append (aLit false) (Code.append p₂ sLit)) .listSingle)

/-- The gadget on one indexed clause. A clause of width at most three is padded
position by position; a wider one — a no-instance of the source problem, whose
first three literals must not be allowed to speak for it — collapses to the
constant triple, whose gadget is unsatisfiable. -/
def naeClauseCode : Code (.pair ClauseTy .nat) (.list ClauseTy) :=
  .branch (.comp (.pair (.comp .fst .listLen) (.const .nat 3)) .natLe)
    (gadgetOf (padLit 0) (padLit 1) (padLit 2))
    (gadgetOf sLit sLit sLit)

end Nae3Code

open Nae3Code in
/-- 3SAT → NAE3SAT as a program of the builder language: two clauses per
clause, concatenated. -/
def naeCode : Code SatTy SatTy :=
  .comp .listEnum (.comp (.listMap naeClauseCode) .listJoin)

/-- A full-width clause `(x₀ ∨ x₁ ∨ ¬x₂)` becomes `NAE(x₀, x₁, a₀)` and
`NAE(¬a₀, ¬x₂, s)`, with the original labels doubled, the global variable
labelled `1` and clause `0`'s variable labelled `2 * 0 + 3 = 3`. -/
example : naeCode.eval [[(0, true), (1, true), (2, false)]] =
    [[(0, true), (2, true), (3, true)], [(3, false), (4, false), (1, true)]] := by rfl

/-- A short clause is padded with the global variable's literal, which the
intended assignment holds false: `(x₀)` becomes `NAE(x₀, s, a₀)` and
`NAE(¬a₀, s, s)`. -/
example : naeCode.eval [[(0, true)]] =
    [[(0, true), (1, true), (3, true)], [(3, false), (1, true), (1, true)]] := by rfl

/-- The empty clause is padded all the way: every literal is the global one,
and no assignment can meet both demands. -/
example : naeCode.eval [[]] =
    [[(1, true), (1, true), (3, true)], [(3, false), (1, true), (1, true)]] := by rfl

/-- A wide clause is *not* truncated — it collapses to the same unsatisfiable
gadget as the empty clause, which is what makes the width restriction of the
source reflected rather than merely preserved. -/
example : naeCode.eval [[(0, true), (1, true), (2, true), (3, true)]] =
    [[(1, true), (1, true), (3, true)], [(3, false), (1, true), (1, true)]] := by rfl

/-- Fresh variables of distinct clauses are distinct: the same clause twice
gets the labels `3` and `5`, so the two copies do not interfere. -/
example : naeCode.eval [[(0, true), (1, true), (2, false)],
    [(0, true), (1, true), (2, false)]] =
    [[(0, true), (2, true), (3, true)], [(3, false), (4, false), (1, true)],
     [(0, true), (2, true), (5, true)], [(5, false), (4, false), (1, true)]] := by rfl

end Cert
end Hardness

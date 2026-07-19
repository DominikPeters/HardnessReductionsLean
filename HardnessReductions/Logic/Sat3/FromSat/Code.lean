import HardnessReductions.Logic.Sat.Encoding

/-!
# SAT → 3SAT as a certified program

The clause-splitting reduction of `satTo3Sat`, expressed as a `Code` program
over concrete instances. By the generic theorem
(`Code.cost_size_le_polyBound`) it is polynomial-cost and polynomial-size with
no further proof.

Two things have to be arranged to bring the construction into the language.

*Enumeration instead of recursion.* `chainSplit` is a structural recursion,
which `Code` cannot express. Its closed form (`splitClause_eq`) describes the
same output positionally — one emitted clause per interior position of the
clause — and that is what `posClause` builds, position by position, with the
keep-or-drop idiom discarding the two end positions.

*Numbers instead of tags.* The mathematical layer names the chain variables
`Sum.inr (i, k)`; a concrete instance has only `ℕ` labels. Original variables
are doubled and chain variables are odd, so the two families cannot collide,
and `Code.natPair` keeps distinct `(i, k)` apart. The naming map is injective,
which is all the adequacy proof asks of it (`Adequacy.lean`).

Reading the first and last literal of a clause needs a word of explanation:
the language has no indexing primitive, so `nthLit` filters the *enumerated*
clause down to the wanted position and returns the result as a one-element
list — which is also exactly the shape in which the emitted clause wants it.
-/

namespace Hardness
namespace Cert

/-- The environment of the per-position map: the clause index and width, and
the clause's first and last literals as one-element lists. -/
abbrev SplitEnvTy : Ty := .pair (.pair .nat .nat) (.pair ClauseTy ClauseTy)

/-- The input of the per-position map: the environment and an enumerated
literal `(literal, position)`. -/
abbrev PosTy : Ty := .pair SplitEnvTy (.pair LitTy .nat)

namespace Split3Code

/-! ### Labels -/

/-- The concrete label of an original variable: doubling. Original labels are
even and chain labels odd, so no gadget variable can collide with an input
one however the input is labelled. -/
def embedLit : Code LitTy LitTy :=
  .pair (.comp (.pair (.const .nat 2) .fst) .natMul) .snd

/-- The concrete label of the chain variable `(i, k)` of the mathematical
layer: the odd number `2 * ⟨i, k⟩ + 1`, for `Nat.pair`'s injective `⟨·, ·⟩`. -/
def chainVar : Code (.pair .nat .nat) .nat :=
  .comp (.pair (.comp (.pair (.const .nat 2) Code.natPair) .natMul) (.const .nat 1)) .natAdd

/-! ### Reading a literal at a position -/

/-- Keep an enumerated literal exactly when its position is the index carried
in the environment. -/
def keepIdx : Code (.pair .nat (.pair LitTy .nat)) (.list (.pair LitTy .nat)) :=
  .branch (.comp (.pair (.comp .snd .snd) .fst) .natEq)
    (.comp .snd .listSingle) (.const (.list (.pair LitTy .nat)) [])

/-- The `k`-th literal of a clause, embedded, as a one-element list — empty if
`k` is out of range. There is no indexing primitive in the language: the
enumeration is filtered down to the wanted position instead. -/
def nthLit : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp (.pair .snd (.comp .fst .listEnum))
    (.comp (.comp (.listMapEnv keepIdx) .listJoin) (.listMap (.comp .fst embedLit)))

/-! ### Accessors of the per-position map -/

/-- The clause index. -/
def envIdx : Code PosTy .nat := .comp .fst (.comp .fst .fst)

/-- The clause width. -/
def envLen : Code PosTy .nat := .comp .fst (.comp .fst .snd)

/-- The clause's first literal, as a one-element list. -/
def envFirst : Code PosTy ClauseTy := .comp .fst (.comp .snd .fst)

/-- The clause's last literal, as a one-element list. -/
def envLast : Code PosTy ClauseTy := .comp .fst (.comp .snd .snd)

/-- The literal at the current position. -/
def posLit : Code PosTy LitTy := .comp .snd .fst

/-- The current position. -/
def posIdx : Code PosTy .nat := .comp .snd .snd

/-! ### The clause emitted at one position -/

/-- The chain literal with chain index computed by `k` and the given polarity,
as a one-element clause. -/
def chainLit (k : Code PosTy .nat) (b : Bool) : Code PosTy ClauseTy :=
  .comp (.pair (.comp (.pair envIdx k) chainVar) (.const .bool b)) .listSingle

/-- The interior positions — every position but the first and the last — are
the ones that emit a clause. -/
def keep : Code PosTy .bool :=
  .comp (.pair (.comp (.pair (.const .nat 1) posIdx) .natLe)
               (.comp (.pair (.comp (.pair posIdx (.const .nat 2)) .natAdd) envLen) .natLe))
    .boolAnd

/-- The literal the emitted clause starts with: the clause's own first literal
at the first interior position, the previous chain variable afterwards. -/
def headPart : Code PosTy ClauseTy :=
  .branch (.comp (.pair posIdx (.const .nat 1)) .natEq) envFirst
    (chainLit (.comp (.pair posIdx (.const .nat 1)) .natSub) false)

/-- The literal the emitted clause ends with: the clause's own last literal at
the last interior position, the current chain variable before that. -/
def tailPart : Code PosTy ClauseTy :=
  .branch (.comp (.pair (.comp (.pair posIdx (.const .nat 2)) .natAdd) envLen) .natEq)
    envLast (chainLit posIdx true)

/-- The clause emitted at one position, as a list of clauses: a singleton at
interior positions and empty at the two ends (the keep-or-drop idiom). -/
def posClause : Code PosTy (.list ClauseTy) :=
  .branch keep
    (.comp (.pair headPart (Code.cons (.comp posLit embedLit) tailPart))
      (.comp .listAppend .listSingle))
    (.const (.list ClauseTy) [])

/-! ### Splitting one clause -/

/-- The environment for splitting the clause `d` with index `i`. -/
def splitEnv : Code (.pair ClauseTy .nat) SplitEnvTy :=
  .pair (.pair .snd (.comp .fst .listLen))
    (.pair (.comp (.pair .fst (.const .nat 0)) nthLit)
      (.comp (.pair .fst (.comp (.pair (.comp .fst .listLen) (.const .nat 1)) .natSub)) nthLit))

/-- Split one indexed clause. Clauses of width at most two are already narrow
enough and are kept (relabelled) as they are; wider ones are replaced by the
chain, one clause per interior position. -/
def splitClauseCode : Code (.pair ClauseTy .nat) (.list ClauseTy) :=
  .branch (.comp (.pair (.comp .fst .listLen) (.const .nat 2)) .natLe)
    (.comp (.comp .fst (.listMap embedLit)) .listSingle)
    (.comp (.pair splitEnv (.comp .fst .listEnum))
      (.comp (.listMapEnv posClause) .listJoin))

end Split3Code

open Split3Code in
/-- SAT → 3SAT as a program of the builder language: split every clause,
concatenate the results. -/
def split3Code : Code SatTy SatTy :=
  .comp .listEnum (.comp (.listMap splitClauseCode) .listJoin)

/-- A narrow clause is kept, with its labels doubled: `(x₀ ∨ ¬x₁)`. -/
example : split3Code.eval [[(0, true), (1, false)]] = [[(0, true), (2, false)]] := by rfl

/-- The empty clause is kept — it is already narrow, and unsatisfiable on both
sides. -/
example : split3Code.eval [[]] = [[]] := by rfl

/-- The first genuine split: `(x₀ ∨ x₁ ∨ x₂ ∨ x₃)` becomes
`(x₀ ∨ x₁ ∨ y) ∧ (¬y ∨ x₂ ∨ x₃)`, with the single chain variable named
`2 * ⟨0, 1⟩ + 1 = 3` and the original labels doubled. -/
example : split3Code.eval [[(0, true), (1, true), (2, true), (3, true)]] =
    [[(0, true), (2, true), (3, true)], [(3, false), (4, true), (6, true)]] := by rfl

/-- Chain variables of distinct clauses are distinct: the same wide clause
twice gets the chain variables `2 * ⟨0, 1⟩ + 1 = 3` and `2 * ⟨1, 1⟩ + 1 = 7`,
so the two copies do not interfere. -/
example : split3Code.eval [[(0, true), (1, true), (2, true), (3, true)],
    [(0, true), (1, true), (2, true), (3, true)]] =
    [[(0, true), (2, true), (3, true)], [(3, false), (4, true), (6, true)],
     [(0, true), (2, true), (7, true)], [(7, false), (4, true), (6, true)]] := by rfl

end Cert
end Hardness

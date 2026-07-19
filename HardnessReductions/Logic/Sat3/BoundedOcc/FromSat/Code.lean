import HardnessReductions.Logic.Sat.Encoding
import HardnessReductions.Logic.Sat3.FromSat.Code

/-!
# SAT → bounded-occurrence 3SAT as a certified program

The three-stage pipeline of `satToSat3Occ3`, expressed over concrete
instances: `split3Code` (the certified SAT → 3SAT program), a padding stage
normalizing widths into `[2, 3]`, and a relabeling stage giving every literal
position its own fresh variable chained by implication cycles. By the generic
theorem (`Code.cost_size_le_polyBound`) the composite is polynomial-cost and
polynomial-size with no further proof.

The label schemes, stage by stage (each stage treats its input as an
arbitrary concrete instance, so the schemes do not interact):

* *Padding* uses the shared doubling/odd scheme of `Sat/Encoding.lean`:
  original variables are doubled, the four fresh gadget variables of the
  clause indexed `i` get the odd labels `2 * ⟨i, t⟩ + 1`.
* *Relabeling* emits a formula whose variables are all fresh — the
  occurrences of its input — so no parity split is needed: the occurrence
  `(i, j)` is realized as `⟨i, j⟩` by `Code.natPair` directly.

Two enumerations do the work `Code` cannot do by recursion: `List.dedup` is
the derived `Code.dedupBy` (keep a position iff its value never recurs
later), and the cyclic successor `(p + 1) % k` is a branch, `Code` having no
modular arithmetic — the closed form `val_finRotate` is what the adequacy
proof matches it against.
-/

namespace Hardness
namespace Cert

namespace Occ3Code

/-! ### Stage 2: padding widths into `[2, 3]` -/

/-- The embedded input clause: labels doubled. -/
def embedded : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp .fst (.listMap embedLit)

/-- The fresh gadget variable `t` of the clause whose index rides in the
input: the odd label `2 * ⟨i, t⟩ + 1`. -/
def gadVar (t : ℕ) : Code (.pair ClauseTy .nat) .nat :=
  .comp (.pair .snd (.const .nat t)) oddVar

/-- The literal `(z t, b)`. -/
def gadLit (t : ℕ) (b : Bool) : Code (.pair ClauseTy .nat) LitTy :=
  .pair (gadVar t) (.const .bool b)

/-- A two-literal clause over the gadget variables. -/
def gadClause (t₁ : ℕ) (b₁ : Bool) (t₂ : ℕ) (b₂ : Bool) :
    Code (.pair ClauseTy .nat) ClauseTy :=
  Code.cons (gadLit t₁ b₁) (.comp (gadLit t₂ b₂) .listSingle)

/-- The six-clause unsatisfiable 2-CNF replacing an empty clause: the
implication cycle `z 0 → z 1 → z 2 → z 3 → z 0`, `z 0 ∨ z 1` and
`¬z 2 ∨ ¬z 3` — the concrete face of `unsatGadget`. -/
def gadget : Code (.pair ClauseTy .nat) (.list ClauseTy) :=
  Code.cons (gadClause 0 false 1 true)
    (Code.cons (gadClause 1 false 2 true)
      (Code.cons (gadClause 2 false 3 true)
        (Code.cons (gadClause 3 false 0 true)
          (Code.cons (gadClause 0 true 1 true)
            (.comp (gadClause 2 false 3 false) .listSingle)))))

/-- The embedded clause with the fresh variable `z 0` appended at polarity
`b` — the padding of a unit clause emits this at both polarities. -/
def padUnit (b : Bool) : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp (.pair embedded (.comp (gadLit 0 b) .listSingle)) .listAppend

/-- Pad one indexed clause into widths `[2, 3]`: the empty clause becomes the
gadget, a unit clause is emitted twice with a fresh variable of both
polarities, anything longer is kept (labels doubled). -/
def padClauseCode : Code (.pair ClauseTy .nat) (.list ClauseTy) :=
  .branch (.comp (.pair (.comp .fst .listLen) (.const .nat 0)) .natEq)
    gadget
    (.branch (.comp (.pair (.comp .fst .listLen) (.const .nat 1)) .natEq)
      (Code.cons (padUnit true) (.comp (padUnit false) .listSingle))
      (.comp embedded .listSingle))

/-- Stage 2: pad every clause. -/
def padCode : Code SatTy SatTy :=
  .comp .listEnum (.comp (.listMap padClauseCode) .listJoin)

/-! ### Stage 3: relabeling with equality cycles -/

/-- An occurrence record: the pair `(clause index, position)` naming the
occurrence, and the literal sitting there. -/
abbrev OccRecTy : Ty := .pair (.pair .nat .nat) LitTy

/-- The label realizing an occurrence record's name: `⟨i, j⟩`. -/
def recName : Code OccRecTy .nat := .comp .fst Code.natPair

/-- Build the record of one enumerated literal, the clause index riding in
the environment. -/
def mkRec : Code (.pair .nat (.pair LitTy .nat)) OccRecTy :=
  .pair (.pair .fst (.comp .snd .snd)) (.comp .snd .fst)

/-- The occurrence records of one indexed clause. -/
def perClause : Code (.pair ClauseTy .nat) (.list OccRecTy) :=
  .comp (.pair .snd (.comp .fst .listEnum)) (.listMapEnv mkRec)

/-- All occurrence records of the input, clause by clause. -/
def occRecs : Code SatTy (.list OccRecTy) :=
  .comp .listEnum (.comp (.listMap perClause) .listJoin)

/-- The home literal of one enumerated literal: its occurrence's fresh
variable, at the literal's own polarity. -/
def homeLit : Code (.pair .nat (.pair LitTy .nat)) LitTy :=
  .pair (.comp (.pair .fst (.comp .snd .snd)) Code.natPair) (.comp .snd (.comp .fst .snd))

/-- The home clause of one indexed clause: every literal renamed to its own
fresh variable. -/
def homeClauseCode : Code (.pair ClauseTy .nat) ClauseTy :=
  .comp (.pair .snd (.comp .fst .listEnum)) (.listMapEnv homeLit)

/-- The home clauses. -/
def homesCode : Code SatTy SatTy :=
  .comp .listEnum (.listMap homeClauseCode)

/-- The variables of the input, one entry per occurrence. -/
def varsCode : Code SatTy (.list .nat) :=
  .comp occRecs (.listMap (.comp .snd .fst))

/-- Keep an occurrence record exactly when it carries the variable in the
environment. -/
def keepVar : Code (.pair .nat OccRecTy) (.list OccRecTy) :=
  .branch (.comp (.pair (.comp .snd (.comp .snd .fst)) .fst) .natEq)
    (.comp .snd .listSingle) (.const (.list OccRecTy) [])

/-- The records carrying the variable `u` (second input), filtered from all
records (first input) — the concrete `occsOf`. -/
def osuCode : Code (.pair (.list OccRecTy) .nat) (.list OccRecTy) :=
  .comp (.pair .snd .fst) (.comp (.listMapEnv keepVar) .listJoin)

/-- The successor. -/
def succCode : Code .nat .nat := .comp (.pair .id (.const .nat 1)) .natAdd

/-- The cyclic successor of the enumerated position: `p + 1`, wrapping to `0`
at the end of the list riding in the environment — `(p + 1) % k` as a branch
(`val_finRotate`). -/
def nxtIdx : Code (.pair (.list OccRecTy) (.pair OccRecTy .nat)) .nat :=
  .branch (.comp (.pair (.comp (.comp .snd .snd) succCode) (.comp .fst .listLen)) .natEq)
    (.const .nat 0)
    (.comp (.comp .snd .snd) succCode)

/-- The cycle clause of one enumerated occurrence record: its own fresh
variable negatively, the cyclically next record's positively. The next record
is read off by `Code.listNth`, which returns it as a one-element list — the
shape the clause wants. -/
def cyclePos : Code (.pair (.list OccRecTy) (.pair OccRecTy .nat)) ClauseTy :=
  Code.cons (.pair (.comp (.comp .snd .fst) recName) (.const .bool false))
    (.comp (.pair .fst nxtIdx)
      (.comp Code.listNth (.listMap (.pair recName (.const .bool true)))))

/-- The cycle clauses of the variable `u` (second input), against all
occurrence records (first input): filter down to `u`'s records, then chain
successive fresh variables cyclically. -/
def cycleOfCode : Code (.pair (.list OccRecTy) .nat) (.list ClauseTy) :=
  .comp (.pair osuCode (.comp osuCode .listEnum)) (.listMapEnv cyclePos)

/-- All cycle clauses: one block per *distinct* variable of the input —
`Code.dedupBy` computing the `List.dedup` of the mathematical layer's
`cnfVars`. -/
def cyclesCode : Code SatTy SatTy :=
  .comp (.pair occRecs (.comp varsCode (Code.dedupBy .natEq)))
    (.comp (.listMapEnv cycleOfCode) .listJoin)

/-- Stage 3: the home clauses followed by the cycle clauses. -/
def rlcCode : Code SatTy SatTy :=
  .comp (.pair homesCode cyclesCode) .listAppend

end Occ3Code

open Occ3Code in
/-- SAT → bounded-occurrence 3SAT as a program of the builder language:
split clauses to width at most three, pad the widths into `[2, 3]`, then give
every literal position its own variable with equality cycles. -/
def occ3Code : Code SatTy SatTy :=
  .comp split3Code (.comp padCode rlcCode)

/-! ### The stages exercised

Gadget labels of clause `0`: `z t = 2 * ⟨0, t⟩ + 1`, so `z 0, …, z 3` are
`1, 3, 9, 19`. -/

/-- The empty clause becomes the six-clause unsatisfiable gadget. -/
example : Occ3Code.padCode.eval [[]] =
    [[(1, false), (3, true)], [(3, false), (9, true)], [(9, false), (19, true)],
     [(19, false), (1, true)], [(1, true), (3, true)], [(9, false), (19, false)]] := by rfl

/-- A unit clause is emitted at both polarities of a fresh variable. -/
example : Occ3Code.padCode.eval [[(2, true)]] =
    [[(4, true), (1, true)], [(4, true), (1, false)]] := by rfl

/-- A two-literal clause is kept, labels doubled. -/
example : Occ3Code.padCode.eval [[(0, true), (1, false)]] = [[(0, true), (2, false)]] := by
  rfl

/-- Relabeling a clause using one variable twice: the home clause renames the
two positions to `⟨0,0⟩ = 0` and `⟨0,1⟩ = 1`, and the one cycle forces the two
fresh copies equal. -/
example : Occ3Code.rlcCode.eval [[(5, true), (5, false)]] =
    [[(0, true), (1, false)], [(0, false), (1, true)], [(1, false), (0, true)]] := by rfl

/-- The pipeline end to end; singleton cycles are the degenerate one-clause
chains `¬x ∨ x`. -/
example : occ3Code.eval [[(0, true), (1, false)]] =
    [[(0, true), (1, false)], [(0, false), (0, true)], [(1, false), (1, true)]] := by rfl

end Cert
end Hardness

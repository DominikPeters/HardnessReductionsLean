import HardnessReductions.Cert.Bridge
import HardnessReductions.Problems.Sat

/-!
# SAT → Clique as a certified program

The gadget stress test for the builder language: the occurrence-graph
construction of `satToClique`, expressed as a `Code` program over concrete
instances. Vertices are the literal occurrences of the formula in
clause-by-clause order (labels irrelevant under the positions-as-vertices
decoding); edges join the global indices of non-conflicting occurrences of
distinct clauses; the threshold is the number of clauses.

This file establishes *expressibility* (the program, with evaluation tests);
the adequacy proof connecting it to the abstract `satisfiable_iff_exists_clique`
theorem — i.e. `CertifiedReduction Concrete.SAT Concrete.CLIQUE` — is the next
work item.
-/

namespace Hardness
namespace Cert

/-- Concrete SAT instances: a formula is a list of clauses; a clause is a list
of literals `(variable label, polarity)`. Every input is well-formed. -/
abbrev SatTy : Ty := .list (.list (.pair .nat .bool))

/-- The concrete literal type: `(variable label, polarity)`. -/
abbrev LitTy : Ty := .pair .nat .bool

/-- A concrete occurrence: `(clause index, literal)`. -/
abbrev OccTy : Ty := .pair .nat LitTy

/-- An occurrence together with its global index. -/
abbrev EOccTy : Ty := .pair OccTy .nat

/-- Decode a concrete SAT instance: variables are their labels. Total — any
list of lists of labelled literals is a CNF formula over `ℕ`. -/
def decodeSat (x : SatTy.denote) : SatInstance where
  V := ℕ
  φ := x.map (List.map fun p ↦ ⟨p.1, p.2⟩)

namespace Concrete

/-- SAT on concrete instances. -/
def SAT : Problem SatTy.denote := Hardness.SAT.comap decodeSat

end Concrete

namespace SatCliqueCode

/-! Accessor programs on indexed occurrences `((i, (v, b)), g)`. -/

/-- The clause index of an indexed occurrence. -/
def clauseIdx : Code EOccTy .nat := .comp .fst .fst

/-- The variable label of an indexed occurrence. -/
def litVar : Code EOccTy .nat := .comp .fst (.comp .snd .fst)

/-- The polarity of an indexed occurrence. -/
def litPol : Code EOccTy .bool := .comp .fst (.comp .snd .snd)

/-- The global index of an indexed occurrence. -/
def globalIdx : Code EOccTy .nat := .snd

/-- Run an accessor on the first component of a candidate pair. -/
def onFst (c : Code EOccTy τ) : Code (.pair EOccTy EOccTy) τ := .comp .fst c

/-- Run an accessor on the second component of a candidate pair. -/
def onSnd (c : Code EOccTy τ) : Code (.pair EOccTy EOccTy) τ := .comp .snd c

/-- The two occurrences carry conflicting literals: same variable, opposite
polarity. -/
def conflicts : Code (.pair EOccTy EOccTy) .bool :=
  .comp (.pair (.comp (.pair (onFst litVar) (onSnd litVar)) .natEq)
               (.comp (.pair (onFst litPol) (onSnd litPol)) Code.boolNe)) .boolAnd

/-- The adjacency test of the occurrence graph: different clauses and
non-conflicting literals. -/
def adjacent : Code (.pair EOccTy EOccTy) .bool :=
  .comp (.pair (.comp (.pair (onFst clauseIdx) (onSnd clauseIdx)) Code.natNe)
               (.comp conflicts .boolNot)) .boolAnd

/-- Attach the clause index to every literal of one enumerated clause. -/
def occsOfClause : Code (.pair (.list LitTy) .nat) (.list OccTy) :=
  .comp (.pair .snd .fst) (.listMapEnv .id)

/-- All occurrences of the formula, in clause-by-clause order. Their positions
in this list are the vertices of the output graph. -/
def occs : Code SatTy (.list OccTy) :=
  .comp .listEnum (.comp (.listMap occsOfClause) .listJoin)

/-- The edge list: global-index pairs of adjacent occurrences. -/
def edges : Code (.list OccTy) (.list (.pair .nat .nat)) :=
  .comp .listEnum
    (.comp (.pair .id .id)
      (.comp Code.cross
        (.comp (.listFilter adjacent)
          (.listMap (.pair (onFst globalIdx) (onSnd globalIdx))))))

end SatCliqueCode

open SatCliqueCode in
/-- SAT → CLIQUE as a program of the builder language. By the generic theorem
it is polynomial-cost and polynomial-size with no further proof. -/
def satToCliqueCode : Code SatTy GraphTy :=
  .comp (.pair occs .listLen)
    (.pair (.comp .fst (.listMap (.const .nat 0)))
      (.pair (.comp .fst edges) .snd))

/-- `(x₁) ∧ (¬x₁)`: two occurrences, conflicting, so no edges — the decoded
graph has no 2-clique, matching unsatisfiability. -/
example : satToCliqueCode.eval [[(0, true)], [(0, false)]] = ([0, 0], ([], 2)) := by
  rfl

/-- `(x₁) ∧ (x₂)`: two compatible occurrences in distinct clauses — one edge
(in both index orders), giving a 2-clique, matching satisfiability. -/
example : satToCliqueCode.eval [[(0, true)], [(1, true)]] =
    ([0, 0], ([(0, 1), (1, 0)], 2)) := by
  rfl

/-- A 2-clause formula with a wide clause: `(x₀ ∨ ¬x₁) ∧ (x₁)`. Occurrences
`0, 1` (clause 0) and `2` (clause 1); occurrence `1` is `¬x₁`, conflicting
with occurrence `2` which is `x₁`, so the only edges join `0` and `2`. -/
example : satToCliqueCode.eval [[(0, true), (1, false)], [(1, true)]] =
    ([0, 0, 0], ([(0, 2), (2, 0)], 2)) := by
  rfl

end Cert
end Hardness

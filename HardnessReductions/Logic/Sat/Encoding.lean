import HardnessReductions.Cert.Language
import HardnessReductions.Logic.Sat3
import HardnessReductions.Logic.Sat3.BoundedOcc

/-!
# Concrete encoding of SAT instances

A concrete SAT instance is a list of clauses; a clause is a list of literals
`(variable label, polarity)`. Every input is well-formed, so decoding is
total: variables are their `ℕ` labels.

One encoding serves the whole `Logic/` family: 3SAT and its bounded-occurrence
version are `Problem.restrict`ions of SAT over the *same* instance type, so
they decode with the same `decodeSat` and differ only in the side condition
conjoined into the predicate. The decoded formula is `x` with its literal
pairs read as `Literal ℕ`, which is what `decodeSat_φ` records; concrete
gadget outputs are related to the tagged formulas built in the mathematical
layer by `CNF.relabel` along an injective naming map.
-/

namespace Hardness
namespace Cert

/-- Concrete SAT instances: a formula is a list of clauses; a clause is a list
of literals `(variable label, polarity)`. Every input is well-formed. -/
abbrev SatTy : Ty := .list (.list (.pair .nat .bool))

/-- The concrete literal type: `(variable label, polarity)`. -/
abbrev LitTy : Ty := .pair .nat .bool

/-- The concrete clause type: a list of literals. -/
abbrev ClauseTy : Ty := .list LitTy

/-- Decode a concrete SAT instance: variables are their labels. Total — any
list of lists of labelled literals is a CNF formula over `ℕ`. -/
def decodeSat (x : SatTy.denote) : SatInstance where
  V := ℕ
  φ := x.map (List.map fun p ↦ ⟨p.1, p.2⟩)

/-- Read a concrete literal `(label, polarity)` as a `Literal ℕ`. -/
def litOf (p : LitTy.denote) : Literal ℕ := ⟨p.1, p.2⟩

/-- The decoded formula, as a plain `CNF ℕ`. Definitionally `(decodeSat x).φ`,
but stated over `ℕ` instead of over the instance's variable *field*, which is
what lets the certificate proofs rewrite it: a rewrite under `(decodeSat x).V`
fails the motive check. -/
def decodeCNF (x : SatTy.denote) : CNF ℕ := x.map (List.map litOf)

/-- The decoded formula: the concrete clause list, read literal by literal. -/
theorem decodeSat_φ (x : SatTy.denote) : (decodeSat x).φ = decodeCNF x := rfl

/-- Clause widths are visible on the concrete instance: decoding maps clauses
to clauses of the same length, so any property of the widths transfers. -/
theorem decodeSat_lengths_iff {P : ℕ → Prop} (x : SatTy.denote) :
    (∀ c ∈ decodeCNF x, P c.length) ↔ ∀ c ∈ x, P c.length := by
  constructor
  · intro h c hc
    simpa using h (c.map litOf) (List.mem_map_of_mem hc)
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ :=
      List.mem_map.mp (show c ∈ x.map (List.map litOf) from hc)
    rw [List.length_map]
    exact h d hd

/-- Clause widths are visible on the concrete instance: decoding maps clauses
to clauses of the same length. -/
theorem decodeSat_width_iff {n : ℕ} (x : SatTy.denote) :
    (∀ c ∈ decodeCNF x, c.length ≤ n) ↔ ∀ c ∈ x, c.length ≤ n :=
  decodeSat_lengths_iff (P := (· ≤ n)) x

/-! ### The label scheme of gadget certificates

Gadget programs on concrete SAT instances need fresh variables that cannot
collide with the input's, however it is labelled: original variables are
*doubled*, and a fresh variable tagged `(i, k)` in the mathematical layer gets
the *odd* label `2 * ⟨i, k⟩ + 1`. Parity separates the two families, and
`Nat.pair` keeps distinct tags apart — injectivity is all a certificate ever
needs of the scheme (`CNF.satisfiable_relabel`). -/

/-- The concrete face of doubling a literal's label, keeping its polarity. -/
def embedLit : Code LitTy LitTy :=
  .pair (.comp (.pair (.const .nat 2) .fst) .natMul) .snd

theorem embedLit_eval (p : LitTy.denote) : embedLit.eval p = (2 * p.1, p.2) := rfl

/-- The odd label realizing the tag `(i, k)`: `2 * ⟨i, k⟩ + 1`. -/
def oddLabel (i k : ℕ) : ℕ := 2 * Nat.pair i k + 1

/-- `oddLabel` as a program. -/
def oddVar : Code (.pair .nat .nat) .nat :=
  .comp (.pair (.comp (.pair (.const .nat 2) Code.natPair) .natMul) (.const .nat 1)) .natAdd

theorem oddVar_eval (i k : ℕ) : oddVar.eval (i, k) = oddLabel i k := by
  have h : oddVar.eval (i, k) = 2 * Code.natPair.eval (i, k) + 1 := rfl
  rw [h, natPair_eval]
  rfl

namespace Concrete

/-- SAT on concrete instances. -/
def SAT : Problem SatTy.denote := Hardness.SAT.comap decodeSat

/-- 3SAT on concrete instances. Same encoding as `Concrete.SAT` — 3SAT is a
restriction of SAT on the same instance type, not a new instance type. -/
def SAT3 : Problem SatTy.denote := Hardness.SAT3.comap decodeSat

/-- Bounded-occurrence 3SAT on concrete instances. -/
def SAT3_OCC3 : Problem SatTy.denote := Hardness.SAT3_OCC3.comap decodeSat

/-- Unfolding of `Concrete.SAT`. -/
theorem sat_iff (x : SatTy.denote) : SAT x ↔ (decodeCNF x).Satisfiable := Iff.rfl

/-- Unfolding of `Concrete.SAT3`: satisfiability of the decoded formula
together with the width bound, read off the concrete clause list. -/
theorem sat3_iff (x : SatTy.denote) :
    SAT3 x ↔ (∀ c ∈ x, c.length ≤ 3) ∧ (decodeCNF x).Satisfiable :=
  and_congr_left' (decodeSat_width_iff x)

/-- Unfolding of `Concrete.SAT3_OCC3`: the width window `[2, 3]` read off the
concrete clause list, the occurrence bound and satisfiability on the decoded
formula. -/
theorem sat3occ3_iff (x : SatTy.denote) :
    SAT3_OCC3 x ↔
      ((∀ c ∈ x, 2 ≤ c.length ∧ c.length ≤ 3)
        ∧ ∀ v, (decodeCNF x).varOccs v ≤ 3)
      ∧ (decodeCNF x).Satisfiable :=
  and_congr_left' (and_congr_left'
    (decodeSat_lengths_iff (P := fun m ↦ 2 ≤ m ∧ m ≤ 3) x))

end Concrete

end Cert
end Hardness

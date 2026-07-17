import HardnessReductions.Cert.Language
import HardnessReductions.Logic.Sat

/-!
# Concrete encoding of SAT instances

A concrete SAT instance is a list of clauses; a clause is a list of literals
`(variable label, polarity)`. Every input is well-formed, so decoding is
total: variables are their `ℕ` labels.
-/

namespace Hardness
namespace Cert

/-- Concrete SAT instances: a formula is a list of clauses; a clause is a list
of literals `(variable label, polarity)`. Every input is well-formed. -/
abbrev SatTy : Ty := .list (.list (.pair .nat .bool))

/-- The concrete literal type: `(variable label, polarity)`. -/
abbrev LitTy : Ty := .pair .nat .bool

/-- Decode a concrete SAT instance: variables are their labels. Total — any
list of lists of labelled literals is a CNF formula over `ℕ`. -/
def decodeSat (x : SatTy.denote) : SatInstance where
  V := ℕ
  φ := x.map (List.map fun p ↦ ⟨p.1, p.2⟩)

namespace Concrete

/-- SAT on concrete instances. -/
def SAT : Problem SatTy.denote := Hardness.SAT.comap decodeSat

end Concrete

end Cert
end Hardness

import HardnessReductions.Logic.MaxSat
import HardnessReductions.Logic.Sat.Encoding

/-!
# Concrete encoding of maximum-satisfiability instances

A concrete MAX SAT instance is a pair: a formula, encoded exactly as
`Logic/Sat/Encoding.lean` encodes one, and the threshold as a plain number.
Decoding is total, as everywhere in the library — every pair of a clause list
and a number is an instance.

Pairing rather than a new formula encoding is the point. The threshold is the
only thing the counting problems add to a SAT instance, so everything already
proved about `decodeCNF` — that widths are visible on the concrete clause list,
that the decoded formula is the concrete one read literal by literal — carries
over by projection, and the reductions *into* this domain reuse the whole SAT
program toolkit unchanged.
-/

namespace Hardness
namespace Cert

/-- Concrete MAX SAT instances: a formula and a threshold. -/
abbrev MaxSatTy : Ty := .pair SatTy .nat

/-- Decode a concrete MAX SAT instance: variables are their labels, the second
component is the threshold. -/
def decodeMaxSat (x : MaxSatTy.denote) : SatThresholdInstance where
  V := ℕ
  φ := decodeCNF x.1
  k := x.2

/-- Forgetting the threshold commutes with decoding: the SAT instance underlying
a decoded MAX SAT instance is the decoding of its formula component. What lets
the labelling and every width lemma of `Logic/Sat/Encoding.lean` be reused
here verbatim. -/
theorem toSat_decodeMaxSat (x : MaxSatTy.denote) :
    (decodeMaxSat x).toSat = decodeSat x.1 := rfl

namespace Concrete

/-- MAX SAT on concrete instances. -/
def MAX_SAT : Problem MaxSatTy.denote := Hardness.MAX_SAT.comap decodeMaxSat

/-- MAX 2SAT on concrete instances. Same encoding as `Concrete.MAX_SAT` — the
width bound is a restriction on the same instance type, not a new one. -/
def MAX_2SAT : Problem MaxSatTy.denote := Hardness.MAX_2SAT.comap decodeMaxSat

/-- Unfolding of `Concrete.MAX_SAT`. -/
theorem maxSat_iff (x : MaxSatTy.denote) :
    MAX_SAT x ↔ (decodeCNF x.1).MaxSatAtLeast x.2 := Iff.rfl

/-- Unfolding of `Concrete.MAX_2SAT`: the threshold on the decoded formula
together with the width bound, read off the concrete clause list. -/
theorem maxSat2_iff (x : MaxSatTy.denote) :
    MAX_2SAT x ↔ (∀ c ∈ x.1, c.length ≤ 2) ∧ (decodeCNF x.1).MaxSatAtLeast x.2 :=
  and_congr_left' (decodeSat_width_iff x.1)

end Concrete
end Cert
end Hardness

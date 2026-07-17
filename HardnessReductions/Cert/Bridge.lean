import HardnessReductions.Cert.Language

/-!
# The bridge: certified reductions

This file connects the two layers of the library:

* the **mathematical layer**, where problems live on structured, bundled
  instance types and reductions are arbitrary Lean functions with correctness
  proofs, and
* the **certificate layer** (`Cert/Language.lean`), where instance
  transformations are programs of the builder language `Code`, polynomial-time
  by construction.

The connection is made on *concrete instances*: each problem gets a
representation over the type universe `Ty` together with a total decoding
function into its bundled instance type. Abstract problems pull back along the
decoding (`Problem.comap`), and a `CertifiedReduction` is a `Code` program
that is correct with respect to these decoded semantics. Every certified
reduction *is* an ordinary reduction (`toReduction`), composes
(`CertifiedReduction.comp`), and carries polynomial cost and output-size
bounds for free (`cost_size_le`).

## Decoding discipline

Decoding must be **total**: every value of the concrete type means *some*
instance, so no well-formedness side conditions infect the reduction
statements. The per-problem encodings and decoders live next to the problem
definitions (`Graph/Encoding.lean`, `Logic/Sat/Encoding.lean`, …); see there
for how junk inputs are given meaning.
-/

namespace Hardness
namespace Cert

/-! ## Certified reductions -/

variable {σ τ ρ : Ty}

/-- A reduction between problems on concrete instances, certified
polynomial-time by construction: the instance map is a program of the builder
language. -/
structure CertifiedReduction (P : Problem σ.denote) (Q : Problem τ.denote) where
  /-- The instance map, as a program. -/
  code : Code σ τ
  /-- The program is a correct reduction. -/
  correct : ∀ x, P x ↔ Q (code.eval x)

namespace CertifiedReduction

variable {P : Problem σ.denote} {Q : Problem τ.denote} {R : Problem ρ.denote}

/-- Every certified reduction is in particular a plain reduction. -/
def toReduction (r : CertifiedReduction P Q) : P ⟶ᵣ Q :=
  ⟨r.code.eval, r.correct⟩

/-- Certified reductions compose; the certificate of the composite is the
composite program. -/
def comp (r : CertifiedReduction P Q) (s : CertifiedReduction Q R) :
    CertifiedReduction P R where
  code := .comp r.code s.code
  correct x := (r.correct x).trans (s.correct _)

/-- The free lunch: a certified reduction's map has polynomially bounded cost
and output size, with no per-reduction proof obligation. -/
theorem cost_size_le (r : CertifiedReduction P Q) :
    ∃ C d, ∀ x, r.code.cost x + τ.size (r.code.eval x)
      ≤ polyBound C d (σ.size x) :=
  Code.cost_size_le_polyBound r.code

end CertifiedReduction

end Cert
end Hardness

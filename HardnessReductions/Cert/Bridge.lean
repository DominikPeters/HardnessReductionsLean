import HardnessReductions.Cert.Language
import HardnessReductions.Problems.Graph
import HardnessReductions.Reductions.IndepSetVertexCover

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
statements. For graphs this forces a design decision, because ill-formed
inputs (duplicate vertex labels, out-of-range edges) have to mean something.
We take the vertices of a concrete instance `(vs, (es, k))` to be the
*positions* of the explicit vertex list (`Fin vs.length`) — so the list length
is the domain size, as the size-model discipline demands — and edges to be
index pairs; out-of-range or diagonal index pairs contribute no adjacencies.
With entries of `vs` mere labels, `Fintype.card = vs.length` holds by
construction, which is exactly what makes the arithmetic of programs like
`isToVcCode` (which computes `vs.length - k`) honest.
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

/-! ## Decoding concrete graph instances -/

/-- Decode a concrete graph instance `(vs, (es, k))`. Vertices are the
positions of `vs` (entries are mere labels; the list supplies the domain size),
edges are index pairs; junk (out-of-range, diagonal) pairs are ignored, so
decoding is total. -/
def decodeGraph (x : GraphTy.denote) : GraphThresholdInstance where
  V := Fin x.1.length
  G := SimpleGraph.fromRel fun i j ↦ (i.val, j.val) ∈ x.2.1
  k := x.2.2

namespace Concrete

/-- INDEPENDENT SET on concrete graph instances. -/
def INDEPENDENT_SET : Problem GraphTy.denote :=
  Hardness.INDEPENDENT_SET.comap decodeGraph

/-- VERTEX COVER on concrete graph instances. -/
def VERTEX_COVER : Problem GraphTy.denote :=
  Hardness.VERTEX_COVER.comap decodeGraph

/-- CLIQUE on concrete graph instances. -/
def CLIQUE : Problem GraphTy.denote :=
  Hardness.CLIQUE.comap decodeGraph

end Concrete

/-- The decoded fixed no-instance really is a no-instance: the graph
`([0,1], ([(0,1)], 0))` has an edge but threshold `0`. -/
theorem not_concrete_vertexCover_noInstance :
    ¬ Concrete.VERTEX_COVER ([0, 1], ([(0, 1)], 0)) := by
  rintro ⟨s, hs, hcard⟩
  have hs' : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  subst hs'
  rw [Finset.coe_empty, SimpleGraph.isVertexCover_empty] at hs
  have hadj : (decodeGraph ([0, 1], ([(0, 1)], 0))).G.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    simp [decodeGraph, SimpleGraph.fromRel_adj]
  rw [hs] at hadj
  simp at hadj

/-- **The bridged reduction**: the program `isToVcCode` is a correct
INDEPENDENT SET → VERTEX COVER reduction on concrete instances. Its polynomial
cost and size bounds come from the generic theorem; its correctness reuses the
abstract lemma `exists_indepSet_iff_exists_vertexCover` unchanged. -/
def isToVcCertified :
    CertifiedReduction Concrete.INDEPENDENT_SET Concrete.VERTEX_COVER where
  code := isToVcCode
  correct := by
    rintro ⟨vs, es, k⟩
    by_cases h : k ≤ vs.length
    · -- main branch: the program outputs `(vs, (es, vs.length - k))`
      have heval : isToVcCode.eval (vs, es, k) = (vs, (es, vs.length - k)) := by
        simp [isToVcCode, Code.eval, gVertices, gEdges, gThreshold, gNumVertices, h]
      rw [heval]
      have habs := exists_indepSet_iff_exists_vertexCover
        (SimpleGraph.fromRel fun i j : Fin vs.length ↦ (i.val, j.val) ∈ es) k
        (by simpa using h)
      rw [Fintype.card_fin] at habs
      exact habs
    · -- out-of-range branch: the program outputs the fixed no-instance
      have heval : isToVcCode.eval (vs, es, k) = ([0, 1], ([(0, 1)], 0)) := by
        simp [isToVcCode, Code.eval, gVertices, gEdges, gThreshold, gNumVertices, h]
      rw [heval]
      constructor
      · rintro ⟨s, -, hk⟩
        have hk' : k ≤ s.card := hk
        have hle := Finset.card_le_univ s
        have hcard : Fintype.card (decodeGraph (vs, es, k)).V = vs.length :=
          Fintype.card_fin _
        have hle' : s.card ≤ vs.length := hcard ▸ hle
        exact absurd (hk'.trans hle') h
      · intro hvc
        exact absurd hvc not_concrete_vertexCover_noInstance

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.INDEPENDENT_SET ⟶ᵣ Concrete.VERTEX_COVER :=
  isToVcCertified.toReduction

end Cert
end Hardness

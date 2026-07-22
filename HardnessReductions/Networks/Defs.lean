import Mathlib.Data.Fintype.Card

/-!
# Network instances

The shared instance types of Garey–Johnson's *network design* section (ND),
whose problems are about weighted objects rather than plain graphs: distances
between cities here, edge weights later (STEINER TREE [ND12], the weighted MAX
CUT [ND16] of which the catalog's SIMPLE MAX CUT is the unit-weight
restriction).

## Weights are `ℕ`

Garey–Johnson states TRAVELING SALESMAN's distances in `ℤ⁺`. We take `ℕ`: the
positivity is not load-bearing for hardness — a zero-distance pair is a
perfectly good instance, and the reduction that lands here emits only `1`s and
`2`s — while a positivity *field* would have to be re-established by every
decoder in the concrete layer, where junk coordinates must still mean
something. Junk-tolerance is cheaper than a side condition, and the size model
charges a weight by its bit length either way.

## Symmetry is a field

TSP's distance is symmetric, and the entry should say so: a reduction into an
instance type that allowed `d a b ≠ d b a` would be proving hardness of the
*asymmetric* problem while looking like Garey–Johnson's [ND22]. The field is
carried rather than encoded in the type (`Sym2 V → ℕ`) because tours are sums
over ordered consecutive pairs, and `Sym2.lift` in the middle of such a sum
buys nothing. The concrete layer keeps the field free by decoding a distance
matrix symmetrically *by construction*, reading the entry at `(min i j, max i j)`.
-/

namespace Hardness

/-- An instance of TRAVELING SALESMAN: finitely many cities, a symmetric
distance between each pair of them, and a bound on the length of a tour. -/
structure TSPInstance : Type 1 where
  /-- The cities. -/
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  /-- The distance between two cities. -/
  d : V → V → ℕ
  /-- Distances are symmetric — Garey–Johnson's [ND22] is the symmetric
  problem. -/
  dsymm : ∀ a b, d a b = d b a
  /-- The bound on the tour's length. -/
  B : ℕ

attribute [instance] TSPInstance.fintypeV TSPInstance.decEqV

end Hardness

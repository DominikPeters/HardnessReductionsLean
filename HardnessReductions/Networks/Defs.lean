import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Network instances

The shared instance types of Garey–Johnson's *network design* section (ND),
whose problems are about weighted objects rather than plain graphs: distances
between cities for TRAVELING SALESMAN, weights on the edges of a graph for
STEINER TREE [ND12] (and, later, the weighted MAX CUT [ND16] of which the
catalog's SIMPLE MAX CUT is the unit-weight restriction).

## Weights are `ℕ`

Garey–Johnson states TRAVELING SALESMAN's distances in `ℤ⁺`. We take `ℕ`: the
positivity is not load-bearing for hardness — a zero-distance pair is a
perfectly good instance, and the reduction that lands here emits only `1`s and
`2`s — while a positivity *field* would have to be re-established by every
decoder in the concrete layer, where junk coordinates must still mean
something. Junk-tolerance is cheaper than a side condition, and the size model
charges a weight by its bit length either way. STEINER TREE's edge weights are
`ℕ` for the same reasons.

## Symmetry is a field

TSP's distance is symmetric, and the entry should say so: a reduction into an
instance type that allowed `d a b ≠ d b a` would be proving hardness of the
*asymmetric* problem while looking like Garey–Johnson's [ND22]. The field is
carried rather than encoded in the type (`Sym2 V → ℕ`) because tours are sums
over ordered consecutive pairs, and `Sym2.lift` in the middle of such a sum
buys nothing. The concrete layer keeps the field free by decoding a distance
matrix symmetrically *by construction*, reading the entry at `(min i j, max i j)`.

STEINER TREE's weight has no such tension: a subtree's weight is a sum over
*unordered* edges, so the weight is a function on `Sym2 V` and symmetry is not
a field at all.

## A weight is defined on every pair, edge or not

STEINER TREE's weight is total on `Sym2 V` rather than defined on `G.edgeSet`:
a partial function would carry a membership proof into every subtree's weight
sum, where renaming invariance would have to transport it. Only the values on
genuine edges are ever read — a subtree's weight sums over its own edges, and
those are edges of `G` — so the values elsewhere are junk in exactly the sense
the concrete layer's decoders already tolerate.

Unlike `GraphInstance`, `SteinerInstance` carries no `DecidableRel G.Adj`
field: nothing in the question computes with adjacency — a subtree is exhibited,
not searched for — and the field would oblige every gadget to decide a relation
it defines by pattern matching. `DecidableEq V` stays, because the required set
and a subtree's carrier are `Finset`s.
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

/-- An instance of STEINER TREE IN GRAPHS: a finite graph with a weight on
every pair of vertices, a set of *required* vertices, and a bound on the weight
of a subtree. -/
structure SteinerInstance : Type 1 where
  /-- The vertices. -/
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  /-- The graph. -/
  G : SimpleGraph V
  /-- The weight of an (unordered) pair of vertices; only the values on edges
  of `G` are ever read. -/
  w : Sym2 V → ℕ
  /-- The vertices the subtree is required to include. -/
  R : Finset V
  /-- The bound on the subtree's weight. -/
  B : ℕ

attribute [instance] SteinerInstance.fintypeV SteinerInstance.decEqV

end Hardness

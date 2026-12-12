import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Digraph instances

The shared instance types of the digraph problems: a bundled finite digraph
with decidable adjacency, with a numeric threshold (FEEDBACK VERTEX SET [GT7]
and FEEDBACK ARC SET [GT8]) or without one (DIRECTED HAMILTONIAN CIRCUIT
[GT38]). As for undirected graphs, the two types share a concrete encoding:
a problem with no threshold ignores that coordinate of the input.

We use mathlib's `Digraph`, which is a bare relation `Adj : V → V → Prop`
carrying no symmetry or irreflexivity: self-loops are allowed, and we keep
them. They cost nothing in the mathematical layer (a loop is a one-step cycle,
so any feedback set contains its vertex — no special case appears in any
proof), and in the concrete layer they are what makes decoding an *ordered*
index pair total, with no rule dropping the diagonal.

`Digraph.ofSimpleGraph` bidirects an undirected graph. It is Karp's
transformation of VERTEX COVER into FEEDBACK VERTEX SET on the nose, and the
natural route into the domain for any later undirected source.
-/

namespace Hardness

/-- An instance of a digraph problem with a numeric threshold: a finite digraph
with decidable equality and adjacency, together with a natural number `k`. -/
structure DigraphThresholdInstance : Type 1 where
  /-- The vertex type. -/
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  /-- The digraph. -/
  D : Digraph V
  [decAdj : DecidableRel D.Adj]
  /-- The threshold. -/
  k : ℕ

attribute [instance] DigraphThresholdInstance.fintypeV DigraphThresholdInstance.decEqV
  DigraphThresholdInstance.decAdj

/-- A finite digraph with decidable equality and adjacency, without a threshold. -/
structure DigraphInstance : Type 1 where
  /-- The vertex type. -/
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  /-- The digraph. -/
  D : Digraph V
  [decAdj : DecidableRel D.Adj]

attribute [instance] DigraphInstance.fintypeV DigraphInstance.decEqV DigraphInstance.decAdj

/-- Forget the threshold when decoding a problem that asks only for a digraph. -/
def DigraphThresholdInstance.forgetThreshold (x : DigraphThresholdInstance) : DigraphInstance where
  V := x.V
  D := x.D

/-- Supply a threshold to use the shared digraph encoding. -/
def DigraphInstance.withThreshold (x : DigraphInstance) (k : ℕ) : DigraphThresholdInstance where
  V := x.V
  D := x.D
  k := k

variable {V : Type*}

/-- Orient every edge of a graph both ways. The resulting digraph is loopless
and symmetric, and its two-step cycles are exactly the graph's edges. -/
def Digraph.ofSimpleGraph (G : SimpleGraph V) : Digraph V := ⟨G.Adj⟩

@[simp]
theorem Digraph.ofSimpleGraph_adj {G : SimpleGraph V} {a b : V} :
    (Digraph.ofSimpleGraph G).Adj a b ↔ G.Adj a b := Iff.rfl

instance Digraph.instDecidableRelOfSimpleGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (Digraph.ofSimpleGraph G).Adj :=
  inferInstanceAs (DecidableRel G.Adj)

end Hardness

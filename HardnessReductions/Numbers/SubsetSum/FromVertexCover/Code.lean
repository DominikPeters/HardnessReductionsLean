import HardnessReductions.Cert.Language
import HardnessReductions.Graph.Encoding
import HardnessReductions.Numbers.Encoding

/-!
# Vertex Cover → Subset Sum: the program

Karp's base-4 construction as a program of the builder language. One base-4
digit position is reserved per *occurrence* in the sanitized edge list
(duplicates get their own digit — see `Adequacy.lean`), plus a high digit one
position above them all.

The base-4 place values are produced by the derived combinator
`Code.powEnum`, which tags each sanitized edge with `4 ^ (its position)`. This
is the one construction in the catalog that needs exponentiation, and it is
the reason the language has `natPowLen`: place values are exponentially large
numbers, but only *linearly* many bits each, because the exponent is a list
position and never a binary-encoded value.

Every weight is then a sum of place values, and every sum is a `listSum` over
the placed edges — so the whole map is a handful of maps and one aggregate.
-/

namespace Hardness
namespace Cert

namespace VcToSubsetSumCode

/-- A sanitized edge together with its base-4 place value. -/
abbrev PlacedTy : Ty := .pair (.pair .nat .nat) .nat

/-- The sanitized edges, each tagged with its base-4 place value `4 ^ j`. -/
def placedEdges : Code GraphTy (.list PlacedTy) :=
  .comp (.pair (.const .nat 4) goodEdges) Code.powEnum

/-- The high place value `4 ^ m`, one digit position above every edge digit. -/
def highPlace : Code GraphTy .nat :=
  .comp (.pair (.const .nat 4) goodEdges) .natPowLen

/-- The contribution of one placed edge to a vertex's weight: the edge's place
value if it touches the vertex (threaded as environment), zero otherwise. -/
def incidenceTerm : Code (.pair .nat PlacedTy) .nat :=
  .branch (.comp (.pair .fst (.comp .snd .fst)) edgeTouchTest)
    (.comp .snd .snd) (.const .nat 0)

/-- The weight of one vertex position, against the environment
`(4 ^ m, placed edges)`: the high place value plus the place values of all
incident edges. -/
def vertexNum : Code (.pair (.pair .nat (.list PlacedTy)) .nat) .nat :=
  .comp
    (.pair (.comp .fst .fst)
      (.comp (.pair .snd (.comp .fst .snd)) (.comp (.listMapEnv incidenceTerm) .listSum)))
    .natAdd

/-- The vertex weights: one item per position of the input vertex list, so
isolated vertices are represented, as the size model demands. -/
def vertexNums : Code GraphTy (.list .nat) :=
  .comp (.pair (.pair highPlace placedEdges) positions) (.listMapEnv vertexNum)

/-- The edge weights: the place values themselves. -/
def edgeNums : Code GraphTy (.list .nat) := .comp placedEdges (.listMap .snd)

/-- The weights of the produced instance: the vertex items, then the edge
items. -/
def outNums : Code GraphTy (.list .nat) := .comp (.pair vertexNums edgeNums) .listAppend

/-- The target: `k` in the high digit and a `2` in every edge digit. -/
def outTarget : Code GraphTy .nat :=
  .comp
    (.pair (.comp (.pair gThreshold highPlace) .natMul)
      (.comp placedEdges
        (.comp (.listMap (.comp (.pair (.const .nat 2) .snd) .natMul)) .listSum)))
    .natAdd

end VcToSubsetSumCode

open VcToSubsetSumCode

/-- The Vertex Cover → Subset Sum instance map as a program.

Thresholds `k ≥ n` are trivial yes-instances of VERTEX COVER (all vertices fit
in the budget) and are sent to the trivial yes-instance `([], 0)` of SUBSET
SUM. The main branch cannot serve them: it needs to inflate a cover to
*exactly* `k` vertices, and there may not be that many. -/
def vcToSubsetSumCode : Code GraphTy NumberTargetTy :=
  .branch (.comp (.pair gNumVertices gThreshold) .natLe)
    (.const NumberTargetTy ([], 0))
    (.pair outNums outTarget)

/-- Three vertices (labels ignored — vertices are positions), one in-range edge
`0 — 1`, one junk pair `(2, 7)` sanitized away, threshold `1`. There is one
edge digit, so the high place value is `4`: the endpoints `0` and `1` weigh
`4 + 1`, the isolated position `2` weighs `4`, the single edge item weighs `1`,
and the target is `1 * 4 + 2 * 1`. Indeed `5 + 1 = 6`, matching the cover
`{0}`. -/
example : vcToSubsetSumCode.eval ([5, 7, 9], ([(0, 1), (2, 7)], 1)) = ([5, 5, 4, 1], 6) := by
  rfl

/-- Two edges, two digits: place values `1` and `4`, high place value `16`.
Vertex `1` meets both edges and weighs `16 + 1 + 4`; the target `2 * 16 + 2 + 8`
asks for a cover of size `2`. -/
example : vcToSubsetSumCode.eval ([0, 0, 0], ([(0, 1), (1, 2)], 2)) =
    ([17, 21, 20, 1, 4], 42) := by rfl

/-- A threshold reaching the vertex count takes the branch to the trivial
yes-instance. -/
example : vcToSubsetSumCode.eval ([0, 1], ([(0, 1)], 2)) = ([], 0) := by rfl

end Cert
end Hardness

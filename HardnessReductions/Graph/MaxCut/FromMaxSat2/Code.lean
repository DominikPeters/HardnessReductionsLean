import HardnessReductions.Graph.Encoding
import HardnessReductions.Logic.MaxSat.Encoding
import HardnessReductions.Logic.Slots.Code

/-!
# MAX 2SAT → SIMPLE MAX CUT as a certified program

The split of `MaxCut/FromMaxSat2.lean` composed with the framework graph of
`MaxCut/Framework.lean`, expressed as a `Code` program over concrete instances.
This file establishes *expressibility* (the program, with evaluation tests); the
adequacy proof is in `Adequacy.lean`.

## The numbering

Six blocks, each a contiguous range, so that the numbering is injective by
plain arithmetic. With `p` source clauses the framework runs on `q = 2p` literal
pairs, so its amplification factor is `R = 3q + 1 = 6p + 1`, and with `n₀`
distinct source variables its variable index is `m = n₀ + p + 1` — the source
variables, one fresh variable per clause, and `varSlot`'s dummy slot:

| block | vertices | positions |
|---|---|---|
| `T_j` | `R` | `j` |
| `F_j` | `R` | `R + j` |
| `t_wj` | `mR` | `2R + wR + j` |
| `f_wj` | `mR` | `2R + mR + wR + j` |
| `x_w` | `m` | `2R + 2mR + w` |
| `x̄_w` | `m` | `2R + 2mR + m + w` |

## Why there is no `range`

Every index range the edge families run over is obtained by `Code.indices` from
a *list* of the right length, never from the number itself. This is not a
stylistic preference: the size model charges numbers by bit length, so a
combinator turning `n` into a list of length `n` would be exponential, and the
language deliberately has no such primitive. Both lengths here are honest —
`R = 6p + 1` from six copies of the clause list plus one, `m = n₀ + p + 1` from
the variable list, the clause list and one — because both are linear in the
input's *shape*, not in a number it contains.

## The literal a slot reads, as a number

A clause block needs the node of `splitLit φ i t`, which is either a source
literal's node or the clause's fresh literal when the slot reads nothing. The
program never extracts a literal as a value: it maps the zero-or-one element
list `nthLit` returns straight to its *node number*, appends the fresh node as
a fallback, and reads position zero of a list that is now nonempty by
construction (`firstNat`). Both branches of `splitLit` are computed at once,
and the `aᵢ ≠ bᵢ` guard is then a numeric test, because the numbering is
injective.
-/

namespace Hardness
namespace Cert

namespace MaxCutCode

/-! ## The numbering, as arithmetic

Shared with the adequacy proof, which reads these as the components of the
bijection `CutNode m q ≃ Fin (nodeCount m R)`. -/

/-- The position of the rail node `T_j` (`b = true`) or `F_j` (`b = false`). -/
def railN (R : ℕ) (b : Bool) (j : ℕ) : ℕ := if b then j else R + j

/-- The position of the ladder node `t_wj` (`b = true`) or `f_wj`. -/
def ladN (m R : ℕ) (b : Bool) (w j : ℕ) : ℕ :=
  if b then 2 * R + w * R + j else 2 * R + m * R + w * R + j

/-- The position of the literal node `x_w` (`b = true`) or `x̄_w`. -/
def litN (m R : ℕ) (b : Bool) (w : ℕ) : ℕ :=
  2 * R + 2 * (m * R) + (if b then 0 else m) + w

/-- The number of vertices: `2R + 2mR + 2m`. -/
def nodeCount (m R : ℕ) : ℕ := 2 * R + 2 * (m * R) + 2 * m

/-! ## The shape parameters

The variable list and the clause list, paired: everything the construction
needs is a length or an index into one of them. -/

/-- The parameter environment: the deduped variable list and the clause list. -/
abbrev ParTy : Ty := .pair (.list .nat) SatTy

/-- Build the parameter environment from a concrete MAX SAT instance. -/
def parOf : Code MaxSatTy ParTy := .pair (.comp .fst varsCode) .fst

/-- The variable list. -/
def pVars : Code ParTy (.list .nat) := .fst

/-- The clause list. -/
def pClauses : Code ParTy SatTy := .snd

/-- `n₀`, the number of distinct variables. -/
def pN0 : Code ParTy .nat := .comp .fst .listLen

/-- A list of length `6p`: the clause list crossed with six dummies. -/
def sixP : Code ParTy (.list .nat) :=
  .comp (.comp (.pair pClauses (.const (.list .nat) [0, 0, 0, 0, 0, 0])) Code.cross)
    (.listMap (.const .nat 0))

/-- A list of length `R = 6p + 1`. -/
def rList : Code ParTy (.list .nat) :=
  Code.append sixP (.const (.list .nat) [0])

/-- A list of length `m = n₀ + p + 1`: the variables, the fresh block, the
dummy slot. -/
def mList : Code ParTy (.list .nat) :=
  Code.append pVars
    (Code.append (.comp pClauses (.listMap (.const .nat 0))) (.const (.list .nat) [0]))

/-- `R`, the amplification factor. -/
def pR : Code ParTy .nat := .comp rList .listLen

/-- `m`, the framework's variable index. -/
def pM : Code ParTy .nat := .comp mList .listLen

/-- The index range `[0, …, R-1]`. -/
def rangeR : Code ParTy (.list .nat) := .comp rList Code.indices

/-- The index range `[0, …, m-1]`. -/
def rangeM : Code ParTy (.list .nat) := .comp mList Code.indices

/-! ## The rail biclique -/

/-- One rail edge `T_k — F_j`, from `(R, (k, j))`. -/
def railBlock : Code (.pair .nat (.pair .nat .nat)) (.pair .nat .nat) :=
  .pair (.comp .snd .fst) (Code.add .fst (.comp .snd .snd))

/-- The rail biclique: every `(k, j)` in the square of the index range. -/
def railEdgesCode : Code ParTy (.list (.pair .nat .nat)) :=
  .comp (.pair pR (.comp (.pair rangeR rangeR) Code.cross)) (.listMapEnv railBlock)

/-! ## The ladders -/

/-- The ladder environment: the shape parameters `(m, R)` alongside a variable
index and a rung index. -/
abbrev LadEnvTy : Ty := .pair (.pair .nat .nat) (.pair .nat .nat)

namespace Lad

def em : Code LadEnvTy .nat := .comp .fst .fst
def eR : Code LadEnvTy .nat := .comp .fst .snd
def ew : Code LadEnvTy .nat := .comp .snd .fst
def ej : Code LadEnvTy .nat := .comp .snd .snd

/-- `2R`, where the ladder blocks start. -/
def base : Code LadEnvTy .nat := Code.mul (.const .nat 2) eR

/-- `t_wj`. -/
def tNode : Code LadEnvTy .nat := Code.add (Code.add base (Code.mul ew eR)) ej

/-- `f_wj`. -/
def fNode : Code LadEnvTy .nat :=
  Code.add (Code.add (Code.add base (Code.mul em eR)) (Code.mul ew eR)) ej

/-- `x_w`. -/
def xNode : Code LadEnvTy .nat :=
  Code.add (Code.add base (Code.mul (.const .nat 2) (Code.mul em eR))) ew

/-- `x̄_w`. -/
def xbarNode : Code LadEnvTy .nat :=
  Code.add (Code.add (Code.add base (Code.mul (.const .nat 2) (Code.mul em eR))) em) ew

/-- The 3-edge path `x_w — f_wj — t_wj — x̄_w`, in `ladderPath`'s order. -/
def block : Code LadEnvTy (.list (.pair .nat .nat)) :=
  Code.cons (.pair xNode fNode)
    (Code.cons (.pair fNode tNode)
      (Code.cons (.pair xbarNode tNode) (.const (.list (.pair .nat .nat)) [])))

end Lad

/-- All the ladders: one 3-path per `(w, j)`. -/
def ladderEdgesCode : Code ParTy (.list (.pair .nat .nat)) :=
  .comp (.pair (.pair pM pR) (.comp (.pair rangeM rangeR) Code.cross))
    (.comp (.listMapEnv Lad.block) .listJoin)

/-! ## The clause blocks

One pass over the enumerated clause list. Source clause `i` contributes the two
literal pairs the split makes of it, which are pairs `2i` and `2i + 1` of the
framework's input — so their rail attachments are `F_{4i+1}`, `F_{4i+2}` and
`F_{4i+3}`, `F_{4i+4}`. -/

/-- The clause environment: the shape parameters alongside an enumerated
clause. -/
abbrev CEnvTy : Ty := .pair ParTy (.pair ClauseTy .nat)

namespace Cls

def cPar : Code CEnvTy ParTy := .fst
def cClause : Code CEnvTy ClauseTy := .comp .snd .fst
def cI : Code CEnvTy .nat := .comp .snd .snd
def cVars : Code CEnvTy (.list .nat) := .comp cPar pVars
def cM : Code CEnvTy .nat := .comp cPar pM
def cR : Code CEnvTy .nat := .comp cPar pR
def cN0 : Code CEnvTy .nat := .comp cPar pN0

/-- The framework index of the clause's fresh variable: `n₀ + i`, by the
arithmetic `cutVarList` was structured to allow. -/
def cFresh : Code CEnvTy .nat := Code.add cN0 cI

/-- The literal environment: the variable list and the shape parameters
`(m, R)`, alongside one concrete literal. -/
abbrev LitEnvTy : Ty := .pair (.pair (.list .nat) (.pair .nat .nat)) LitTy

def lVars : Code LitEnvTy (.list .nat) := .comp .fst .fst
def lM : Code LitEnvTy .nat := .comp .fst (.comp .snd .fst)
def lR : Code LitEnvTy .nat := .comp .fst (.comp .snd .snd)

/-- The literal's variable index: the position of its label in the variable
list, which is `varSlot`'s value on it. -/
def lW : Code LitEnvTy .nat := .comp (.pair lVars (.comp .snd .fst)) slotOfCode

def lPol : Code LitEnvTy .bool := .comp .snd .snd

/-- The literal's node: `litN m R polarity slot`. -/
def lNode : Code LitEnvTy .nat :=
  Code.add
    (Code.add
      (Code.add (Code.mul (.const .nat 2) lR) (Code.mul (.const .nat 2) (Code.mul lM lR)))
      (.branch lPol (.const .nat 0) lM))
    lW

/-- The node of the literal slot `t` reads, as a zero-or-one element list:
empty exactly when the clause is empty, which is exactly when `splitLit` falls
back on the fresh literal.

`Code.listNth`, not `nthLit`: the latter *doubles* the label on the way out,
which is right for the reductions that relabel into a fresh variable space and
wrong here — this construction keeps source labels and resolves them against
the variable list. -/
def srcNodes (t : ℕ) : Code CEnvTy (.list .nat) :=
  .comp
    (.pair (.pair cVars (.pair cM cR))
      (.comp (.pair cClause (.comp (.pair cClause cI) (readPos t))) Code.listNth))
    (.listMapEnv lNode)

/-- The node of the clause's fresh literal at polarity `b`: `litN m R b (n₀+i)`. -/
def freshNode (b : Bool) : Code CEnvTy .nat :=
  Code.add
    (Code.add
      (Code.add (Code.mul (.const .nat 2) cR) (Code.mul (.const .nat 2) (Code.mul cM cR)))
      (if b then .const .nat 0 else cM))
    cFresh

/-- The head of a nat list, or `0` on the empty list. Used only on lists that
are nonempty by construction, where `listNth` at zero is a singleton and the
sum reads it off. -/
def firstNat (l : Code CEnvTy (.list .nat)) : Code CEnvTy .nat :=
  .comp (.comp (.pair l (.const .nat 0)) Code.listNth) .listSum

/-- The node of `splitLit φ i t`, relabeled: the slot's literal when it reads
one, the fresh literal otherwise. -/
def splitNode (t : ℕ) : Code CEnvTy .nat :=
  firstNat (Code.append (srcNodes t) (.comp (freshNode (t == 0)) .listSingle))

/-- The rail node `F_{4i + o}` a clause block attaches to. -/
def railF (o : ℕ) : Code CEnvTy .nat :=
  Code.add cR (Code.add (Code.mul (.const .nat 4) cI) (.const .nat o))

/-- One pair's block: the pair edge, guarded on the two nodes being distinct,
and the two rail attachments at `F_{4i+o}`, `F_{4i+o+1}`. -/
def pairBlock (A B : Code CEnvTy .nat) (o : ℕ) : Code CEnvTy (.list (.pair .nat .nat)) :=
  Code.append
    (.branch (.comp (.pair A B) Code.natNe)
      (.comp (.pair A B) .listSingle)
      (.const (.list (.pair .nat .nat)) []))
    (Code.cons (.pair A (railF o))
      (Code.cons (.pair B (railF (o + 1))) (.const (.list (.pair .nat .nat)) [])))

/-- A source clause's contribution: the blocks of its two split pairs. -/
def block : Code CEnvTy (.list (.pair .nat .nat)) :=
  Code.append (pairBlock (splitNode 0) (freshNode true) 1)
    (pairBlock (splitNode 1) (freshNode false) 3)

end Cls

/-- The clause edges: one pass over the enumerated clause list. -/
def clauseEdgesCode : Code ParTy (.list (.pair .nat .nat)) :=
  .comp (.pair .id (.comp pClauses .listEnum)) (.comp (.listMapEnv Cls.block) .listJoin)

/-! ## The lists the program builds -/

/-- A list of length `mR`. -/
def crossMR : Code ParTy (.list .nat) :=
  .comp (.comp (.pair mList rList) Code.cross) (.listMap (.const .nat 0))

/-- The vertex list. Labels are ignored under the decoding — only the length
matters — so each block is built by repeating a list already in hand: the rail
list twice, the `m × R` rectangle twice, the variable-index list twice. -/
def vertsCode : Code ParTy (.list .nat) :=
  Code.append (Code.append rList rList)
    (Code.append (Code.append crossMR crossMR) (Code.append mList mList))

/-- The edge list, in the order and grouping of `cutEdges`. -/
def edgesCode : Code ParTy (.list (.pair .nat .nat)) :=
  Code.append railEdgesCode (Code.append ladderEdgesCode clauseEdgesCode)

/-! ## The threshold -/

/-- `frameCount m q = R² + 3mR`. -/
def frameCode : Code ParTy .nat :=
  Code.add (Code.mul pR pR) (Code.mul pM (Code.mul pR (.const .nat 3)))

/-- Is this clause too wide? -/
def wideTest : Code ClauseTy .bool := .comp (.pair (.const .nat 2) .listLen) Code.natLt

/-- The width guard. Deliberately *not* `widthsOkTest`: that also demands
nonemptiness, and the empty clause is a legitimate MAX 2SAT instance — the
split gives it a block satisfied exactly once, matching its source contribution
of zero. -/
def widths2Test : Code SatTy .bool :=
  .comp (.comp (.listFilter wideTest) .listLen) (.comp (.pair .id (.const .nat 0)) .natLe)

/-- The threshold: the aligned target on a genuine MAX 2SAT instance, and
`frameCount + 3q + 1` — one past everything the edge list can hold — on a
wide-clause one. -/
def thresholdCode : Code MaxSatTy .nat :=
  .branch (.comp .fst widths2Test)
    (Code.add (.comp parOf frameCode)
      (Code.mul (.const .nat 2) (Code.add (.comp .fst .listLen) .snd)))
    (Code.add
      (Code.add (.comp parOf frameCode) (Code.mul (.const .nat 6) (.comp .fst .listLen)))
      (.const .nat 1))

end MaxCutCode

open MaxCutCode in
/-- MAX 2SAT → SIMPLE MAX CUT as a program of the builder language. By the
generic theorem it is polynomial-cost and polynomial-size with no further
proof. -/
def maxSat2ToCutCode : Code MaxSatTy GraphTy :=
  .pair (.comp parOf vertsCode) (.pair (.comp parOf edgesCode) thresholdCode)

/-! ## Evaluation tests -/

/-- The empty formula: no clauses, no variables. Then `p = 0`, so `R = 1` and
`m = 1` — one rail pair, one ladder, one variable's literal pair: six vertices,
and the edges are the single rail edge `T_0 — F_0` plus one ladder 3-path. -/
example : maxSat2ToCutCode.eval ([], 0) =
    ([0, 0, 0, 0, 0, 0], ([(0, 1), (4, 3), (3, 2), (5, 2)], 4)) := by rfl

/-- A single empty clause. One fresh variable and the dummy slot give `m = 2`;
`p = 1` gives `R = 7`. Its two split pairs are `(d, d)` and `(¬d, ¬d)`, whose
literal nodes coincide — so the `aᵢ ≠ bᵢ` guard drops both pair edges, and the
block is four rail attachments. -/
example : (maxSat2ToCutCode.eval ([[]], 0)).2.1.length = 49 + 42 + 4 := by rfl

/-- `(x₅)`, a one-literal clause. One source variable, one fresh variable and
the dummy slot give `m = 3`; `R = 7`; so `62` vertices, and the literal block
starts at `2R + 2mR = 56`. The split pairs are `(x₅, d)` and `(x₅, ¬d)` — the
second slot of a width-one clause re-reads position zero, per `slotPos` — so
`x₅` is node `56` (variable slot `0`, positive), `d` is `57` and `¬d` is
`57 + m = 60`. Both pair edges survive the guard, and the four attachments run
`F₁ … F₄`, that is `8 … 11`. -/
example : MaxCutCode.Cls.block.eval (([5], [[(5, true)]]), ([(5, true)], 0)) =
    [(56, 57), (56, 8), (57, 9), (56, 60), (56, 10), (60, 11)] := by rfl

/-- The same clause's vertex count: `2R + 2mR + 2m = 14 + 42 + 6`. -/
example : (maxSat2ToCutCode.eval ([[(5, true)]], 0)).1.length = 62 := by rfl

/-- The threshold on that instance: `frameCount = R² + 3mR = 49 + 63`, plus
`2(p + k)` with `p = 1`, `k = 0`. -/
example : (maxSat2ToCutCode.eval ([[(5, true)]], 0)).2.2 = 112 + 2 := by rfl

end Cert
end Hardness

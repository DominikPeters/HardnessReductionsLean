# Roadmap

The prioritized work queue. When an item lands, delete it here; distilled
style rules go to `STYLE.md`, outward-facing summaries to `README.md`.
Problem selection follows Karp's 1972 paper and the Garey–Johnson appendix
(`materials/karp.txt`, `materials/garey-johnson.md`); bracketed codes below
are GJ appendix numbers. Last revised 2026-07-20.

Current state: twenty-two problems and thirty-eight reductions,
**thirty-seven of them certified end to end** — the gap is exactly the
MAX 2SAT → SIMPLE MAX CUT certificate, which is P1 below and must close
before anything else starts. Every problem carries its representation pair
(one `Representation.lean` per domain): each abstract problem provably
interreduces with its concrete encoding, so certified conclusions transfer to
the abstract problems by composition, across domains as well as within one.
The standing milestone is that the correctness catalog and the certified
catalog coincide; restore it, then keep it. A new entry lands with its
certificate and its representation pair in the same batch — the pair is one
line per problem once the domain's encoding exists.

## How items are ordered

1. **Keep the certified subgraph equal to the whole graph.** The library's
   thesis is that certification is cheap enough to be universal; a growing
   gap between the correctness catalog and the certified catalog would
   refute it. New entries should land with their certificates, or acquire
   them before the next entry starts.
2. **Each new entry should stress something new** — a new instance shape, a
   new domain folder, a new combinator, a new proof pattern. A tenth
   graph-to-graph subset problem teaches nothing.
3. **Prefer unlockers.** Of Garey–Johnson's "six basic problems" (3SAT, 3DM,
   VERTEX COVER, PARTITION, HAMILTONIAN CIRCUIT, CLIQUE), the catalog is now
   missing only HAMILTONIAN CIRCUIT; it unlocks an appendix section of
   descendants.
4. **Engine features on demand only.** A combinator or primitive lands with
   the first certificate that needs it, never speculatively — the same
   discipline that keeps the blanket theorem's induction tractable.

## P1 — the MAX 2SAT → SIMPLE MAX CUT certificate

The correctness reduction landed 2026-07-20 (entry, faithful-list bridge,
split, framework, composition, representation pair — see `Graph/MaxCut/`);
this certificate is the one open gap between the correctness and certified
catalogs. The annex is `FromMaxSat2/Code.lean` + `FromMaxSat2/Adequacy.lean`.

**What the program computes**, from a concrete `(clauses, k)`: with
`p = clauses.length`, `q = 2p`, `R = 3q + 1`, `n₀` the length of the deduped
variable-label list (flatten, map var, `dedupBy natEq` — same order as
`cnfVars` of the decoded formula), and `m = n₀ + p + 1`:

- *Numbering* (fix it in the adequacy as `ν : CutNode m q → ℕ`): `T_k = k`,
  `F_j = R + j`, `t_wj = 2R + wR + j`, `f_wj = 2R + mR + wR + j`,
  `x_w = 2R + 2mR + w`, `x̄_w = 2R + 2mR + m + w`. The relabeling is
  arithmetic because `cutRelab` now indexes `(cnfVars φ).map inl ++ fresh`:
  a source variable's index is `idxOf` into the deduped list (enum + filter +
  `listSum` of the singleton), the fresh variable of clause `i` is `n₀ + i`.
- *Vertex list*: `2R + 2mR + 2m` ignored labels, built from input-shaped
  lists (per-clause blocks, `cross` with the variable list) — the language
  has no `range`; `listEnum` of a constructed list of the right length gives
  the index ranges the edge families map over.
- *Edges*, in the exact order and grouping of `cutEdges`: rail columns from
  `cross rangeR rangeR`; ladder paths from `cross rangeM rangeR`, three pairs
  each in `ladderPath`'s order; clause blocks as a pass over the slot table
  (`slotData 2` — its rows are `allSlots` order, so row `(i, t)` is ψ-clause
  `i' = 2i + t = eNum 2`), each row emitting the guarded pair edge
  (`natEq` on the two node numbers) plus attachments at `F_{2i'+1}`,
  `F_{2i'+2}`.
- *Threshold*: branch on "all clause lengths ≤ 2" (note: *not*
  `widthsOkTest`, which also demands nonemptiness — the empty clause is a
  legitimate MAX 2SAT instance): `R·R + m·(R·3) + 2(p + k)`, else one past
  the edge list's length.

**Adequacy obligations**, in order: the deduped label list is
`cnfVars (decodeCNF x.1)`; `edgesCode.eval x = (cutEdges m cs).map ν`-on-pairs
(family by family; the slot-table rows are already tied to abstract slots by
`slotData_eval`); the vertex count is `2R + 2mR + 2m` and `ν` induces
`e : CutNode m q ≃ Fin N`; the threshold equals `cutThreshold (decodeMaxSat
x)`; adjacency correspondence along `e` from the edge-list equation; then
`exists_cut_iff_of_equiv` (already in `MaxCut.lean`, written for exactly this
and the representation pair) transports the cut, and the chain closes through
the abstract reduction's own correctness lemma
(`simpleMaxCut_maxSat2ToCutMap_iff`).

Then wiring: root imports, README counts back to "all certified", delete
this item.

## P2 — the big constructions

1. **UNDIRECTED HAMILTONIAN CIRCUIT** [GT37] ← VERTEX COVER, by
   Garey–Johnson's direct construction (Thm 3.4): a 12-vertex cover-testing
   component per edge plus `k` selector vertices. The last of the "six basic
   problems", and the largest single construction on this list. Deliberately
   *not* Karp's route through DIRECTED HC: mathlib carries undirected
   Hamiltonicity in full (`Walk.IsHamiltonianCycle`; the 2-factor theory is
   `SimpleGraph.IsCycles`, hiding in `Matching.lean`) and directed graph
   theory not at all. Survey — including the two graph lemmas to write first
   and the size-model wrinkle (`k` arrives binary-encoded, so the program
   needs a `k ≥ |V|` preprocessing branch, the first non-straight-line
   certificate): `materials/mathlib-notes-hamiltonian-2026-07-19.md`.
2. **HAMILTONIAN PATH** [GT39] and **TSP** [ND22] ← HC (unit weights): both
   cheap once (1) lands.
3. **STEINER TREE** [ND12] ← X3C: needs edge weights and
   subtree/connectivity predicates (`SimpleGraph.Connected` exists).
4. **CUBIC restrictions** — VERTEX COVER (and INDEPENDENT SET) on *regular*
   degree-3 graphs, `= 3` rather than the `≤ 3` now in the catalog. A separate
   padding reduction with its own source: Garey–Johnson–Stockmeyer's Theorem
   2.6 delivers the bound, not the regularity (half its circuit vertices have
   degree two), while the book's GT1/GT20 comment asserts *cubic planar* from a
   citation cluster ([GJS 1976] + [GJ 1977a] + [Maier–Storer 1977]) that the
   primary construction does not support by itself. Land it when a descendant
   needs regularity, and settle the citation question then.
5. **3-PARTITION** [SP15] ← 3DM via 4-PARTITION (GJ §4.2). The numbers in
   the construction are polynomially bounded, so the reduction is honest in
   the bit-charged size model. The *strong* NP-hardness statement (hardness
   under unary encoding) is a theorem about a different encoding — treat as
   a deliberate size-model case study and record the design decision.
6. **0-1 INTEGER PROGRAMMING** [MP1] ← SAT (Karp's first reduction): forces
   the signed-number decision (a `Ty` extension vs. an inequality normal
   form avoiding negatives). Defer until a second client for signed weights
   appears.
7. **The digraph domain: FEEDBACK VERTEX SET and FEEDBACK ARC SET**
   [GT7, GT8] ← VERTEX COVER (Karp), and **DIRECTED HAMILTONIAN CIRCUIT**
   [GT38]. A separate project, and *not* a prerequisite for HC: the
   constructions themselves are small, but mathlib's `Digraph/` is a
   lattice-theory file with no walk, cycle, or connectivity API, so the real
   cost is building a directed walk stack (upstreamable — mathlib's own TODOs
   ask for it). Undertake when digraphs are wanted for their own sake.

## Engine and convenience features (each lands with its first client)

Gadget-style infrastructure, sequenced against P1 and the HC batch
(decided 2026-07-20):

- **Block-numbering layer** — *land with the P1 certificate; it is on that
  annex's critical path and Colorability3 and VC-deg3 already hand-rolled
  it*. A block layout is a list of (name, size) with offset arithmetic; it
  induces the mixed-radix `≃ Fin N` once, serving both the adequacy's
  numbering `ν` and the math layer's `encodeEquiv`-style bijections, and the
  per-family "program list = abstract list mapped through `ν`" lemmas read
  off it.
- **`idxOfBy` and `rangeOfLen` as derived combinators** — *land with the P1
  certificate*. The enum–filter–`listSum` idiom for "position of a label in
  a dedup'd list", and the enum-a-constructed-list idiom for index ranges,
  each packaged once with its eval lemma. No new primitives, no new cases of
  the blanket theorem — and deliberately **no** `range : nat → list nat`
  primitive, ever: a list of length `n` from a binary-encoded `n` is
  exponential in the bit-charged size model. `rangeOfLen` naming the honest
  workaround is all the ergonomics this should get.
- **Faithful-family kit** — *extract from `Graph/MaxCut/Framework.lean` as
  the opening commit of the HC batch, not before*: index list + entry
  function + injectivity + orientation rank per edge family, with
  once-and-for-all `Nodup`-of-`edgeSyms`, length, and `countP`-splitting
  lemmas for the assembled list. Today the obligations are ~200 hand-written
  lines per gadget, quadratic in the family count; HC's 12-vertex
  cover-testing component per edge is the second client that should shape
  the abstraction. HC's *component boundary* argument (a Hamiltonian path
  traverses a component in one of exactly two port-respecting ways) is
  deliberately **not** pre-built — write it inside the HC file, extract only
  if HAMILTONIAN PATH / TSP reread it.
- **New aggregates**, per the standing admission rule (output size bounded
  by input bit content; own case of the blanket theorem). Known-eligible
  candidate: `listProd` (product's bit length ≤ total bit content), whose
  client would be SUBSET PRODUCT [SP14].
- **Macro frontend** (`for`/`when`/`emit` elaborating to point-free
  `Code`): the biggest ergonomics lever, deliberately deferred until the
  annex corpus is large enough to dictate the surface language. Revisit
  right after the P1 certificate lands — that annex will be the most
  demanding yet, and should dictate what the macro layer must express.

## Blocked / long-term

- **The machine-model bridge** — a single theorem by design, blocked on
  mathlib acquiring a formalization of polynomial-time computation.
- **Planar restrictions** (planar VC, planar 3-COLORABILITY) — blocked on
  planarity in mathlib; crossover gadgets are a major undertaking anyway.
- **Prior-art mining** — the Isabelle poly-reductions repository has the
  largest comparable catalog; mine it for reduction inventory and for how
  they scale certification (pointers in the prototype notes).

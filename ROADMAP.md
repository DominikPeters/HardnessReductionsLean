# Roadmap

The prioritized work queue. When an item lands, delete it here; distilled
style rules go to `STYLE.md`, outward-facing summaries to `README.md`.
Problem selection follows Karp's 1972 paper and the Garey–Johnson appendix
(`materials/karp.txt`, `materials/garey-johnson.md`); bracketed codes below
are GJ appendix numbers. Last revised 2026-07-20.

Current state: twenty-two problems and thirty-eight reductions,
**thirty-seven of them certified end to end** — the gap is exactly the
MAX 2SAT → SIMPLE MAX CUT certificate, which is P1 below, is under way, and
must close before anything else starts. Every problem carries its representation pair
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

The correctness reduction landed 2026-07-20; the annex is under way and is the
one open gap between the correctness and certified catalogs. Everything below
builds, with no `sorry`, and the remaining work is the clause family and the
assembly.

**Done.** `FromMaxSat2/Code.lean` — the whole program, with evaluation tests
(the numbering is six contiguous blocks; `R = 6p + 1` and `m = n₀ + p + 1` are
built with `Code.indices` off lists of the right length, never from a number).
`FromMaxSat2/Adequacy.lean` — the numbering `cutNum`, its injectivity, the
bijection `cutEquiv`, the program's list lengths and index ranges, and the rail
and ladder families matched as lists. Supporting lemmas landed with their
objects: `cnfVars_decodeCNF` (the program's `vsOf` *is* `cnfVars` of the decoded
formula, in order — positions, not just membership), `varSlot_val_append_*` /
`varSlot_val_map`, `cutRelab_inl_val` / `cutRelab_inr_val`, `cutPair`,
`getElem?_cutPairs`, `getElem?_flatMap_two`, `exists_fin_two_mul`.

Two decisions worth keeping. `cutThreshold`'s guard branch is now the closed
form `frameCount + 3q + 1` rather than the constructed list's length, so the
proof never needs an entry-for-entry list equality — the decoded graph is
`fromRel`, which sees only membership. And `cutM` / `cutQ` are *definitionally*
the abstract construction's own indices, so `CutNode (cutM x) (cutQ x)` is
literally the vertex type of `maxSat2ToCutMap` and no dependent rewriting
appears anywhere.

**What is left**, in order:

1. *The clause blocks.* `Cls.splitNode t` evaluates to `cutNum` of
   `litNodeOf (cutPair φ i t).1`, and `Cls.freshNode b` to the node of the
   fresh literal. Both directions of `splitLit` at once: `Code.listNth` against
   `readPos t` returns a singleton exactly when the clause is nonempty, which
   is exactly when `slotLit?` is `some` (`slotLit?_eq_getElem?`,
   `readPos_eval`); the `some` branch resolves through `cutRelab_inl_val` and
   `slotOfCode_eval`, the `none` branch through `cutRelab_inr_val`. Then the
   block equality — the `aᵢ ≠ bᵢ` guard is a numeric test by `cutNum_inj`, and
   the attachments are `R + (4i + o)` — and membership assembled with
   `exists_fin_two_mul` and `getElem?_cutPairs`.
2. *The threshold.* `widths2Test` decides `∀ c ∈ x.1, c.length ≤ 2`; then
   `thresholdCode.eval x = cutThreshold (decodeMaxSat x)` by `cutR_eq`,
   `cutM_eq` and the `frameCount` arithmetic, on both branches.
3. *Assembly.* Adjacency of `decodeGraph (maxSat2ToCutCode.eval x)` corresponds
   to adjacency of `cutGraph` along `cutEquiv` (`ofEdgeList_adj`,
   `decodeGraph_adj`, and the three family lemmas); `exists_cut_iff_of_equiv`
   transports the cut; the chain closes through
   `simpleMaxCut_maxSat2ToCutMap_iff`.
4. Wiring: root imports, README counts back to "all certified", delete this
   item.

**Already available, do not rebuild.** The two derived combinators this annex
was expected to need already exist under other names: `slotOfCode`
(`Logic/Sat/Encoding.lean`) is the `idxOfBy` of the engine note below, with
`slotOfCode_eval` tying it to `varSlot`, and `Code.indices`
(`Cert/Language.lean`) is `rangeOfLen`, with `indices_eval`. The engine section
below has been corrected accordingly.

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
- **`idxOfBy` and `rangeOfLen`** — *already exist; nothing to build*. The
  enum–filter–`listSum` idiom for "position of a label in a dedup'd list" is
  `slotOfCode` (`Logic/Sat/Encoding.lean`), and the enum-a-constructed-list
  idiom for index ranges is `Code.indices` (`Cert/Language.lean`); each
  already carries its eval lemma, and the P1 annex uses both unchanged. The
  standing rule they embody does remain: deliberately **no**
  `range : nat → list nat` primitive, ever — a list of length `n` from a
  binary-encoded `n` is exponential in the bit-charged size model, and
  `Code.indices` off a list built to the right length is the honest
  workaround.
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

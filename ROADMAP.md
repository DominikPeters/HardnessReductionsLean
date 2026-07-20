# Roadmap

The prioritized work queue. When an item lands, delete it here; distilled
style rules go to `STYLE.md`, outward-facing summaries to `README.md`.
Problem selection follows Karp's 1972 paper and the Garey–Johnson appendix
(`materials/karp.txt`, `materials/garey-johnson.md`); bracketed codes below
are GJ appendix numbers. Last revised 2026-07-20.

Current state: twenty-two problems and thirty-eight reductions,
**all certified end to end** — the correctness catalog and the certified
catalog coincide. Every problem carries its representation pair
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

## P1 — the big constructions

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

Gadget-style infrastructure, sequenced against the HC batch (last revised
2026-07-20, after the MAX 2SAT → SIMPLE MAX CUT certificate landed):

- **Block-numbering layer** — *extract with the next numbering client*.
  The MAX 2SAT → SIMPLE MAX CUT annex hand-rolled it a **third** time
  (`cutNum`, six contiguous blocks, `cutNum_inj` by block-range disjointness
  plus one mixed-radix argument), after Colorability3 and VC-deg3. A block
  layout is a list of (name, size) with offset arithmetic; it induces the
  mixed-radix `≃ Fin N` once (the `cutEquiv` of that annex), serving both the
  adequacy's numbering and the math layer's `encodeEquiv`-style bijections,
  and the per-family "program list = abstract list mapped through the
  numbering" lemmas read off it. Three hand-rolled instances is enough shape;
  extract when the fourth appears (HC's selector/component numbering is a
  candidate).
- **`idxOfBy` and `rangeOfLen`** — *exist; nothing to build*. The
  enum–filter–`listSum` idiom for "position of a label in a dedup'd list" is
  `slotOfCode` (`Logic/Sat/Encoding.lean`), and the enum-a-constructed-list
  idiom for index ranges is `Code.indices` (`Cert/Language.lean`); each
  carries its eval lemma, and the MAX 2SAT → SIMPLE MAX CUT annex used both
  unchanged. The standing rule they embody remains: deliberately **no**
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
  annex corpus is large enough to dictate the surface language. The
  MAX 2SAT → SIMPLE MAX CUT annex — the most demanding yet, with its
  environment-threaded clause pass and slot-table reads — is now the concrete
  reference for what that layer must express; revisit before the next large
  gadget certificate.

## Blocked / long-term

- **The machine-model bridge** — a single theorem by design, blocked on
  mathlib acquiring a formalization of polynomial-time computation.
- **Planar restrictions** (planar VC, planar 3-COLORABILITY) — blocked on
  planarity in mathlib; crossover gadgets are a major undertaking anyway.
- **Prior-art mining** — the Isabelle poly-reductions repository has the
  largest comparable catalog; mine it for reduction inventory and for how
  they scale certification (pointers in the prototype notes).

# Roadmap

The prioritized work queue. When an item lands, delete it here; distilled
style rules go to `STYLE.md`, outward-facing summaries to `README.md`.
Problem selection follows Karp's 1972 paper and the Garey–Johnson appendix
(`materials/karp.txt`, `materials/garey-johnson.md`); bracketed codes below
are GJ appendix numbers. Last revised 2026-07-19.

Current state: seventeen problems and thirty-three reductions, **all of them
certified end to end**. The certified subgraph is again the whole graph: GRAPH
K-COLORABILITY and GRAPH 3-COLORABILITY landed with their mathematical layer
only on 2026-07-19 and acquired their certificates the same day. The standing
milestone is that the two graphs coincide; keep it that way. The graph domain
additionally carries its representation theorems (2026-07-19,
`Graph/Representation.lean`): every abstract graph problem provably
interreduces with its concrete encoding, so certified conclusions transfer to
the abstract problems by composition. The remaining domains are queued below.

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

## P1 — first structural "hard even if": degree-bounded VERTEX COVER

VERTEX COVER hard even on graphs of bounded maximum degree, from
3SAT-OCC3 — this is the reason OCC3 is in the catalog. mathlib has
`SimpleGraph.degree`; the bound is decidable on bundled instances and
readable off the concrete edge list. Start with the bound the occurrence
graph actually delivers (each occurrence sees ≤ 2 clause-mates and ≤ 2
conflicts), tighten to the literature's degree 3 afterwards if the gadget
cooperates. Establishes the pattern for every future graph restriction
(planarity stays blocked on mathlib, see the last section).

## P1 — catalog wave: the missing basic problems and cheap descendants

Roughly in order:

1. **NOT-ALL-EQUAL 3SAT** [LO3] ← 3SAT, then **SIMPLE MAX CUT** [ND16
   restriction] ← NAE3SAT: a new Logic entry plus the first genuinely
   quantitative graph problem, in the smallest dose (unit weights; the
   weighted version can wait for a weights convention).
2. **KNAPSACK (0-1 decision form)** [MP9] ← SUBSET SUM: near-trivial filler;
   first two-list `Numbers/` instance type.

## P2 — the big constructions

1. **Digraph domain pilot: FEEDBACK VERTEX SET and FEEDBACK ARC SET**
   [GT7, GT8] ← VERTEX COVER (Karp). Prerequisite for everything directed:
   `Digraph/` (or `Graph/` growth) with instance types, concrete encoding,
   decode. mathlib's digraph API is thin — expect to define what's needed
   directly, as DOMINATING SET did for domination. These two constructions
   are small; shake out the digraph encoding here, not on HC.
2. **DIRECTED HAMILTONIAN CIRCUIT** [GT38] ← VERTEX COVER: the cover-testing
   gadget, the largest single construction on this list.
3. **UNDIRECTED HAMILTONIAN CIRCUIT** [GT37] ← directed (3-way vertex
   split), **HAMILTONIAN PATH** [GT39], **TSP** [ND22] ← HC (unit
   weights): all cheap once (2) lands.
4. **STEINER TREE** [ND12] ← X3C (whose entry has landed): needs edge weights
   and subtree/connectivity predicates (`SimpleGraph.Connected` exists).
5. **3-PARTITION** [SP15] ← 3DM via 4-PARTITION (GJ §4.2). The numbers in
   the construction are polynomially bounded, so the reduction is honest in
   the bit-charged size model. The *strong* NP-hardness statement (hardness
   under unary encoding) is a theorem about a different encoding — treat as
   a deliberate size-model case study and record the design decision.
6. **0-1 INTEGER PROGRAMMING** [MP1] ← SAT (Karp's first reduction): forces
   the signed-number decision (a `Ty` extension vs. an inequality normal
   form avoiding negatives). Defer until a second client for signed weights
   appears.

## Engine and convenience features (each lands with its first client)

- **New aggregates**, per the standing admission rule (output size bounded
  by input bit content; own case of the blanket theorem). Known-eligible
  candidate: `listProd` (product's bit length ≤ total bit content), whose
  client would be SUBSET PRODUCT [SP14].
- **Representation theorems for the remaining domains** (Logic, Sets,
  Numbers). The pattern is fixed by the graph domain
  (`Graph/Representation.lean`, 2026-07-19; STYLE.md § Representation
  theorems): one noncomputable encode per domain, one round-trip
  correspondence lemma, then one pair per problem through its entry's
  renaming-invariance lemma — writing the missing invariance lemmas at
  their entries first. SAT next (variable relabeling;
  `CNF.satisfiable_relabel` may already carry the content), then the set
  systems (SetSystemInstance, 3DM, X3C — the `_iff_of_equiv` lemmas exist),
  then numbers (lists of naturals; the equiv is on positions).
- **Macro frontend** (`for`/`when`/`emit` elaborating to point-free
  `Code`): the biggest ergonomics lever, deliberately deferred until the
  annex corpus is large enough to dictate the surface language. Revisit
  after the P1 wave.

## Blocked / long-term

- **The machine-model bridge** — a single theorem by design, blocked on
  mathlib acquiring a formalization of polynomial-time computation.
- **Planar restrictions** (planar VC, planar 3-COLORABILITY) — blocked on
  planarity in mathlib; crossover gadgets are a major undertaking anyway.
- **Prior-art mining** — the Isabelle poly-reductions repository has the
  largest comparable catalog; mine it for reduction inventory and for how
  they scale certification (pointers in the prototype notes).

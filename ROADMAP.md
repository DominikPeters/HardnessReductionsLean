# Roadmap

The prioritized work queue. When an item lands, delete it here; distilled
style rules go to `STYLE.md`, outward-facing summaries to `README.md`.
Problem selection follows Karp's 1972 paper and the Garey–Johnson appendix
(`materials/karp.txt`, `materials/garey-johnson.md`); bracketed codes below
are GJ appendix numbers. Last revised 2026-07-19.

Current state: nineteen problems and thirty-five reductions, **all of them
certified end to end**, and every problem carries its representation pair
(one `Representation.lean` per domain): each abstract problem provably
interreduces with its concrete encoding, so certified conclusions transfer to
the abstract problems by composition, across domains as well as within one.
The standing milestone is that the correctness catalog and the certified
catalog coincide; keep it that way. A new entry lands with its certificate
and its representation pair in the same batch — the pair is one line per
problem once the domain's encoding exists.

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

VERTEX COVER hard even on graphs of maximum degree ≤ 3, by GJS Theorem 2.6
(`materials/gjs-1976/markdown.md` line 679): a circuit of `2m(i)` nodes per
variable — one `T`/`F` slot pair per occurrence — a triangle of fresh nodes
per clause, one connection edge per occurrence, cover threshold `5p`. It
reduces from plain 3SAT: the circuit spreads a variable's occurrences, so no
occurrence bound is needed and OCC3 is not on this path (it stays in the
catalog on its own merits). mathlib has `SimpleGraph.degree`; the bound is
decidable on bundled instances and readable off the concrete edge list.

State the restriction as `≤ 3`, not `= 3`. The construction is not cubic —
each slot pair carries its connection edge on one side only, so half the
slot nodes have degree 2 — and the sharpest-restriction principle says to
state what the proof delivers. The degree-3 literature is genuinely two
claims: GJS prove maximum degree ≤ 3 (optimal among ≤-bounds — degree ≤ 2
is polynomial), while the book's GT1/GT20 comment asserts *cubic planar*
from a citation cluster ([GJS 1976] + [GJ 1977a] + [Maier–Storer 1977])
that the primary construction does not support by itself. Regularity
(`= 3`) would be a separate padding reduction with its own source; add it
only when a descendant needs it, and record the citation question when it
lands. Junk note: a once-occurring variable's "circuit" of two nodes
degenerates to a single edge, so the edge list must not emit it twice.
Establishes the pattern for every future graph restriction (planarity stays
blocked on mathlib, see the last section).

## P1 — MAX 2SAT and SIMPLE MAX CUT: the first counting predicates

The route is Garey–Johnson–Stockmeyer's original two-step proof — the
transformation [ND16] itself files — not the modern NAE3SAT one:
Papadimitriou's construction needs parallel edges, which `SimpleGraph`
decoding collapses, and repairing it for simple graphs re-derives GJS's
ladder machinery anyway. (NAE3SAT stays; its natural descendant here is SET
SPLITTING [SP4].) The obstacle in both steps is not the gadget but the
*counting*: every catalog predicate so far only exhibits or bounds a set.
Expect the mathematical layer to be the expensive half for once, and budget
for it. Full text of the paper: `materials/gjs-1976/markdown.md`.

1. **MAX 2SAT** [LO5] ← 3SAT (GJS Theorem 1.1, line 87): per source clause,
   ten clauses over one fresh variable, threshold `7m` — a satisfied clause
   admits exactly seven of its ten, an unsatisfied one at most six. The
   catalog's first counting predicate ("at least `k` clauses satisfied",
   which is `List.countP`) in the cheapest possible setting: counting on
   lists, before it entangles with graph structure. The paper's WLOG — pad a
   short clause by repeating a literal — is exactly what the promise-free
   discipline absorbs.
2. **SIMPLE MAX CUT** [ND16 restriction] ← MAX 2SAT (GJS Theorem 1.2,
   line 98): `T`/`F` rails of `3p + 1` nodes joined completely
   bipartitely, a ladder of `3p + 1` disjoint 3-edge paths per variable,
   two or three clause edges; threshold `|A₁| + 2k`. The amplification
   argument — a partition breaking a rail or a ladder loses more than the
   at most `3p` clause edges can repay — is arbitrary-witness reasoning
   plus counting, in its simplest graph form. Unit weights only, the
   weighted version waiting for a weights convention. Node families are
   ranges and edge families rectangles, so the certificate is `Code.cross`
   shapes despite the quadratic size.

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
4. **3-PARTITION** [SP15] ← 3DM via 4-PARTITION (GJ §4.2). The numbers in
   the construction are polynomially bounded, so the reduction is honest in
   the bit-charged size model. The *strong* NP-hardness statement (hardness
   under unary encoding) is a theorem about a different encoding — treat as
   a deliberate size-model case study and record the design decision.
5. **0-1 INTEGER PROGRAMMING** [MP1] ← SAT (Karp's first reduction): forces
   the signed-number decision (a `Ty` extension vs. an inequality normal
   form avoiding negatives). Defer until a second client for signed weights
   appears.
6. **The digraph domain: FEEDBACK VERTEX SET and FEEDBACK ARC SET**
   [GT7, GT8] ← VERTEX COVER (Karp), and **DIRECTED HAMILTONIAN CIRCUIT**
   [GT38]. A separate project, and *not* a prerequisite for HC: the
   constructions themselves are small, but mathlib's `Digraph/` is a
   lattice-theory file with no walk, cycle, or connectivity API, so the real
   cost is building a directed walk stack (upstreamable — mathlib's own TODOs
   ask for it). Undertake when digraphs are wanted for their own sake.

## Engine and convenience features (each lands with its first client)

- **`Graph/EdgeList.lean`** — the list-based gadget-graph helper, decided in
  preference to the relation-based one the Hamiltonicity survey once
  suggested (see the survey's addendum for why the relation interface
  loses): `ofEdgeList` = `fromRel` of membership in an explicit pair list,
  with the adjacency lemma, the generic `DecidableRel` via
  `decidable_of_iff (∃ p ∈ l, p = (u, v))`, and — the actual payoff —
  neighbour-set/degree lemmas over the list, with `fromRel`'s collapsing of
  duplicates and reversed orientations handled once. Build it when
  degree-bounded VERTEX COVER starts: that is the second client of the
  construction shape (`satColorGraph` is the first — promote it onto the
  helper in the same commit) and the first client of the counting half,
  which SIMPLE MAX CUT (cut sizes) and HAMILTONIAN CIRCUIT (degree-2
  forcing) then reuse.
- **New aggregates**, per the standing admission rule (output size bounded
  by input bit content; own case of the blanket theorem). Known-eligible
  candidate: `listProd` (product's bit length ≤ total bit content), whose
  client would be SUBSET PRODUCT [SP14].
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

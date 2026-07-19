# Roadmap

The prioritized work queue. When an item lands, delete it here; distilled
style rules go to `STYLE.md`, outward-facing summaries to `README.md`.
Problem selection follows Karp's 1972 paper and the Garey–Johnson appendix
(`materials/karp.txt`, `materials/garey-johnson.md`); bracketed codes below
are GJ appendix numbers. Last revised 2026-07-19.

Current state: twenty-one problems and thirty-seven reductions, **all of them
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

## P1 — SIMPLE MAX CUT: counting, in graph form

MAX 2SAT landed (2026-07-19), bringing the catalog its first counting
predicate — `CNF.numSat`, a `List.countP` — and the block-by-block toolkit
that reasons about one (`Counting.lean`: an upper bound per block rejects
junk, and a forcing step extracts the witness). The second step of
Garey–Johnson–Stockmeyer's original proof remains. That route — the
transformation [ND16] itself files — was chosen over the modern NAE3SAT one:
Papadimitriou's construction needs parallel edges, which `SimpleGraph`
decoding collapses, and repairing it for simple graphs re-derives GJS's
ladder machinery anyway. (NAE3SAT stays; its natural descendant here is SET
SPLITTING [SP4].) The obstacle is not the gadget but the counting entangling
with graph structure. Full text of the paper: `materials/gjs-1976/markdown.md`.

1. **SIMPLE MAX CUT** [ND16 restriction] ← MAX 2SAT (GJS Theorem 1.2,
   line 98): `T`/`F` rails of `3p + 1` nodes joined completely
   bipartitely, a ladder of `3p + 1` disjoint 3-edge paths per variable,
   two or three clause edges; threshold `|A₁| + 2k`. The amplification
   argument — a partition breaking a rail or a ladder loses more than the
   at most `3p` clause edges can repay — is arbitrary-witness reasoning
   plus counting, in its simplest graph form. Unit weights only, the
   weighted version waiting for a weights convention. Node families are
   ranges and edge families rectangles, so the certificate is `Code.cross`
   shapes despite the quadratic size. Note that the slot apparatus now sits
   at domain level (`Logic/Slots.lean`, `Logic/Slots/Code.lean`) with two
   clients, both at width three; this is the reduction that would want it at
   width two, and so the one that decides whether the width becomes a
   parameter or the file grows a second instantiation.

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

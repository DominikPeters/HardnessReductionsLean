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
   VERTEX COVER, PARTITION, HAMILTONIAN CIRCUIT, CLIQUE), all six are now
   present; HAMILTONIAN CIRCUIT, the last to land, unlocks an appendix
   section of descendants.
4. **Engine features on demand only.** A combinator or primitive lands with
   the first certificate that needs it, never speculatively — the same
   discipline that keeps the blanket theorem's induction tractable.

## P1 — the big constructions

1. **The HAMILTONIAN CIRCUIT certificate.** The correctness half landed
   2026-07-21 (`Graph/HamiltonianCircuit/FromVertexCover.lean`,
   Garey–Johnson Thm 3.4): the twelve-node cover-testing components, the
   chains, the `k` selectors, both directions, and the three-way instance
   map. What is outstanding is its annex — `FromVertexCover/Code.lean` (the
   program) and `Adequacy.lean` (the `CertifiedReduction`). **This is the
   library's only gap between the correctness catalog and the certified
   catalog, and by the rule above it closes before the next entry starts.**
   It is also the first *non-straight-line* certificate: the instance map
   branches three ways, so the program needs `Code.branch` over a computed
   comparison, and the two degenerate branches emit fixed instances. Plan and
   layout: `materials/hc-design-2026-07-21.md` §7. Note that the
   mathematical layer's edge list is noncomputable (it orients each edge by
   choice); the certificate builds its own concrete list from the encoded
   instance, as SubsetSum ← VERTEX COVER already does.
2. **HAMILTONIAN PATH** [GT39] and **TSP** [ND22] ← HC (unit weights): both
   cheap once the HC entry is complete; the correctness half they build on is
   already in place.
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
   under unary encoding) is a theorem about a different encoding; the design
   is fixed (`materials/unary-design-2026-07-21.md`): unary `n` is a list of
   length `n` (`Ty.unary := .list .bool` abbrev, decoder `List.length`) — no
   engine change, since `Ty.size` already charges lists by length. Derived
   `unary*` combinators with `unaryVal`-phrased eval lemmas land in a
   domain-level gadget pair `Numbers/Unary.lean` + `Numbers/Unary/Code.lean`
   (strict rule: annexes build unary values only through the sugar, so the
   eval simp set stays complete; override needs a recorded reason). The
   certified reduction targets the unary concrete problem; the binary
   statement follows by composing with the certified unary → binary program,
   and the case-study artifact is `no_binary_to_unary`: the blanket theorem
   as a lower bound, proving binary → unary is not a `Code` program.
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

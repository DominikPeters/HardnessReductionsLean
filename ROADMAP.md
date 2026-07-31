# Roadmap

The prioritized work queue. When an item lands, delete it here; distilled
style rules go to `STYLE.md`, outward-facing summaries to `README.md`.
Problem selection follows Karp's 1972 paper and the Garey–Johnson appendix
(`materials/karp.txt`, `materials/garey-johnson.md`); bracketed codes below
are GJ appendix numbers. Last revised 2026-07-31.

Current state: twenty-seven problems and forty-three reductions, all
certified end to end except 4-PARTITION → 3-PARTITION, whose certificate is
item 1 below. Every problem carries its representation pair
(one `Representation.lean` per domain): each abstract problem provably
interreduces with its concrete encoding, so certified conclusions transfer to
the abstract problems by composition, across domains as well as within one.
The standing milestone is that the correctness catalog and the certified
catalog coincide; keep it. A new entry lands with its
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

1. **The 3-PARTITION certificate.** The reduction 4-PARTITION → 3-PARTITION
   is in the catalog (`Numbers/Partition3/FromPartition4.lean`) but not yet
   certified, which is the one gap between the correctness catalog and the
   certified catalog — close it before starting another entry. The program
   emits, in unary against `NumberTargetUnaryTy`: one regular number per
   input number, two pairing numbers per *ordered pair* of distinct inputs
   (a `Code.cross` of the input list with itself, diagonal filtered out), and
   one filler per pool entry beyond the first `n` (the enumerate-and-filter
   idiom `unarySub` already uses). The adequacy proof's shape is the
   4-PARTITION annex's: designate the tagged element type
   `α ⊕ (pool × Bool) ⊕ Fin F`, number it with `Cert/Numbering.lean`, and
   transport.

   One thing to know before starting: the construction needs `n = len / 4`
   (the part count, which fixes the filler count `|pool| − n`), and the
   language has **no division or remainder primitive** — deliberately, since
   neither is needed to express a reduction. It is not needed here either:
   cross the enumerated input list with itself and keep the entries whose
   indices satisfy `4 * i = j`, and the surviving list has length exactly
   `⌈len / 4⌉`. The same list decides the branch condition `4 ∣ len`, as
   `len = 4 * (that list's length)`. Reach for that idiom rather than for a
   new primitive.
2. **STEINER TREE** [ND12] ← X3C: the second tenant of `Networks/`, which now
   has a weights convention to reuse (`Networks/Encoding.lean`: an association
   list keyed by an index pair, absent means the junk default). Needs edge
   weights on a *graph* rather than a full matrix, and subtree/connectivity
   predicates (`SimpleGraph.Connected` exists).
3. **CUBIC restrictions** — VERTEX COVER (and INDEPENDENT SET) on *regular*
   degree-3 graphs, `= 3` rather than the `≤ 3` now in the catalog. A separate
   padding reduction with its own source: Garey–Johnson–Stockmeyer's Theorem
   2.6 delivers the bound, not the regularity (half its circuit vertices have
   degree two), while the book's GT1/GT20 comment asserts *cubic planar* from a
   citation cluster ([GJS 1976] + [GJ 1977a] + [Maier–Storer 1977]) that the
   primary construction does not support by itself. Land it when a descendant
   needs regularity, and settle the citation question then.
4. **0-1 INTEGER PROGRAMMING** [MP1] ← SAT (Karp's first reduction): forces
   the signed-number decision (a `Ty` extension vs. an inequality normal
   form avoiding negatives). Defer until a second client for signed weights
   appears.
5. **The digraph domain: FEEDBACK VERTEX SET and FEEDBACK ARC SET**
   [GT7, GT8] ← VERTEX COVER (Karp), and **DIRECTED HAMILTONIAN CIRCUIT**
   [GT38]. A separate project, and *not* a prerequisite for HC: the
   constructions themselves are small, but mathlib's `Digraph/` is a
   lattice-theory file with no walk, cycle, or connectivity API, so the real
   cost is building a directed walk stack (upstreamable — mathlib's own TODOs
   ask for it). Undertake when digraphs are wanted for their own sake.

## Engine and convenience features (each lands with its first client)

Gadget-style infrastructure, sequenced against the HC batch (last revised
2026-07-22, after the block-numbering layer landed in `Cert/Numbering.lean`
with all six annex numberings migrated onto it):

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

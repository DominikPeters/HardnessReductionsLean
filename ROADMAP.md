# Roadmap

The prioritized work queue. When an item lands, delete it here; distilled
style rules go to `STYLE.md`, outward-facing summaries to `README.md`.
Problem selection follows Karp's 1972 paper and the Garey–Johnson appendix
(`materials/karp.txt`, `materials/garey-johnson.md`); bracketed codes below
are GJ appendix numbers. Last revised 2026-07-31.

Current state: thirty-one problems and forty-seven reductions, every one
certified end to end. Every problem carries its representation pair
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

1. **The packing–scheduling axis**, sharing one toolkit. The catalog holds
   3-PARTITION — Garey–Johnson's own reason for it is the sequencing section —
   and spends it nowhere; Garey–Johnson's A5 (*sequencing and scheduling*) is
   absent. BIN PACKING has landed from PARTITION; what remains:
   - **BIN PACKING** [SR1] ← 3-PARTITION *inside* `ThreePartitionWindow`
     (bins = `n/3`, capacity `B`), which is where the window condition finally
     earns its keep and where BIN PACKING becomes strongly hard.
   - **MULTIPROCESSOR SCHEDULING** [SS8] ← BIN PACKING, the first tenant of
     `Scheduling/`. Karp's JOB SEQUENCING neighbourhood, and the entry with
     the actual mathematics: the data map is the identity up to re-pairing, so
     the whole reduction *is* the theorem that a schedule for `m` processors
     meeting deadline `D` exists iff the tasks split into `m` groups of total
     length `≤ D`. Forward is prefix-sum packing; backward is interval
     colouring (remove the last-starting task; its conflicts all run at its
     own start time, so `≤ m - 1` colours are blocked). PARTITION →
     MULTIPROCESSOR SCHEDULING then exists by composition, and the strong
     version follows from the 3-PARTITION bin-packing entry the same way.
   - **SEQUENCING WITH RELEASE TIMES AND DEADLINES** [SS1] ← 3-PARTITION
     (Garey–Johnson 1977b, §4.2): the real gadget of the group. `m - 1`
     unit-length enforcer tasks with release `i(B+1) - 1` and deadline
     `i(B+1)` cut the line into `m` blocks of length `B`, and the window
     condition forces three size-tasks per block. Karp's JOB SEQUENCING node,
     and the first certificate whose emitted numbers depend arithmetically on
     a task's index.
2. **CUBIC restrictions** — VERTEX COVER (and INDEPENDENT SET) on *regular*
   degree-3 graphs, `= 3` rather than the `≤ 3` now in the catalog. A separate
   padding reduction with its own source: Garey–Johnson–Stockmeyer's Theorem
   2.6 delivers the bound, not the regularity (half its circuit vertices have
   degree two), while the book's GT1/GT20 comment asserts *cubic planar* from a
   citation cluster ([GJS 1976] + [GJ 1977a] + [Maier–Storer 1977]) that the
   primary construction does not support by itself. Land it when a descendant
   needs regularity, and settle the citation question then.
3. **0-1 INTEGER PROGRAMMING** [MP1] ← SAT (Karp's first reduction): forces
   the signed-number decision (a `Ty` extension vs. an inequality normal
   form avoiding negatives). Defer until a second client for signed weights
   appears.
4. **DIRECTED HAMILTONIAN CIRCUIT** [GT38] ← HAMILTONIAN CIRCUIT, by
   bidirection (`Digraph.ofSimpleGraph` again: directed Hamiltonian circuits
   of a bidirected graph are its undirected Hamiltonian cycles), which
   supersedes Karp's own VERTEX COVER → DIRECTED HC now that undirected HC is
   in the catalog. This is where the directed walk stack the feedback problems
   avoid becomes unavoidable: a Hamiltonicity predicate has to speak about
   walks, and mathlib's `Digraph/` has none. Scope that first — list-based
   closed walks, or an upstreamable `Digraph.Walk` — since the rest is small.
   DIRECTED HAMILTONIAN PATH then follows as HC → HP did.

## P2 — smaller entries

1. **ONE-IN-THREE 3SAT** [LO4] ← 3SAT (Schaefer 1978b): the third question the
   catalog can ask of a width-3 CNF instance — exactly one true literal per
   clause, beside 3SAT's *some* and NAE3SAT's *some but not all*. A new
   `Clause.One` predicate in the `Clause.Nae` mould, restricted to width 3,
   plus the four-fresh-variable chain per clause. Unlike NAE3SAT it has **no
   complementation symmetry** to fix a variable with, so the gadget's
   correctness cannot borrow NAE3SAT's proof shape.
2. **MONOTONE ONE-IN-THREE 3SAT** — the same question with no negated literal
   anywhere (Garey–Johnson's comment under [LO4]); a further reduction out of
   the previous entry, replacing each negated literal by a fresh variable
   forced complementary to it. Positive exact-one clauses are exact covers by
   3-sets read as a formula, so this is also a second, literal-free route into
   X3C. Not to be confused with **MONOTONE 3SAT** (Gold 1974, the comment under
   [LO2]: every clause all-positive or all-negative, ordinary satisfaction),
   which is a separate entry and a separate reduction.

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
- **FEEDBACK ARC SET on tournaments** — `Problem.restrict` with the tournament
  condition (exactly one arc per unordered pair, decidable, so weakening
  works). Hardness is not in Karp or Garey–Johnson: the literature route runs
  through Ailon–Charikar–Newman / Alon / Charbit–Thomassé–Yeo, whose
  constructions use randomization or blow-ups and need real scoping before
  formalization. The catalog-side anchor for weighted-tournament questions
  (Kemeny is weighted FAS on the majority tournament).
- **Prior-art mining** — the Isabelle poly-reductions repository has the
  largest comparable catalog; mine it for reduction inventory and for how
  they scale certification (pointers in the prototype notes).

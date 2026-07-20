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

## P1 — SIMPLE MAX CUT: counting, in graph form (in progress)

**State as of 2026-07-20.** Three commits in; the entry and the split step
are landed and building, the graph construction is not started. What exists:

- `Graph/MaxCut.lean` — the catalog entry. `cutSize` counts `edgeFinset`
  entries whose endpoints get different colours, the witness being a
  `Bool`-colouring rather than GJS's `N = S₁ ∪ S₂`. **Standing alone**, not
  restricting a weighted [ND16], since `GraphThresholdInstance` carries no
  weights; when a weights convention arrives this becomes the restriction.
- `Graph/EdgeList.lean` — `edgeSyms` and `edgeFinset_ofEdgeList`, plus
  `cutSize_ofEdgeList` in `MaxCut.lean`: the bridge from the graph objective
  to `countP`. **Faithfulness** (loop-freeness + `Nodup` on the symmetrized
  list) is a hypothesis, and both halves are spent in different places —
  loop-freeness identifies the edge set, `Nodup` turns its cardinality back
  into a length. A `decide` example pins why: one edge written twice cuts 1
  where the `countP` says 2.
- `Graph/MaxCut/FromMaxSat2.lean` — the split, complete:
  `maxSatAtLeast_splitCNF` says the split formula reaches `p + k` exactly when
  the source reaches `k`.
- `Logic/Slots.lean` is now parameterized by width; this reduction is its
  width-two client.

**The empty clause, settled.** GJS's split assumes clauses of exactly two
literals. Width one is positional (slots). Width *zero* is not, and it is the
one place this reduction cannot borrow the guarding trick used elsewhere: the
source problem *counts*, so a formula with an empty clause is a legitimate
yes-instance and the clause must be represented, not rejected. `splitLit`
represents it by reading `cᵢ` itself, so the block is `[cᵢ, cᵢ]`, `[¬cᵢ, ¬cᵢ]`
— satisfied exactly once however `cᵢ` falls. Consequence: GJS's `aᵢ ≠ bᵢ`
guard on `A₂` is **load-bearing, not vacuous** — it is what keeps that block's
clause edge, a loop, out of the graph. The threshold shift is uniformly `p`,
with no correction term (brute-forced over all widths and polarities).

**What remains, in order.** Design revised 2026-07-20 after review: relabel
*first*, then a standalone framework over literal pairs. The earlier plan
threaded `varSlot` through the graph, which would have made injectivity of the
variable indexing load-bearing *inside* the graph correctness (colliding
indices merge ladders); the library already owns the lemma that spends
injectivity exactly once (`CNF.maxSatAtLeast_relabel_of_injOn`), so the chain
is φ → split → relabel to `Fin (n+1)` → framework.

1. *Pairs as the split's primary view* (`FromMaxSat2.lean`): `splitPairs φ`
   with `splitCNF φ = cnfOfPairs (splitPairs φ)` by definitional glue, plus
   the distinctness fact `((splitPairs φ).map fun p ↦ s(p.1, p.2)).Nodup` —
   every block carries `cᵢ`, at opposite polarities within a block. GJS's
   Theorem 1.2 hypotheses become: "exactly two literals" is the *type*,
   "no two clauses identical" is that one `Nodup`, which is literally the
   faithfulness input the edge-list bridge asks for.
2. *The framework* (`Graph/MaxCut/Framework.lean`): stated over
   `cs : List (Literal (Fin m) × Literal (Fin m))`, `q = cs.length`,
   `R = 3q + 1`. Nodes: three rectangles — rails `Bool × Fin R`, ladders
   `Bool × Fin m × Fin R`, literals `Bool × Fin m` — over *all* of `Fin m`,
   no occurrence filtering; a non-occurring variable's ladder is free and no
   clause edge touches it, so `varSlot`'s junk index is harmless and
   `|A₁| = R² + 3mR` is a closed form. Edge grouping follows the proofs, not
   the paper's four flat families: rail edges in columns (`T_k` joined to
   every `F_j` — the column is the amplification unit for a split rail),
   ladder edges in 3-paths per `(w, j)` (`x_w — f_wj — t_wj — x̄_w`, the unit
   for a co-sided literal pair), clause edges in blocks per `i` (the pair
   edge, guarded on node distinctness, plus rail attachments `F_{2i+1}`,
   `F_{2i+2}`, parity-separated). Faithfulness: per-family `Nodup` on
   rectangles plus constructor-shape disjointness; the only non-rectangle
   input is step 1's pair `Nodup`. Single export:
   `(∃ χ, |A₁| + 2t ≤ cutSize) ↔ (∃ τ, t ≤ numSatPairs τ cs)`. The central
   lemma — under F-alignment and literal anti-alignment, a clause block's
   good count is *exactly* `2·(satisfied)`, empty-clause blocks included —
   serves both directions; the amplification (`bad ≤ 3q < R` forces
   alignment) only ever reasons about inconsistent partitions.
3. *The composition* (`FromMaxSat2.lean`): relabel `splitPairs` along
   `varSlot (cnfVars ψ)`, transport the count by the existing relabel lemmas,
   instantiate the framework at `m = n + 1`, and guard the threshold in the
   maximization idiom — `|A₁| + 2(p + k)` when every source clause has width
   at most two, one past the edge-list length (unreachable by `cutSize_le`)
   otherwise.
4. *Certificate annex, representation pair, then wiring* (README counts,
   STYLE lessons, deleting this item).

**Note on the invariant.** `SIMPLE_MAX_CUT` is currently a catalog entry with
no hardness proof, so the catalog is briefly ahead of the reduction list. This
is a known transient of this batch, not a gap between the correctness and
certified catalogs — there is no reduction yet to certify. Close it before
starting anything else.

### Original plan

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

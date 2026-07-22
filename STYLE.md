# Style and proof-engineering guide

The accumulated lore of this library: how to state a reduction, how to build a
gadget, how to write a certificate annex, and the tactic failures that recur
here often enough to be worth naming. `CLAUDE.md` holds what is true of every
session — build, architecture, file layout, the handful of conventions that
shape every file. This holds what is true of a *particular* job.

Read the relevant section before starting:

| Doing this | Read |
| --- | --- |
| Adding a catalog entry (a new problem) | [Stating a problem](#stating-a-problem) |
| Writing a reduction's correctness proof | [Stating a reduction](#stating-a-reduction) |
| Building a gadget (a new graph/set/formula from an old one) | [Building a gadget](#building-a-gadget) |
| Writing a `Code.lean` / `Adequacy.lean` / `Certified.lean` | [Certificate annexes](#certificate-annexes) |
| Connecting a domain's bundled problems to their concrete encodings | [Representation theorems](#representation-theorems) |
| Anything, when a tactic misbehaves | [Tactic failure modes](#tactic-failure-modes) |
| Adding a `Code` constructor | [Adding a `Code` primitive](#adding-a-code-primitive) |

New lessons land here, not in `CLAUDE.md`, and land at the same time as the
work that taught them. A lesson is worth writing down when it cost more than a
few minutes and would cost that again; cite the precedent that taught it, so
the next reader can go look at working code.

## Stating a problem

A catalog entry owes its *future* gadgets two lemmas. Both get crossed twice by
every reduction into the problem, so stating them once at the entry is what
keeps them out of the annexes.

- **A renaming-invariance lemma**, whenever a gadget will *tag* the problem's
  elements (`matching3D_iff_of_equiv`, `exactCover3_iff_of_equiv`,
  `colorable_iff_of_equiv`, `cliqueCoverable_iff_of_equiv`). This is what lets
  a certificate transport a tagged
  construction onto positions, and it is reusable by every later reduction into
  that problem. State it with the adjacency/membership correspondence as a
  hypothesis rather than as a bundled iso — that is the form certificates
  produce.
- **A renaming-invariance lemma is harder when the witness is *indexed*.** If
  the problem quantifies over a witness whose type mentions `Fin (Fintype.card
  x.V)` — TSP's tour is an enumeration `Fin (card V) ≃ V` — then renaming the
  elements renames the witness's *index type* as well, and the invariance
  lemma has to transport along `finCongr (Fintype.card_congr e)`. Budget for
  one extra lemma: whatever index operation the statement uses must be shown to
  commute with a cast (`cast_finRotate`). Everything else in the proof is
  `Fintype.sum_equiv` and `simp [Fin.cast_cast, Fin.cast_eq_self]`.
- **Cyclic successors: `finRotate`, not `· + 1`.** `(1 : Fin n)` needs a
  `NeZero n` instance, which a problem statement quantifying over
  `Fin (Fintype.card x.V)` cannot supply — the instance's carrier may be empty.
  `finRotate` is total in `n`, so it is the successor a *statement* can use;
  `Cycle.lean`'s `val_finRotate` converts it to the `if`-form a certificate
  computes, and every case split about it is then `split_ifs <;> omega`.
- **An unbundling lemma**, whenever mathlib offers only a bundled form.
  `colorable_iff_exists_fun` turns mathlib's `Colorable` (a `Nonempty` of a
  graph hom into a complete graph) into the bare separating function that both
  directions of every proof actually use.

**State the sharpest restriction your construction actually delivers**, even
when a sibling entry states a weaker one. 3SAT's restriction is width `≤ 3`
because clause splitting keeps narrow clauses as they are; NAE3SAT's is width
`= 3` because its gadget emits triples. The asymmetry looks like an
inconsistency and is the opposite of one — a restriction is a *theorem about
the reduction into it*, so weakening it to match a neighbour throws away
hardness that was already proved, and the descendants (SIMPLE MAX CUT wants
exactly three) would have to win it back. Say in the docstring why the two
differ, since the next reader will wonder.

**A counting predicate needs a counting twin of every transport lemma the
entry already has.** Satisfiability is invariant under anything preserving
*some* witness; a count is invariant only under maps preserving the counted
objects one for one. So `CNF.numSat` could not reuse a single lemma of
`Logic/Sat.lean` — `sat_congr`, `satisfiable_relabel_of_injOn` and the rest
each needed a `numSat_…` counterpart (`Logic/MaxSat.lean`). Budget for that
when adding the first counting entry of a domain: the twins are short, but
there is one per transport lemma and the representation pair needs them all.
The compensation is that relabeling now needs *no* injectivity to preserve the
count (`numSat_relabel` is `List.countP_map`); injectivity comes back only for
the threshold, where an assignment has to be transported the other way.

**When an instance carries two functions on the same index set, carry one list
of pairs, not two parallel lists.** Garey–Johnson's KNAPSACK has `s, v : U → ℕ`;
two lists would represent that with a length agreement between them, which is a
well-formedness condition, and the decoding discipline admits none. Pairing puts
the agreement in the type, keeps decoding a total repackaging, and costs nothing
in the size model. The payoff shows up twice over — the certificate needs no
branch and the representation round trips are `rfl`.

**Define the problem as the literature defines it, never as the thing the
reduction into it proves.** CLIQUE COVER is a partition of the vertices into
cliques; it is *equivalent* to `Gᶜ.Colorable k`, and defining it that way would
have made the reduction from K-COLORABILITY true by `rfl` and proved nothing.
Spell the predicate out and let the passage be a theorem — that theorem is the
mathematical content, and it is what a reader checks the entry against. The
same test applies whenever an entry is "obviously the same as" one already in
the catalog: if the reduction's correctness proof is `Iff.rfl`, the definition
has absorbed the theorem.

When several catalog entries ask *different questions of the same
Garey–Johnson instance*, they share one instance type and one encoding, and
each entry file holds only its question (`SetSystemInstance` serving SET COVER,
HITTING SET and SET PACKING; `GraphThresholdInstance` serving the threshold
problems, K-COLORABILITY with `k` read as the palette size, and CLIQUE COVER
with `k` read as the number of parts).

## Stating a reduction

State the mathematical content as a standalone lemma over **unbundled data**
(`exists_indepSet_iff_exists_vertexCover`, `satisfiable_iff_colorable`), then
define the `Reduction` with a trivial glue proof. This avoids fighting
structure projections and keeps the interesting mathematics reusable.

- **Reducing *from* a restricted problem: collapse the out-of-range case, do
  not truncate it.** A gadget reading a bounded-size object (3SAT's clauses,
  width `≤ 3`) must still be total, and the tempting reading — take the first
  three literals — is wrong: a wide clause is a no-instance of the *source*,
  but its first three literals may well be satisfiable, so the output would be
  a spurious yes-instance. Send such an input to something the target rejects
  instead (`pad3` collapses a wide clause to the constant triple, whose gadget
  no assignment satisfies). The reward is that the restriction is then
  *reflected* rather than assumed: the backward direction derives the width
  bound instead of taking it as a hypothesis, and both conjuncts of the source
  predicate come out of one argument (precedent: `naeSatisfiable_naeSplit_iff`).
- The *direction* of a threshold decides what must be proved about the naming
  maps. Minimization targets (`s.card ≤ k`) transport selections with
  `Finset.card_image_le` and need nothing else; maximization targets
  (`k ≤ s.card`) need the transfer maps to be **injective**
  (`Finset.card_image_of_injective`). One construction can serve both — the
  vertex-star system covers for VERTEX COVER and packs for INDEPENDENT SET — so
  state the injectivity next to the construction, not inside one reduction.

## Building a gadget

Fresh names are *tagged tuples of input objects*, realized as dependent pairs
or sum types (`CNF.Occ φ` = clause index × position), never generated counters.
Beyond that:

- **Present a gadget's edges (or sets, or triples) as an explicit list with a
  `mem_…` characterization** (`colorEdges` / `mem_colorEdges`), not as a
  `Prop`-valued relation. A list makes adjacency plain membership, matches the
  size-model discipline, and is already the shape the certificate must
  reproduce. A relation runs into instance search immediately: it cannot decide
  `∃ k, P k ∧ Q` when `Q` does not mention the binder, which a relation-shaped
  edge set hits on its very first family. Precedents for the list form were
  there all along — `edgeEndsFamily`, `tripleSet`.
- **…but a structure that is only ever a *witness* should be a relation.** The
  rule above is about what the reduction *emits*. A structure built inside a
  correctness proof — never emitted, never counted, never certified — owes none
  of the obligations that make a list the right choice: no faithfulness, no
  `Nodup`-after-symmetrization, no size charge. Making it a list anyway means
  proving all of them for nothing. Precedent: HAMILTONIAN CIRCUIT's forward
  direction (`chosenGraph`, `FromVertexCover.lean`), where the chosen edges are
  an inductive `Prop` with one clause per family, symmetrized by
  `SimpleGraph.fromRel`, and exist only to be handed to
  `exists_isHamiltonianCycle_of_isCycles`. The design plan had specified an
  edge list and a `countP` argument through the `EdgeFamily` kit; switching to
  a relation deleted that work outright. Ask which side of the line a structure
  is on *before* building it — the answer is "list" exactly when the
  certificate will have to reproduce it.
- **Neighbourhoods, not walks, where the target theory allows it.** When a
  predicate has a local characterization (`IsCycles`: every node has exactly
  two neighbours), prove the local statement and let the packaging lemma
  produce the global object. Both directions of HAMILTONIAN CIRCUIT are local
  in this sense — the forward one never writes a walk, the backward one never
  slices one into arcs — and walk surgery (`takeUntil`, rotation) appears
  nowhere in the entry. The corollary for counting: when a count would need
  "each edge has exactly one end of such-and-such kind" before it could be
  fibred, count *incident pairs* instead of edges, and the awkward step
  disappears (`exists_cover_of_isHamiltonianCycle` fibres one finset of
  `(selector, neighbour)` pairs twice, once each way).
- **Route each family's counting obligations through `Graph/EdgeFamily.lean`.**
  Every family flattens to an index list plus one emitted edge per index
  (nested `flatMap`s become product index lists; a block with conditional
  entries becomes a filtered index list), and the kit then supplies length,
  `countP` transport, looplessness, and `Nodup`-of-`edgeSyms` once and for
  all. Apply it as a *view*: keep the flat definition canonical — the annex
  matches it literally, and grouping-sensitive proofs keep walking it — and
  prove one `family = fam.list` equation per family. The one real obligation
  per family is `SymInjOn` (distinct indices name distinct unoriented edges);
  discharge it with `symInjOn_of_rank` under a single gadget-wide rank
  (`cutRank`), *except* for a family joining two vertices of the same shape —
  no rank can orient an input-derived pair, and such a family spends the
  input's `Nodup` there instead. Cross-family obligations are
  `EdgeFamily.disjoint_edgeSyms` + `nodup_edgeSyms_append`, closed by
  constructor discrimination; a tagged variable-length index list gets its
  `Nodup` from `nodup_flatMap_tagged`. Tactic note: after `fin_cases` on a
  slot, `![…]`-applications need no `Matrix.cons_val_*` rewriting — they
  reduce definitionally, so `simp only [] at h` (matcher reduction) and plain
  `exact`-unification see through them.
- Build each family of such a list with `flatMap` of a list literal, never
  `List.map`: `List.mem_map` produces `f a = p`, the *reversed* orientation,
  while `List.mem_cons` produces `p = a`. Keep every family in one orientation
  and the characterization closes by `simp only [… , exists_or, or_assoc]`
  alone. Mismatched orientation is what forces a call to `tauto`, which then
  times out on a fifteen-way disjunction.
- **Name the `Fintype` and `DecidableEq` instances of a structured gadget
  type** (`instFintypeExt` and friends; `instDecidableEqColVtx`). Search finds
  `DecidableEq X` and then fails on `DecidableEq (X × X)` — the budget is spent
  on the first copy. Note also that list membership is decided through
  `LawfulBEq`, which is *not* reachable for such types even when `DecidableEq`
  is: decide the equivalent bounded existential instead
  (`decidable_of_iff (∃ p ∈ l, p = a) …`).
- **Seed a chain at a fresh vertex forced to the constant, not at the constant
  itself.** Spending one vertex on the seed turns the degenerate case into a
  genuine edge rather than an inexpressible self-loop, and the whole
  construction stays uniform: it is what lets SAT → 3-COLORABILITY start from
  *unrestricted* SAT, handling the empty clause (which completes the palette to
  a `K₄`) with no width restriction and no case split anywhere.
- **Describe a chain positionally, not recursively** (`chainAt i j`), even when
  the mathematics is inductive. The construction then stays flat — so the
  `Code` program is a straight-line enumeration — and the induction lives only
  in the correctness proof, which is where it belongs.
- When the mathematical layer *does* build a gadget by structural recursion
  (`chainSplit`), a `Code` program cannot follow it: programs enumerate, they
  do not recurse. Add a *closed form* over positions to the reduction file
  (`splitClause_eq`, proved by the same `fun_induction`) and have the
  certificate match that. The closed form is honest mathematics, reusable and
  worth stating on its own, and it leaves the recursion's correctness proofs
  untouched.
- **Absorb a source's "we may assume" into the *index type*, not into a
  preprocessing pass.** Garey–Johnson–Stockmeyer assume clauses of exactly
  three literals "possibly with duplication"; the degree-bounded VERTEX COVER
  gadget discharges that by giving every clause three *slots* and letting a
  slot past the clause's width read the clause's first literal again. What
  would have been a CNF → CNF padding stage (with its own correctness proof
  *and* its own certificate) becomes a definition, and — the real payoff — the
  gadget's index type stays a **rectangle** (`Fin p × Fin w`). Rectangles
  number by mixed radix; sigma types need `finSigmaFinEquiv` and an occurrence
  enumeration in the concrete layer. Prefer the rectangle whenever the padding
  is expressible positionally. The apparatus is now shared
  (`Logic/Slots.lean` + `Logic/Slots/Code.lean`), so a further client writes no
  slot code at all: the interface is `sat_of_slotHolds` and
  `exists_slotHolds_of_sat`, which is all a correctness proof needs on either
  direction.
- **Parameterize a shared gadget only where the parameter cannot be inferred.**
  The slot width was fixed at three until SIMPLE MAX CUT wanted two. Threading
  `w : ℕ` through explicitly *everywhere* would have rewritten a hundred call
  sites in the two width-three clients; keeping a width-three abbreviation layer
  would have bought a small diff with permanent indirection. Neither was needed:
  `w` is explicit only in `Slot`, `allSlots`, `WidthsOk`, `slotsOf`, `slotKeys`
  — where nothing in the arguments carries it — and implicit in everything
  taking a slot (`slotLit?`, `slotPol`, `slotVal`, `SlotHolds`), where it is
  recovered by unification from that slot's type. Most client lines are then
  untouched. The one place the inference genuinely fails is a **numeral** slot
  position: `SlotHolds φ σ (i, 0)` leaves `OfNat (Fin ?w) 0` stuck, and the fix
  is to annotate the numeral (`(i, (0 : Fin 3))`), not the whole slot.
- **A width parameter on a `Code` builder is size-model-innocent** as long as it
  is consumed at *construction* time. `slotBlock w` is `slotChain (List.range w)`,
  a metalevel fold that emits a `w`-long cons chain — the same straight-line
  program the literal three-entry chain was, not a program that iterates over an
  encoded number. What it costs is one induction: the width-three block's
  `rfl` becomes `slotChain_eval`, over an arbitrary position list.
- **Guard junk with the threshold, not with the construction.** A minimization
  target whose objective has an *unconditional* lower bound (every vertex cover
  of the gadget has at least `5p` vertices, whatever the input formula looks
  like) can absorb every ill-formed input by asking for one less: the graph is
  built the same way regardless, and the promise-free discipline is satisfied
  because a junk input becomes a no-instance for a reason the proof can state.
  This is what let the gadget reduce from 3SAT without a padding stage handling
  the empty clause and the over-wide clause — two junk shapes with no local
  repair between them. The tell that it applies: the lower-bound lemma needs no
  hypotheses (`le_card_of_isVertexCover`).

  **The maximization mirror**: raise the threshold *above* an unconditional
  *upper* bound. MAX 2SAT's `maxSatThreshold` is `7 * φ.length` when the widths
  are in range and one more when they are not, and `numSat_le_seven_mul` — the
  hypothesis-free upper bound — makes the raised threshold unreachable. Same
  shape, opposite sign, and worth recognizing as the same trick: whenever the
  objective admits a bound that does not look at the input, the guard is one
  `if` in the threshold and one lemma, never a preprocessing pass.

  **Pick the unreachable value for the certificate, not for the eye.** The
  guard's "one more than anything reachable" can be *any* value past the bound,
  so choose one the program computes by arithmetic over the shape parameters,
  not the constructed edge list's actual length. SIMPLE MAX CUT's wide-clause
  branch is `frameCount + 3q + 1` (every clause block contributes at most three
  edges), not `(cutEdges …).length + 1`: the true length depends on how many
  blocks a guard inside the construction fired on, so hitting it would force the
  certificate to prove its edge list matches the abstract one *entry for entry*
  — a list equality the rest of the adequacy never needs, since the decoded
  graph is `fromRel` and sees only membership. A closed formula in the shape
  parameters costs a `length_…_le` bound and nothing more.
- **Abstract a fixed-size gadget to `Bool`, once, and then `by decide`.** The
  ten clauses of the MAX 2SAT block depend on the input only through the truth
  values of four literals, so `numSat_gadgetClauses` transfers the count to
  `boolCount : Bool → Bool → Bool → Bool → ℕ` in a single `simp`, and every
  fact about the gadget after that (`boolCount_le_seven`, `boolCount_dBit`,
  `or_of_le_boolCount`) is a finite check over `Bool⁴` that `decide` closes in
  a line. No later proof mentions a clause. The condition is that the gadget's
  size be fixed and its behaviour depend only on literal values — which is what
  "a gadget" usually means — and the payoff is that the paper's case analysis,
  the part a human reader is asked to take on trust, becomes machine-checked
  exhaustion. Name the winning assignment as a function (`dBit A B C`) rather
  than existentially: the `decide` then proves an equation, not an `∃`.
- **Count a `flatMap` block by block** (`Counting.lean`). The pattern has two
  halves and both are needed. To reject junk: bound each block by the maximum
  (`sum_map_le_mul_length`), so the total cannot reach a threshold set above
  `length * max`. To extract a witness: from a total *at* `length * max`,
  `eq_of_sum_map_ge` forces *every* block to the maximum, and the per-block
  characterization then hands back the local data the source's proof reads off
  (here: each clause is satisfied). Constructing the other direction is
  `sum_map_const`. Stating these four over an arbitrary `g : α → ℕ` rather than
  inline for `countP` is what made them reusable; expect any counting reduction
  to want all four.
- **Relabel first when a construction needs a `Fintype` variable index.** A
  graph gadget indexed per variable cannot be built over an arbitrary `V`; the
  temptation is to thread `varSlot` through the construction, but then
  injectivity of the indexing becomes load-bearing *inside* the graph
  correctness — colliding indices would merge components — and every lemma
  reasons about variable identity. Interpose an explicit `CNF.relabel` along
  `varSlot` instead and spend injectivity exactly once, in
  `maxSatAtLeast_relabel_of_injOn` (or its satisfiability twin); the gadget
  then lives over honest `Fin m` and its component families become full
  rectangles, junk index included (a non-occurring variable's component is
  free and nothing touches it). Choose the relabeling's *list* for the
  certificate: `(cnfVars φ).map inl ++ fresh` gives the fresh block positions
  by arithmetic, where the formula's own occurrence order would make the
  program replay a dedup label by label (precedent: `cutVarList`).
- **Group edge families by the proof that consumes them, not as the paper
  lists them.** GJS give MAX CUT's `A₁` as four flat families; the framework
  stores rail edges in *columns*, ladder edges in *3-paths*, clause edges in
  *blocks* — because those are the units of the amplification and of the
  exact count, and `countP_flatMap` then hands each argument its blocks with
  no regrouping. State the aligned count as an *equality* (`good = 2·sat`,
  guarded blocks included) rather than two bounds: one lemma serves both
  directions of the export.
- **Faithfulness of a multi-family edge list is a shape argument.** Give each
  vertex family its own constructor and orient every edge ascending in a rank
  on shapes (`sym2_eq_iff_of_rank`); then every within-family `Nodup` and
  every cross-family disjointness reduces to constructor discrimination under
  `Sym2.eq_iff`, and `simp` with the injectivity/`ne` simp set closes them.
  The one family this cannot serve is one joining two vertices of the *same*
  shape (MAX CUT's pair edges, literal–literal) — which is exactly where the
  construction's own distinctness input (the split's `Sym2`-`Nodup`) is
  spent, and nowhere else.
- **A counting objective transfers through the edge bijection, not a witness
  set.** Every set-witnessed entry's renaming-invariance lemma maps the
  witness (`Finset.map e`); a count is invariant only under maps carrying
  edges one for one, so `cutSize_eq_of_equiv` runs through `Sym2.map e` and
  `Finset.card_nbij'`. Same statement shape as the set versions, so the
  representation pair stays one line.
- **Carry the position data the certificate will need.** The language has no
  prefix-sum scan, so a program cannot recover where a clause's block of
  occurrences starts. Anything a chained gadget needs to know about an
  occurrence — its position within its clause, its clause's width — must ride
  *in the enumerated list*, and then "opens the chain" (`j = 0`) and "closes
  it" (`j + 1 = width`) are arithmetic and the previous link is the previous
  *number*. Decide this when designing the gadget, not when writing the
  certificate: it is the difference between one `branch` and an unexpressible
  scan (precedent: `occPos`, and `Logic/Sat/Encoding.lean` is where it lives).

## Certificate annexes

### Structure and naming

- Spec lemma names: `foo_eval_true` for `foo.eval x = true ↔ …` boolean specs,
  `mem_foo_eval` for `_ ∈ foo.eval x ↔ …` membership specs (precedents:
  `memEdge_eval_true`, `mem_positions_eval`).
- Wrap helper programs, their specs, and proof apparatus in a namespace named
  after the program (`ComplementCode`, `VcToDomSetCode`), reopening it after
  the top-level program definition when later lemmas mention it. Only
  program-qualified names live at `Hardness.Cert` level — this is what prevents
  clashes under parallel authoring (two subagents once both defined
  `touchTest`). The same rule governs `Adequacy.lean`: naming maps, closed-form
  spec lemmas, and unbundled-data combinatorics go inside the program namespace
  (`open` it once at the top; additions made later in the file are still
  visible through that `open`), leaving only the final correctness theorem, the
  `CertifiedReduction`, and the closing `example` at `Hardness.Cert` level
  (precedents: `Split3Code`, `VcToSubsetSumCode`; `Clique/FromSat/Adequacy.lean`
  predates the rule).
- Annex template: module docstring citing the generic theorem for the free
  bounds, `rfl` examples exercising the program (include junk input where
  instructive), spec lemmas, correctness, the `CertifiedReduction`, and a
  closing sanity `example` projecting to `⟶ᵣ`.
- **Look for it before you write it.** Annexes accumulate material that later
  turns out to be shared, so the first move on a new certificate is to grep the
  existing ones for what it needs. SAT → 3-COLORABILITY needed `varSlot` as a
  program, a deduplicated variable list, and flattened-list indexing; all three
  already existed inside the 3DM and CLIQUE annexes and were promoted to
  `Logic/Sat/Encoding.lean` rather than rewritten.
- **Generic material must not hide in annexes**: derived combinators go in the
  derived-combinators section of `Cert/Language.lean` (`Code.cross`,
  `Code.cons`), encodings/decoders/accessors/`Concrete.*` problems in the
  domain's `Encoding.lean`, and any decoded-instance lemma needed twice gets
  promoted to the toolkit (`decodeGraph_adj`, `isVertexCover_iff_goodEdges`,
  `isDominatingSet_iff_fin`).

### Naming the gadget's objects in the concrete world

Concrete instances carry only `ℕ` labels, so a gadget's tagged fresh names have
to be realized as numbers. Only *injectivity* of the realization is ever
needed, so prove that and nothing more.

- For **formula** gadgets: `Code.natPair` for the tuple, plus a parity split to
  keep gadget labels off the input's (`splitVar`). `CNF.satisfiable_relabel`
  and `CNF.width_relabel` transport everything else, so state the adequacy
  lemma "up to relabelling" rather than on the nose.
  A gadget whose *output* is another formula is the cheapest certificate in the
  library, and worth noticing as a class: there are no positions to number and
  no coordinate bijection at all, only variables, and the shared doubling /
  odd-label scheme names those with a parity argument. 3SAT → MAX 2SAT is
  entirely `decodeCNF_formulaCode` — "the output *is* the mathematical formula
  relabeled" — stated as a `map` image, with no disjunction over families to
  bookkeep (`MaxSat/FromSat3/Adequacy.lean`).
- For **structured element types** (sums and products of `Fin`/`Bool`, as in
  3DM's `Ext`/`Slot`): a **positional numbering**, the set analogue of
  relabelling — and it is never hand-rolled. Compose the layout from the block
  layer (`Cert/Numbering.lean`): `Numbering.fin`/`bool`/`boolRev` are the
  digits, `prod` a row-major rectangle, `sum` two blocks laid end to end. The
  bound, the injectivity, and the bijection onto the positions (`equivFin`)
  are read off the structure, and the problem transports along the entry's
  renaming-invariance lemma, so the mathematical layer never learns that
  elements are numbers. Two ways to wire a numbering to its layout — choose
  by how the annex uses it:
  * If nothing downstream matches the numbering against program output
    *definitionally*, define it as the layout's own `num` and state the
    per-constructor arithmetic faces as `@[simp]` lemmas (precedent: `zNum`,
    X3C ← 3DM; only a face whose `+`-associativity differs from the layout's
    needs more than `rfl`).
  * If the annex has `hval … := rfl` proofs against the program's arithmetic,
    keep the arithmetic definition and add one bridge lemma — "the arithmetic
    is the layout" (`extIdx_eq_num`, `cutNum_eq_num`, `hcNum_eq_num`) — from
    which `_lt`, `_inj` and the equiv are one-liners. The bridge is a
    constructor case split, `simp only` on the combinator faces, then `ring`
    (`omega` cannot close it: block offsets multiply variables).

  Either way, state the layout's `_size` lemma once (`simp only` on the size
  faces, then `ring`) and `rw` with it — `simp`-unfolding the layout inside an
  inequality also rewrites the `num` application, and the resulting atom no
  longer matches the goal's.
- For **occurrence-indexed** tag types, there is no radix — `CNF.Occ` is a
  **sigma** of `Fin`s, clauses differing in width, and padding to the maximum
  width would cost surjectivity and with it the free bijection. mathlib's
  `finSigmaFinEquiv` is the bijection wanted: make it a block via
  `Numbering.ofEquiv` (precedent: the OR-component block of
  SAT → 3-COLORABILITY). What is left to prove is one indexing lemma saying
  the program's list agrees with it (`occPosList_getElem?_finSigma`), which is
  the shared `flatten_getElem?_sum_take` plus `finSigmaFinEquiv_apply`.
- **A one-dimensional tag space needs no pairing function.** `Nat.pair` earns
  its keep when the tags are tuples, but `Option (Fin n)` — one global fresh
  variable plus one per clause — is separated by arithmetic alone: original
  labels doubled, the global one `1`, clause `i`'s `2 * i + 3`. Injectivity is
  then one `omega` per case instead of a `Nat.pair_eq_pair` argument, and the
  labels stay small enough to read in the annex's `rfl` examples (precedent:
  `naeVar`).
- Define a certificate's naming map as the program's own evaluation
  (`occName := Code.natPair.eval …`, precedent `Occ3Code`): the bridging proofs
  then match syntactically with no under-binder eval rewrites, and only the
  map's injectivity — one `natPair_eval` rewrite — is ever proved about it.
- Pipeline stages can be certified independently "up to injective relabelling"
  and composed freely, provided every property transported between stages
  (satisfiability, widths, occurrence bounds) is relabel-invariant. No stage
  needs to know how the previous one named its variables (precedent:
  `occ3Code`).

### Matching the edge list: as a `map`, if you can

The correspondence between the program's edge list and the gadget's is the
bulk of a graph annex. There are two ways to state it, and the choice is worth
making deliberately.

**Prefer the equality of lists**: `edgesCode.eval x = (vcEdges φ).map (idxPair
φ)` — each family is *the image of its mathematical family under the
numbering*. Membership then transfers in one step, from injectivity of the
numbering alone (`mem_map_idxPair`), and the per-family proofs are pointwise
arithmetic on one slot. No disjunction is ever assembled. This is available
exactly when both layers iterate the *same list in the same order*, which is
worth engineering for: see the next bullet.

**Make both layers iterate the same list.** Key the construction off data the
certificate computes anyway rather than off a formula-level notion. The
circuits of degree-bounded VERTEX COVER are indexed by `slotKeys` — the
variables the *slots* read, deduplicated — and not by `cnfVars`, precisely so
that the certificate's group-key pass is `slotKeys` verbatim (`groupKeys_eval`)
instead of a lemma relating two different notions of "the variables of the
formula". The two lists would have been equal; proving it would have cost an
enumeration lemma and bought nothing.

If the families cannot be put in that form — because the program's list is
built by a `filter` or a `branch` that has no counterpart in the gadget — fall
back to the disjunction, and then the bookkeeping below is the cost.

**Third shape: membership at the level of *numbered nodes*.** When the program
iterates positions and the gadget concatenates product-indexed families, the
two lists are equal only up to permutation, so list equality is out; but the
raw-pair disjunction is also the wrong statement, because its forward direction
has to *reconstruct a node from its number*. State it instead as

```lean
theorem mem_famCode_iff (a b : Node …) :
    (hcNum k a, hcNum k b) ∈ famCode.eval y ↔ (a, b) ∈ fam …
```

— quantified over nodes, not over number pairs. The forward direction then ends
in `hcNum_inj`, which does the inversion for free: you exhibit the node the
arithmetic names, and injectivity says it was the only one. The whole HAMILTONIAN
CIRCUIT annex is in this shape, and the three families' proofs are each about
fifteen lines because of it.

Two corollaries of choosing membership: the program may emit the families in any
order, and duplicates cost nothing. Do not spend effort matching the gadget's
concatenation order when the graph is read through `ofEdgeList`.

**But watch for the one list whose order *is* load-bearing.** In HAMILTONIAN
CIRCUIT the edges are membership-level, yet the *occurrence lists* are not: a
chain threads a vertex's components in occurrence order, so a program emitting
the same occurrences in a different order would build a different graph.
`occCode_eval` is consequently a list equality while everything downstream of it
is a membership. When a gadget has an ordered ingredient, find it before writing
the specs and state that one at the stronger level.

#### When the two layers iterate at different granularities

The map-equality still holds when the program iterates *source* objects and the
construction iterates their *descendants*, provided the regrouping is a clean
list identity. MAX 2SAT → SIMPLE MAX CUT emits, per source clause, the blocks of
its two split pairs `2i` and `2i + 1`; the framework indexes clause blocks by
split pair. The bridge is three generic list lemmas in `Counting.lean` —
`finRange_two_mul` (regroup `finRange (2n)` into consecutive pairs),
`flatMap_finRange_two_of_len` (the same when the doubled length arrives as a
*propositional* equality, which is how a certificate meets it), and
`zipIdx_eq_finRange` (a `listEnum` pass is a `finRange` `map`) — plus
`finRange_flatMap_cast` for the recurring "the program iterates `x.length`, the
construction `(decode x).length`" transport. Land such lemmas generically, not
in the annex.

A *positional* relabeling (into `Fin n` through `varSlot`) forces a companion
fact the membership lemmas do not give: the program's variable list must
reproduce each variable's **position**, not merely its presence. `cnfVars_eq_dedup`
recasts `cnfVars` in the program's flatten-and-`dedup` form and
`cnfVars_decodeCNF` concludes the program's `vsOf` *is* `cnfVars` of the decoded
formula, on the nose and in order. Structure the abstract variable list so the
positions are arithmetic (`cutVarList` = source variables `++` fresh block,
giving clause `i`'s fresh variable position `n₀ + i`), and expose that
arithmetic as `cutRelab_inl_val` / `cutRelab_inr_val`.

#### The definitional-index discipline, and its `rw` friction

Define the adequacy's shape parameters to be *definitionally* the abstract
construction's own indices — `cutQ x := (cutPairs (decodeCNF x.1)).length`, not
`2 * x.1.length` — so that `CutNode (cutM x) (cutQ x)` is **literally** the
vertex type of the instance map and no dependent rewriting is ever needed to
line the two up. Expose the arithmetic face as a separate `_eq` lemma
(`cutQ_eq`) for the places that want `2 * x.1.length`.

The price is a defeq that is *definitional but not syntactic*, and it bites
exactly the list-shape rewrites: `rw` and `simp` match by keyed (instances-
transparency) unification, which does **not** see `cutQ x = (cutPairs …).length`,
so `rw [List.map_flatMap]` / `simp only [List.map_append]` report "pattern not
found" on a goal that is manifestly of that shape. Two escapes, both using full
defeq: state the step as a `have` and close it with `exact List.map_flatMap`
(term elaboration unifies at default transparency), or `change` the goal to the
syntactic form you want. And prefer `refine congrArg₂ (· ++ ·) ?_ ?_` to
`congr 1` when splitting an append of two large terms — `congr` triggers an
expensive (here, timeout-inducing) defeq descent into them.

The same friction appears when a renaming-invariance lemma leaves a goal whose
equivs are typed at the decoded instance's coordinate types
(`(decodeMatching3D …).W`, not `Fin (length …)`): `simp`/`rw` lemmas about the
equiv fail to match, and so does any rewrite whose pattern you write yourself,
because your term elaborates at the `Fin` type. The escape is to let
unification write the term — `refine Iff.trans ?_ (iff_of_eq (congrArg
(fun u ↦ u ∈ L) (?_ : tripIdx T = _)))` leaves an equality hole whose
right-hand side is filled *syntactically from the goal*, and the hole then
closes with `exact`-mode bridge lemmas at full defeq (precedent: the final
transport of 3DM ← SAT).


When the numbering's faces are `rfl` — the layout-as-definition wiring, where
`hpNum` *is* `(hpNumbering n).num` — the whole adequacy can be written in
`exact`/`refine` terms and never rewrite at all: `(hpNum (hpOrig i), hpNum u)`
is definitionally the pair the program emits, so each shape pair closes with
`exact (face …).mpr (membership_lemma …)` at full defeq. This is strictly more
robust than `simp only [num_faces]` first, and it sidesteps two simp lemmas
that quietly fail to fire in this setting: `Equiv.apply_eq_iff_eq` on the
numbering equiv (supply the injectivity by hand as a named lemma —
`hpEquivDecode_ne` — and pass it as the `≠` component), and `Fintype.card_fin`
when the `Fintype` instance arrives as a *structure field* of the decoded
instance (`change Fintype.card (Fin n) < 3` first, then rewrite).

#### Assembling a many-way disjunction

A gadget's edge/membership correspondence is an iff between two disjunctions
with a dozen or more families, and the cost is all in the bookkeeping.

- Emit the program's families **in the order the mathematical layer lists
  them**, so the two sides match one by one and no reordering lemma is needed.
- Going *into* the abstract disjunction, build the `Or.inr` chain with `<|`
  rather than nested parentheses — a paren slip in a fourteen-deep chain is a
  minute of squinting, and `<|` cannot slip.
- Going *into* the concrete side, do not flatten it at all: keep the program's
  edge list as its `++` tree and use nested `List.mem_append_left/right`, which
  is only as deep as the number of *families* (five), not the number of
  disjuncts (fifteen).
- Coming *out* of either side, `rcases` with an explicit fifteen-way pattern
  and let `subst` do the rest; `simp`/`tauto` on the whole disjunction is what
  times out (precedent: `mem_edgesCode_eval`).

### Branching certificates

An instance map that branches (`hcInstance`, `isToVcCode`) becomes a program
that branches, and the adequacy proof splits the same way. Three rules keep it
from turning into a swamp.

**Give each branch its own `eval` lemma.** `hcCode_eval_triangle`,
`hcCode_eval_point`, `hcCode_eval_main`, each with the branch condition as a
hypothesis and each proved by `rw [show … from rfl, if_pos/if_neg]`. The main
correctness proof is then three `rw`s and three appeals to the branch's own
correctness — no `if` ever appears in it. Without this the `Bool`-vs-`Prop`
juggling of `.branch`'s `if … = true` is repeated in every case.

**Recompute the branch condition, do not reproduce it.** The mathematical layer
is free to branch on something a program cannot cheaply build. HAMILTONIAN
CIRCUIT branches on the length of the *deduplicated* list of mentioned vertices;
the program instead counts the positions incident to a sanitized edge, because
under the decoding vertices are positions and positions are already distinct.
The obligation this creates — that the two counts agree — is a real lemma
(`numTouched_eval`: two duplicate-free lists with the same members), and it
should be *stated and proved before the program that branches on it*. It is
exactly the kind of step that, left implicit inside a transport, is where a
certificate silently stops certifying the reduction it claims to.

**The degenerate branches carry the hypotheses the gadget needs.** The point of
branching is that the main branch may assume what Garey–Johnson assumes. Check
that the assumptions the short branches buy (`1 ≤ k < n₁`) are the ones the
gadget's two directions actually take, and that the short branches' own
correctness is provable — a fixed yes-instance needs the *source* to be a yes,
which for `k ≥ n₁` is the cover of all non-isolated vertices.

### Lookup tables, and making their defaults unreachable

A weighted problem's concrete instance carries a *table* — an association list
keyed by an index pair — and decoding must be total, so an absent key needs a
default. Three rules keep the default from becoming a proof obligation
(precedent: `weightOf` and the TSP annex).

- **Emit the whole table.** A program that emits every key never consults the
  default, so no lemma downstream ever mentions it. A full `n²` matrix is
  quadratic, which the size model charges honestly, and it is built with the
  `listMapEnv` + `listJoin` product that the edge gadgets already use — no new
  primitive.
- **Make the emitted value a function of the key.** Then "the lookup returns
  `v`" needs only *a* membership plus "every entry under this key carries `v`",
  and the second is free (`weightOf_eq_of_mem`). Attempting instead to prove
  the key occurs *once* drags in an ordering-and-distinctness argument about a
  flattened list, which is the expensive way to the same conclusion.
- **Let the key normalize the symmetry.** Reading the key `(min i j, max i j)`
  makes the decoded table symmetric *by construction*, which discharges an
  instance-type field (`TSPInstance.dsymm`) with `Nat.min_comm` and no
  well-formedness predicate — and it frees the emitter to list a pair in either
  orientation, or both.

### Sanitizing

**Sanitize when the tag space is smaller than the position space.** Junk input
that names nothing in the *source* instance can still name something in the
target: a 3DM index out of range for its own coordinate is often still a
position of the concatenated element list, so it would name a spurious 3-set.
Whenever the certificate's numbering is not onto the target's positions from
raw input alone, the program must filter first (`goodEdges` is the older
instance of the same obligation). The tell is that the transport lemma's `↔`
fails in the backward direction.

### Combinators to reach for

- Environment-dependent filtering is `Code.filterMapEnv` / `Code.filterEnv`
  (spec: `filterMapEnv_eval`, `mem_filterMapEnv_eval`) — do not hand-roll
  `listMapEnv`-of-`branch`-then-`listJoin` again. Applied forms exist for the
  common point-free noise too: `Code.add`, `Code.mul`, `Code.lt`, `Code.and`,
  `Code.append`. Note the split: the *combinators* live in `namespace Code`,
  their *spec lemmas* do not (`Code.filterMapEnv` but `mem_filterMapEnv_eval`).
  A few annexes still hand-roll the idiom (`keepOrDrop`, `isolatedKeepOrDrop`,
  `keepVar`, `keepEq`) — those are leftovers, not the pattern to copy; their
  spec proofs already route through `flatten_map_ite_eq_*`, so converting them
  buys nothing but diff.
- **`getD` is `listNth` with a default appended.** The language has no
  indexing primitive and `Code.listNth` returns a *one-element list*, empty out
  of range (`listNth_eval`, `listNth_eval_of_le`). Appending the default and
  reading position `0` of the result is therefore exactly `List.getD` — which
  is how a program pads a short list to a fixed width (precedent: `padLit`).
  The one-element shape is then reused rather than unwrapped: an emitted clause
  is the concatenation of three such lists. When the *output* is a formula this
  is the whole program — `listNth`'s result already **is** a clause, so
  `slotClause` reads a slot and `Code.append` builds the two-literal clauses of
  the MAX 2SAT gadget with nothing unwrapped anywhere.
- **Consecutive pairs are `listNth` at the next position.** A chain over a
  computed list — the links joining a vertex's components in occurrence order —
  needs each element paired with its successor. The idiom: enumerate, put the
  element in the environment, and look up position `i + 1`; `listNth` returns the
  empty list at the end of the list, so the last element contributes nothing and
  the result is a *chain*, not a cycle (`consecOne` / `consecCode`, spec
  `mem_consecCode_eval`). `linkPass` in the degree-bounded VERTEX COVER annex is
  the cyclic cousin, closing the loop with `finRotate` instead. No primitive is
  needed for either; do not add one.
- **`listSum` is the missing `head`.** The language has no way to project a
  scalar out of a list, and `listNth` hands back a one-or-zero element list. For
  a *numeric* field that is not a problem: a singleton list of numbers is its
  own sum, and the empty one sums to `0`, so `listSum` reads the element and
  supplies a default in one step (precedent: the slot table's label and
  polarity fields, `slotEntry`). Carry a separate found-bit when `0` is a
  legitimate value that must be distinguished from "absent" — in the slot table
  it is what keeps the slots of an empty clause out of the group of label `0`.
- When only a *length* matters — element lists whose entries are ignored
  labels — build the list with `Code.cross` from lists already in hand
  (`length_cross_eval`). The language has no `range`; `Code.indices` gets the
  positions when the numbers themselves are wanted.

## Representation theorems

The once-per-domain layer (`Graph/Representation.lean` is the precedent) that
makes each concrete problem a *faithful representation* of its bundled one:
`P ⟶ᵣ Concrete.P` (encode) and `Concrete.P ⟶ᵣ P` (decode). Composing through
a pair turns a certified reduction between concrete problems into the
reduction between the bundled ones — which is what rules out a degenerate
decoder by theorem rather than by inspection.

- **The decode direction is `Iff.rfl`** — the concrete problem is *defined* as
  `P.comap decode` — so all content is in the encode direction. Budget
  accordingly: one encode function and one round-trip lemma serve every
  problem of the domain.
- **Encode is noncomputable, and deliberately not a `Code` program.** A
  bundled instance holds an arbitrary `Fintype`, which is not `Ty`-data; cost
  is charged on the concrete side only. Use `Fintype.equivFin` and do not
  fight for computability — nothing downstream needs it.
- **State the round trip as the invariance hypothesis.** One lemma
  (`encodeGraph_adj`) in exactly the `e : V ≃ W` + adjacency-correspondence
  form the entries' renaming-invariance lemmas consume; each representation
  pair is then a one-line application of one existing lemma. Gadget
  certificates produce this same form — the invariance lemmas have two kinds
  of client now, which retroactively justifies stating them with the
  correspondence as a hypothesis rather than as a bundled iso.
- **Compose the vertex bijection with `finCongr`.** `Fin (encode x).1.length`
  and `Fin (Fintype.card x.V)` are *not* defeq (`List.length_replicate` is
  propositional), so `encodeEquiv` is `Fintype.equivFin` followed by
  `finCongr`; expose the `rfl` lemma for its `val` (`encodeEquiv_val`) and
  membership proofs downstream match definitionally.
- **Thresholds ride definitionally**, so a restriction's side condition
  (`k = 3`) transfers by `and_congr Iff.rfl …` with no extra lemma.
- The missing invariance lemmas are the real work, and they belong at their
  entries (see [Stating a problem](#stating-a-problem)), not in the
  representation file. INDEPENDENT SET's was derived from CLIQUE's by
  complementation (`exists_indepSet_iff_of_equiv`), cheaper than mirroring
  the proof.
- **If the bundled carrier has no `Fintype`, ask for injectivity only where
  the instance can see it.** A `SatInstance` carries `DecidableEq` and nothing
  else, so there is *no* injection `x.V → ℕ` to encode with; only the finitely
  many variables that occur need labels, and the labelling is injective on
  those alone. Generalize the domain's transport lemmas to `Set.InjOn f
  φ.vars` (`CNF.satisfiable_relabel_of_injOn`,
  `CNF.forall_varOccs_relabel_le`) and keep the globally-injective versions as
  one-line corollaries — gadget certificates, whose naming maps are injective
  outright, then need no changes at all. Note the reflection direction gets
  harder, not just the statement: `CNF.forall_varOccs_relabel_le` needs both
  "an unused label is counted zero times" and "an absent variable is", so that
  neither side can hide an excess from the other.
- **If the encoding cannot express every bundled instance, weaken the
  invariance lemma — never add a well-formedness predicate.** X3C names an
  available set by three element indices, so `encodeExactCover3` must drop
  every set of another size. The fix is to strengthen the entry's invariance
  lemma to require correspondence *only on the sets the question can use*
  (`exactCover3_iff_of_equiv_card3`, hypothesis restricted to `S.card = 3`).
  This is where the library's promise-free discipline pays: because `card = 3`
  sits in the question rather than on the instance type, the gap is closed by
  a theorem instead of by a predicate infecting the domain.
- **Take both length proofs as explicit arguments** in the round-trip lemma
  when the invariance lemma's hypothesis carries a transported one
  (`hlen ▸ hi`). Proofs are irrelevant, but the *statement* has to elaborate;
  `mem_encodeSetSystem_family x i hi _ u` then applies whatever term the
  invariance lemma happens to carry.
- The degenerate domains are worth writing anyway. `Numbers/` has no carrier
  type at all, so encode is a repackaging, the round trips are `rfl`, and the
  encodings are outright *bijections* — state all four `rfl`s as named
  theorems. What they record is where the other domains' work went: the
  representation theorem is a *naming* problem, and it only exists when the
  bundled instance has something abstract to name.
- **A second notion of satisfaction on an existing instance type costs one
  lemma, if the first one was factored.** NAE3SAT asks a new question of a
  `SatInstance`, so it needs its own transport across the labelling — and the
  injectivity hypothesis is used in exactly one place, which
  `CNF.exists_relabel_assignment` now isolates ("some assignment of the labels
  gives every occurring variable the value it had"). Both notions reduce to it,
  the representation pair is a one-liner, and the encode function, the label
  map and its injectivity proof are all reused untouched. Factor that lemma out
  when the *second* client appears, not speculatively — but do factor it, and
  in the same commit, so nothing is proved twice.
- **The best closing example is cross-domain.** The pairs of two domains
  compose (`vertexCoverToConcrete.comp (vcToSetCoverCertified.toReduction.comp
  concreteToSetCover) : VERTEX_COVER ⟶ᵣ SET_COVER`), which is the claim the
  layer exists to support — end-to-end, abstract source to abstract target,
  with nothing but a certificate in between.

## Tactic failure modes

The recurring ones, with the fix that works. Most are the same underlying
story: `rw` fails its motive check when the rewrite would move something a
dependent proof mentions, and the fix is term mode.

### `rw` motive-check failures

- `rw` with `decodeGraph`/`Ty.denote`-flavored iff lemmas can fail at instance
  transparency; fall back to term-mode `Iff.trans` chains, `change`, or a
  closing `exact Iff.rfl`.
- Lemmas of the shape `(∀ i : Fin l.length, p l[i]) ↔ ∀ a ∈ l, p a` are
  higher-order and `rw` will not match them — apply them with the predicate
  given explicitly (`(forall_getElem_iff_forall_mem _ fun S ↦ …).trans`).
- `Finset` lemmas about a *decoded* family (`Finset.disjoint_left`,
  `Finset.not_disjoint_iff`) fail the instance-transparency check under `rw` —
  use `.mp`/`.mpr` instead.
- `rw` fails the motive check on `l[i]` when it would move the *list* or the
  *index* (the `i < l.length` proof depends on both). Rewrite with lemmas that
  eliminate the `getElem` (`List.getElem_append_left`, `getElem_map`,
  `getElem_range`, `getElem_zipIdx`) first, then fix up the leftover index
  arithmetic — by then the goal is non-dependent and `rw`/`omega` work.
- The same story on the *membership* side: rewriting with a decoder's
  `getElem` lemma can leave a goal that is not type-correct at `instances`
  transparency, reported as a mismatch between `Membership α (Finset
  (decode x).U)` and `Membership (Fin …) (Finset (decode x).U)` — because
  `(decode x).U` is `Fin …` only definitionally, so the elaborated instance
  and the term disagree syntactically. Do not chase the `Ty` code's
  reducibility; it is irrelevant (making it an `abbrev` changes nothing).
  Pull the step out as `have … : _ ↔ _ := by rw [decoder lemma]; exact
  (membership lemma) _ _`, whose `exact` closes at default transparency, then
  `rw` with that (`mem_encodeSetSystem_family`).
- A decoded instance's type fields are only *definitionally* `Fin _`
  (`(decodeMatching3D x).W`), so `(t.1 : ℕ)` fails to elaborate and `rw` fails
  its motive check on anything mentioning them. Ascribe the binder type in the
  statement (`∃ t : Fin x.1.length × …, t ∈ (decode… x).triples ∧ …`) and close
  with term-mode `Eq.trans`/`Iff.trans`.
- A plain `def` has no equation lemma to `rw` with; ship a `foo_eq` proved by
  `rfl` when proofs must see through it (`litVtx_eq`).
- `rw [decide_eq_true_iff]` **inside an `ite`** fails the motive check: the
  branch's `Decidable` instance mentions the very term being rewritten. Do not
  rewrite — split instead, `by_cases h : c` then `rw [if_pos (decide_eq_true h),
  if_pos h]` and the `if_neg` mirror (precedent: `chainSrc_eval`).
- `rw` of a *list length* fails whenever a dependent `Fin` in the goal is
  bounded by it — the `Occ` on the other side of the equation mentions the
  bound. `chainAt`'s index is a plain `ℕ`, so `congrArg (chainAt φ vs i) h` in
  term mode does the same rewrite with no motive at all (precedent:
  `lastOut_of_last`). Reach for `congrArg` whenever the function being applied
  is non-dependent in the argument you want to change.
- `congrArg Prod.fst h` **fails against an expected type**: elaborating it
  against `a.1 = b.1` makes Lean unify `Prod.fst ?x = Prod.fst ?y` with the
  goal, which picks `?x := a`, `?y := b` and then demands `h : a = b`. When `h`
  is an equation between *pairs one of whose sides is a literal tuple*, state
  the component with `have h1 : a.1 = b.1 := by rw [← h]` instead, which leaves
  a `rfl` goal.
- There is no `List.getElem_congr_idx`. Reading a list at provably equal
  indices is three lines to write yourself (`getElem_congr`, `subst`-then-`rfl`)
  and it is needed in any proof matching a program's computed index against a
  `finRotate`; do not go looking for it again.
- Local `Ty` synonyms used as `Code` indices must be `abbrev`, not `def`
  (precedents: `SatTy`, `PlacedTy`); at `def` transparency `rw` fails to match
  across the synonym.

### Stating things so `rw` does not have to

- State a decoded family's shape as a **quantifier translation**
  (`forall_mem_family : (∀ S ∈ (decodeX …).family, P S) ↔ ∀ q ∈ …, P (…)`), not
  as a list equality to be rewritten with: prove it by `have h : … := Iff.rfl`
  down into the raw concrete lists first, then rewrite there. Rewriting a
  `decodeX (code.eval x)`-flavored list equation *in place* unfolds `Ty.denote`
  and leaves the goal ill-typed for every later tactic.
- Closed forms with *computed* element indices (`(p + 1) % k`) should read
  elements with `getD`, not `getElem`: the index is then a plain `ℕ` argument,
  so `rw`/`omega` work on it without motive trouble, and `List.getElem_eq_getD`
  converts at the end (precedent: `cycleOf_eq`).

### `decide` and `Decidable`

- Never rewrite selectively inside `decide`'s Prop argument (`simp only` with
  projection lemmas, say): simp skips the `Decidable` *instance* argument, the
  term desyncs internally, and afterwards nothing — `rw`, `simp`, `kabstract` —
  matches it. Keep composite forms (`Prod.map …`) uniform instead, resolve a
  Bool `ite` by rewriting the whole `decide …` atom via
  `decide_eq_true`/`decide_eq_false`, and let the closing `rfl` absorb the
  defeq projections.
- `decide` cannot prove a goal mentioning free variables: reduce with
  `simp [theRelevantFunction]` first, and let `decide` handle only closed
  numeric facts.
- `decide` of a bounded `∀ _ ∈ l.zipIdx …` can fail `Decidable` synthesis
  outright (an elaboration-order metavariable in the `Membership` instance);
  state list predicates Bool-natively with `List.all` and reason via
  `List.all_eq_true`.
- `∀ a b c d : Fin 3, …` overruns `Decidable` synthesis — do `Fin` pigeonhole
  through `.isLt` and `omega` (`fin3_pin`). `∀ A B C D : Bool, …` is the
  opposite: sixteen cases, and `decide` closes it instantly. That asymmetry is
  the reason to abstract a gadget to `Bool` rather than to `Fin`.
- `fin_cases` is *not available* — `Mathlib.Tactic.FinCases` is not imported by
  this library's import surface. To case on a `Fin 3` variable, prove
  `∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2` by `decide` and `rcases … with rfl | rfl
  | rfl`.
- `decide_or` and `decide_congr` do not exist under those names. When a goal
  mixes `decide` with Boolean connectives, do not hunt for the projection
  lemma — give `simp` the unfolding lemmas for the *definitions involved* and
  let it converge (`numSat_gadgetClauses` is one `simp` over
  `CNF.numSat`/`gadgetClauses`/`boolCount`/`countP_cons` plus the entry's own
  `sat_singleton_iff`/`sat_pair_iff`). For `decide_congr` specifically, the
  lemma wanted is `decide_eq_decide.mpr`.
- **Do not put `Walk.support` / `Walk.edges` in a simp set to evaluate a
  concrete walk.** Their equation lemmas unfold through the walk's whole
  dependent structure, and a three-step walk on `Fin 3` cost *sixty seconds* of
  elaboration this way. Split the goal into the fields it is made of instead
  (`isCycle_def` gives `IsTrail ∧ ≠ nil ∧ support.tail.Nodup`) and `decide`
  each: 2 seconds. Precedent: `hamiltonianCircuit_triangleInstance`. The
  general shape — a `simp` that has to unfold a dependent recursor is a
  performance trap even when the data is tiny.
- `Code.branch` yields a *Bool*-conditioned `ite`; relating it to a `Prop` `ite`
  (a closed form like `next_val`) fails `rw`'s motive check on the `Decidable`
  instance. Split with `by_cases` and close each side by
  `if_pos (decide_eq_true h)` / `if_neg`.

### Eliminating an inductive family

- **`cases` on an indexed family whose indices are already instantiated
  substitutes them unpredictably.** Given `h : ChosenAdj (covNode j b r) x`,
  `cases h` solves the index equations *per alternative*: in one clause it
  silently eliminates the side variable in favour of `b`, in another it
  replaces `r` by `s.castSucc`, and clauses whose indices cannot match vanish.
  The surviving binder lists therefore differ from the constructor
  declarations, `| clause a b c =>` patterns drift, and the errors point at the
  wrong alternative. `rintro` on the same family fails outright with "dependent
  elimination failed".
- The robust form is a **flat inversion lemma**, stated once: a disjunction with
  one explicit `∃ …, u = … ∧ x = …` per constructor, proved by `cases` on the
  *uninstantiated* hypothesis where every alternative is `rfl, rfl`. Every use
  site then goes through it and lets the constructor-injectivity simp lemma
  (`covNode_inj`) do the work, with no dependent elimination anywhere.
  Precedent: `chosenAdj_inv`, which serves the interior, both ports, and the
  selector neighbourhoods — four use sites that were each failing differently
  before it existed.

- **A vertex type built from `Sum` and `Fin k` needs its own eliminator.** When
  the shapes are named (`hpDup := Sum.inr 1`) and every face lemma is stated in
  the names, `rcases u with x | r` + `fin_cases r` leaves raw `Sum.inr ⟨2, _⟩`
  values that the faces do not match syntactically, and each case has to be
  re-normalized by hand. Declare the four-way eliminator once,
  `@[elab_as_elim] theorem hpVtx_cases (u) (orig … ) (dup) (tipV) (tipDup)`,
  and `induction u using hpVtx_cases` hands back goals already phrased in the
  names — the shape-pair case analysis of the certificate (sixteen goals) then
  closes with the face lemmas and nothing else.

### `simp`, `omega`, and mathlib shapes

- `simp only [foo_iff]` on an `↔` goal rewrites **both** sides, so witnesses
  afterwards must be supplied in the rewritten form (`Or.inl ⟨_, _, rfl⟩`
  rather than the membership lemma). Conversely `rw` with an iff cannot fire
  under a binder — `∃ T ∈ S, …` needs `simp only`.
- `omega` ignores hypotheses over variables typed `Ty.nat.denote` (reducible ≠
  syntactic `ℕ`).
- `simp` will not rewrite inside instance arguments — use term-mode defeq
  (`Fintype.card_fin _`, plain `exact`) instead.
- mathlib's `isClique_compl`/`isIndepSet_compl` take `G` explicitly, so
  dot-notation `.mp` fails on them — write `(isClique_compl G).mp`.
- `rw` with a lemma whose statement quantifies over a *predicate*
  (`CNF.forall_length_relabel`, with its `P : ℕ → Prop`) fails higher-order
  unification: "did not find an occurrence of the pattern". Reach for the
  specialized form when there is one (`CNF.width_relabel`) rather than
  instantiating `P` by hand.
- When a helper `have` must match a goal mentioning a `Fin` numeral, state it
  *at the numeral* with an explicit type ascription (`(0 : Fin 3)`), not at
  `⟨0, by omega⟩` with a trailing `rfl` to reconcile them. The two are defeq
  and `rw` still refuses; restating is one line, chasing the mismatch is not.

## Adding a `Code` primitive

Rare, and deliberately expensive. A new constructor needs: the constructor with
a docstring saying *why it cannot break the blanket theorem*, an `eval` case, a
`cost` case charging at least the naive interpreter's work, a private
`..._case` lemma stated over plain `ℕ` (so the induction case closes by
`exact`, as for `natAdd_case`), and its case in `cost_size_le_polyBound`.

Prefer deriving: `Code.powEnum` is a derived combinator precisely so that only
`natPowLen` (`b ^ l.length`) had to be trusted. The rule an aggregate must
satisfy is that its output size is bounded by the input's bit content — which
is why there is no general fold and no value-indexed exponentiation.

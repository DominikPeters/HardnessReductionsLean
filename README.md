# Hardness Reductions in Lean

[![CI](https://github.com/DominikPeters/HardnessReductionsLean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/DominikPeters/HardnessReductionsLean/actions/workflows/lean_action_ci.yml)

A [Lean 4](https://lean-lang.org/) / [mathlib](https://github.com/leanprover-community/mathlib4)
library of NP-hardness reductions, organized as a Garey–Johnson-style catalog
of hard problems: machine-checked proofs of the classical reduction
constructions — SAT → 3SAT, SAT → CLIQUE, VERTEX COVER → SUBSET SUM, … —
together with a certificate layer that pins down, syntactically, that the
reduction maps are polynomial-time.

There is no Turing machine in this library, and no formalization of P or NP.
That is the design, not a shortcut, and it is what keeps the library light
enough to grow the way the informal catalog literature does.

## The idea

A textbook NP-hardness proof has two parts of very different character. The
heart is combinatorial: a gadget construction, and an argument that
yes-instances map to yes-instances and back. The other part is resource
accounting — "the construction is clearly polynomial" — which the literature
settles by inspection, because for honest constructions it is visibly true,
and writing it out against a machine model would add nothing to the
mathematics.

A formalization that starts from a machine model must pay for the routine part
first, and pay dearly: structured instances become strings, gadget
constructions become machine programs, and resource bookkeeping runs through
every proof. This library decouples the two parts instead, so that each can be
done in the style appropriate to it.

**The mathematical layer.** A problem is a predicate on structured instances,
and a reduction is a map together with a correctness proof:

```lean
def Problem (α : Type u) := α → Prop

structure Reduction (P : Problem α) (Q : Problem β) where  -- notation: P ⟶ᵣ Q
  map : α → β
  correct : ∀ x, P x ↔ Q (map x)
```

Instances are bundled structures over mathlib types (`SimpleGraph`, CNF
formulas, lists of numbers), so the correctness arguments — the actual
mathematics — are carried out with mathlib's ordinary APIs, at the level of
abstraction the informal proofs use. No resource bounds appear anywhere in
this layer.

**The certificate layer.** Separately,
[`Cert/Language.lean`](HardnessReductions/Cert/Language.lean) defines a small
deep-embedded combinator language `Code σ τ` over a closed universe of
first-order types (numbers, booleans, pairs, lists), with an explicit cost
model that charges numbers by bit length. The language is designed so that a
single theorem, proven once for all programs, gives the resource bound:

```lean
theorem Code.cost_size_le_polyBound (c : Code σ τ) :
    ∃ C d, ∀ x, c.cost x + τ.size (c.eval x) ≤ C * (σ.size x + 1) ^ d
```

A reduction is *certified* by exhibiting its instance map as a `Code` program
and proving that program correct on concrete instances
([`Cert/Bridge.lean`](HardnessReductions/Cert/Bridge.lean)). The polynomial
bound then comes for free: there are no per-reduction cost proofs anywhere in
the library, just as there are none in the literature. Certified reductions
compose, and the certificate of a composite is the composite program. The
recurring proof obligation of an adequacy file — realizing a gadget's tagged
vertex or element names as positions of the emitted list — is served by a
block-numbering layer
([`Cert/Numbering.lean`](HardnessReductions/Cert/Numbering.lean)): a layout is
composed from digit and block combinators, and its bound, injectivity, and
bijection onto the positions are read off rather than re-proved.

**The representation layer.** The two layers meet at concrete instances: each
abstract problem has a concrete counterpart, defined by pulling the predicate
back along a total decoder (`Concrete.CLIQUE x = CLIQUE (decodeGraph x)`),
and certificates speak about the concrete problems. That the concrete problem
faithfully *represents* the abstract one is itself a theorem, once per
problem: encoding any bundled instance and decoding the result reproduces it
up to isomorphism, giving a reduction pair `CLIQUE ⟶ᵣ Concrete.CLIQUE` and
back ([`Graph/Representation.lean`](HardnessReductions/Graph/Representation.lean)).
Composing through such a pair turns a certified reduction between concrete
problems into the reduction between the abstract ones, so a degenerate
decoder cannot hide: what the certified pipeline proves about the abstract
problems is a theorem, not a reading of the decoder. **Every problem in the
catalog carries its representation pair**, one `Representation.lean` per
domain, and the pairs of different domains compose — VERTEX COVER → SET COVER
is recovered abstract-to-abstract with nothing but certificates in between.

**The deferred bridge.** What this library does not contain is a theorem
connecting the cost model to a machine model of polynomial time — mathlib does
not yet have one to connect to. The interface is deliberately a single point:
when a machine model of FP lands in mathlib, one theorem ("the `Code`
interpreter runs in polynomial time") turns every certificate in this catalog
into a machine-model Karp reduction, with no per-reduction work. Until then,
the precise claim of a certificate is: *the map is expressed in a language in
which only polynomial-cost, polynomial-size transformations can be written*,
for a cost model designed to be honest (see the size discipline below).

## The catalog

Reductions are filed under their **target** problem — each is a proof that the
target is hard, and every reduction in the catalog is certified in the `Code`
layer. The picture keeps one arrow per construction; fifteen
further edges
exist in the library as one-line derivations — composites, and the weakening
3SAT → SAT (an instance of `CertifiedReduction.ofRestrict`, whose width test
is a program) — and are omitted to keep it readable.

```mermaid
flowchart LR
  subgraph Logic
    SAT
    SAT3["3SAT"]
    OCC3["3SAT, clauses of length 2–3,<br>≤3 occurrences per variable"]
    NAE3["NOT-ALL-EQUAL 3SAT"]
    M2SAT["MAX 2SAT"]
  end
  subgraph Graphs
    CLIQUE
    IS["INDEPENDENT SET"]
    VC["VERTEX COVER"]
    VCD3["VERTEX COVER,<br>maximum degree ≤ 3"]
    DS["DOMINATING SET"]
    COL["K-COLORABILITY"]
    COL3["3-COLORABILITY"]
    CC["CLIQUE COVER"]
    SMC["SIMPLE MAX CUT"]
    HC["HAMILTONIAN CIRCUIT"]
    HP["HAMILTONIAN PATH"]
  end
  subgraph Networks
    TSP["TRAVELING SALESMAN"]
  end
  subgraph Sets
    SC["SET COVER"]
    HS["HITTING SET"]
    SP["SET PACKING"]
    M3D["3-DIMENSIONAL MATCHING"]
    X3C["EXACT COVER BY 3-SETS"]
  end
  subgraph Numbers
    SS["SUBSET SUM"]
    PART["PARTITION"]
    KNAP["KNAPSACK"]
  end
  SAT --> SAT3
  SAT --> OCC3
  SAT --> M3D
  M3D --> X3C
  SAT --> CLIQUE
  CLIQUE --> IS
  IS --> CLIQUE
  IS --> VC
  VC --> IS
  VC --> DS
  VC --> SC
  VC --> HS
  IS --> SP
  VC --> SS
  VC --> HC
  HC --> HP
  HC --> TSP
  SS --> PART
  SS --> KNAP
  SAT3 --> NAE3
  SAT3 --> M2SAT
  M2SAT --> SMC
  SAT3 --> VCD3
  SAT --> COL3
  COL3 --> COL
  COL --> CC
```

- **SAT** ([`Logic/Sat.lean`](HardnessReductions/Logic/Sat.lean)) — the root
  of the catalog.
- **3SAT** ([`Logic/Sat3.lean`](HardnessReductions/Logic/Sat3.lean)) — hard
  from SAT (clause splitting along a chain of fresh variables).
- **3SAT with clauses of length 2 or 3 and at most 3 occurrences per
  variable** ([`Logic/Sat3/BoundedOcc.lean`](HardnessReductions/Logic/Sat3/BoundedOcc.lean))
  — hard from SAT and from 3SAT (one fresh variable per occurrence,
  linked by an implication cycle). Length-2 clauses are essential: by
  Tovey's theorem, the exactly-length-3 variant is always satisfiable.
- **NOT-ALL-EQUAL 3SAT** ([`Logic/Nae3Sat.lean`](HardnessReductions/Logic/Nae3Sat.lean))
  — hard from 3SAT (one fresh variable per clause plus one global variable
  standing in for the constant `false`). Its restriction is clause width
  *exactly* three, where 3SAT's is at most three: each entry states the
  sharpest restriction its own construction delivers.
- **MAX 2SAT** ([`Logic/MaxSat.lean`](HardnessReductions/Logic/MaxSat.lean))
  — hard from 3SAT (ten clauses of width at most two per source clause, over
  one fresh variable; threshold seven per clause, since a satisfied source
  clause admits exactly seven of its ten and an unsatisfied one at most six).
  The catalog's first *counting* predicate: every entry before it asks whether
  a set exists, this one asks how many clauses an assignment satisfies. The
  width bound is what makes it hard rather than easy in the other direction —
  asking whether *all* clauses of a 2CNF are satisfiable is 2SAT.
- **CLIQUE** ([`Graph/Clique.lean`](HardnessReductions/Graph/Clique.lean)) —
  hard from SAT, from INDEPENDENT SET, from VERTEX COVER.
- **INDEPENDENT SET** ([`Graph/IndepSet.lean`](HardnessReductions/Graph/IndepSet.lean))
  — hard from CLIQUE, from VERTEX COVER, from SAT.
- **VERTEX COVER** ([`Graph/VertexCover.lean`](HardnessReductions/Graph/VertexCover.lean))
  — hard from INDEPENDENT SET, from SAT.
- **VERTEX COVER on graphs of maximum degree at most three**
  ([`Graph/VertexCover/BoundedDegree.lean`](HardnessReductions/Graph/VertexCover/BoundedDegree.lean))
  — hard from 3SAT (a cyclic `T`/`F` circuit per variable, a triangle per
  clause, one connection edge per literal). The catalog's first *structural*
  restriction: the earlier ones constrain formulas, this one constrains
  graphs. Stated as `≤ 3` rather than `= 3` — the construction is not cubic,
  and degree `≤ 2` is polynomial, so this is the sharpest of the
  `≤`-bounds.
- **DOMINATING SET** ([`Graph/DominatingSet.lean`](HardnessReductions/Graph/DominatingSet.lean))
  — hard from VERTEX COVER (edge-vertex gadget).
- **GRAPH K-COLORABILITY** and **GRAPH 3-COLORABILITY**
  ([`Graph/Colorability.lean`](HardnessReductions/Graph/Colorability.lean),
  [`Graph/Colorability3/FromSat.lean`](HardnessReductions/Graph/Colorability3/FromSat.lean),
  [`FromSat/Code.lean`](HardnessReductions/Graph/Colorability3/FromSat/Code.lean),
  [`FromSat/Adequacy.lean`](HardnessReductions/Graph/Colorability3/FromSat/Adequacy.lean))
  — 3-COLORABILITY is hard from SAT, and hence from 3SAT; K-COLORABILITY is
  hard from 3-COLORABILITY by weakening (a program tests the palette size, as
  the 3SAT → SAT weakening tests clause width). The two problems ask different
  questions of one Garey–Johnson instance — a graph and a number, the number
  read as the palette size — so they share `GraphThresholdInstance`, and
  3-COLORABILITY is the `k = 3` restriction, promoted to its own entry as 3SAT
  is. The construction is the palette gadget: a `T`/`F`/`B` triangle names the
  three colours, a polarity pair per variable *is* the assignment, and a chain
  of OR components per clause checks it. Unusually for this reduction it starts
  from *unrestricted* SAT: seeding each clause's chain at a fresh vertex forced
  to `F`'s colour makes clauses of every width — including the empty clause,
  which completes the palette to a `K₄` — uniform, with no width restriction
  and no case split.
- **CLIQUE COVER** ([`Graph/CliqueCover.lean`](HardnessReductions/Graph/CliqueCover.lean))
  — hard from K-COLORABILITY (complementation), and hence from
  3-COLORABILITY and SAT. Garey–Johnson call it PARTITION INTO CLIQUES
  [GT15]; it is the third catalog entry asking a question of the graph-plus-
  number instance. A clique of `Gᶜ` is an independent set of `G`, so splitting
  `Gᶜ` into `k` cliques is colouring `G` with `k` colours. The predicate is
  *defined* as a partition into cliques rather than as `Gᶜ.Colorable k`:
  defining it the second way would make the reduction true by definition and
  prove nothing.
- **SIMPLE MAX CUT** ([`Graph/MaxCut.lean`](HardnessReductions/Graph/MaxCut.lean))
  — hard from MAX 2SAT (Garey–Johnson–Stockmeyer's Theorem 1.2). The counting
  predicate in graph form: a bipartition is any `Bool`-colouring, and the
  content is how many edges it crosses. Three moves
  ([`MaxCut/FromMaxSat2.lean`](HardnessReductions/Graph/MaxCut/FromMaxSat2.lean)):
  a *split* making all clauses distinct two-literal pairs — one fresh variable
  per clause, at opposite polarities in its two half-clauses, with the empty
  clause represented by reading the fresh variable itself, so counting
  survives where a satisfiability reduction would just reject; a positional
  relabeling, where injectivity is spent once; and the GJS *framework*
  ([`MaxCut/Framework.lean`](HardnessReductions/Graph/MaxCut/Framework.lean))
  — two rails joined completely bipartitely, a ladder of `3q + 1` disjoint
  3-edge paths per variable, and per clause a guarded pair edge plus two rail
  attachments. An aligned partition cuts exactly `|A₁| + 2·(satisfied pairs)`,
  and misalignment costs a rail column or a ladder (`3q + 1` bad edges) that
  the at most `3q` clause edges cannot repay. The certificate
  ([`FromMaxSat2/Code.lean`](HardnessReductions/Graph/MaxCut/FromMaxSat2/Code.lean),
  [`Adequacy.lean`](HardnessReductions/Graph/MaxCut/FromMaxSat2/Adequacy.lean))
  numbers the vertices in six contiguous blocks — every index range built from
  the input's own lists, never from a number — and reads the decoded output
  graph back as the framework graph through that numbering. Unit weights only;
  the weighted MAX CUT [ND16] waits for a weights convention, and this entry
  will become its restriction.
- **HAMILTONIAN CIRCUIT** ([`Graph/HamiltonianCircuit.lean`](HardnessReductions/Graph/HamiltonianCircuit.lean))
  — hard from VERTEX COVER (Garey–Johnson's Theorem 3.4). The last of the
  "six basic problems", and the catalog's largest single construction: a
  twelve-node cover-testing component per edge, the components at a vertex
  strung into a chain, and `k` selector nodes joined to both ends of every
  chain, so that a circuit may enter exactly `k` chains
  ([`HamiltonianCircuit/FromVertexCover.lean`](HardnessReductions/Graph/HamiltonianCircuit/FromVertexCover.lean)).
  Both directions are *local*: the forward one never writes down a walk — it
  exhibits the chosen edges as a relation, shows every node has exactly two of
  them and that they connect, and hands that to the 2-factor packaging; the
  backward one never slices the circuit into arcs — it reads each component's
  mode off two Booleans, propagates along chains, and counts selector-incident
  pairs. The predicate is deliberately not mathlib's `SimpleGraph.IsHamiltonian`,
  whose one-vertex convention would leak into every gadget proof. Three
  branches, since Garey–Johnson's `1 ≤ K ≤ |V|` is an assumption we do not get
  to make — and three branches in the certificate too
  ([`FromVertexCover/Code.lean`](HardnessReductions/Graph/HamiltonianCircuit/FromVertexCover/Code.lean),
  [`Adequacy.lean`](HardnessReductions/Graph/HamiltonianCircuit/FromVertexCover/Adequacy.lean)),
  the library's first program that is not a straight-line gadget build. The
  program never deduplicates and never counts up to `k`: the non-isolated
  vertices are the *positions* incident to a sanitized edge, and the `k`
  selectors are the positions below the threshold.
- **HAMILTONIAN PATH** ([`Graph/HamiltonianPath.lean`](HardnessReductions/Graph/HamiltonianPath.lean))
  — hard from HAMILTONIAN CIRCUIT (Garey–Johnson [GT39]): duplicate the
  distinguished vertex, joining the copy to exactly the original's neighbours,
  and hang a pendant off each half, so the graph reads
  `pendant — v₀ — … — duplicate — pendant`
  ([`HamiltonianPath/FromHamiltonianCircuit.lean`](HardnessReductions/Graph/HamiltonianPath/FromHamiltonianCircuit.lean)).
  A pendant has one neighbour, so it must be an *end* of any Hamiltonian path —
  the path-side counterpart of the degree-2 forcing the HC entry runs on — and
  the path between the pendants, with its ends deleted and its two copies of
  `v₀` glued, is a Hamiltonian circuit. The gluing is only sound with three
  vertices or more: on a single edge the gadget has a Hamiltonian path while
  the source has no circuit, so the reduction (and its program) branches, the
  degenerate side answering with the *empty* graph — the smallest no-instance
  of a problem whose one-vertex instance is a yes. The certificate
  ([`FromHamiltonianCircuit/Certified.lean`](HardnessReductions/Graph/HamiltonianPath/FromHamiltonianCircuit/Certified.lean))
  is the cheapest in the catalog: the program appends three vertices and a
  handful of edges, so the numbering is the block layout `fin n ▸ fin 3` and
  nothing else, and the adequacy proof is sixteen shape pairs, each an edge
  family of the program against an adjacency face of the gadget.
- **TRAVELING SALESMAN** ([`Networks/TravelingSalesman.lean`](HardnessReductions/Networks/TravelingSalesman.lean))
  — hard from HAMILTONIAN CIRCUIT (Garey–Johnson [ND22], and Karp's): distance
  `1` along an edge of the graph, `2` across a non-edge, budget the number of
  cities
  ([`TravelingSalesman/FromHamiltonianCircuit.lean`](HardnessReductions/Networks/TravelingSalesman/FromHamiltonianCircuit.lean)).
  A tour spends at least `1` per city, so it comes in on budget exactly when
  every step it takes is an edge. The first entry of the `Networks/` domain
  (GJ's ND section) and the library's first *weighted* problem: distances are
  `ℕ` with symmetry carried as a field, so the entry states the symmetric
  problem GJ states, and the concrete layer keeps that field free by decoding a
  weight under the key `(min i j, max i j)`. The entry's real content is not
  arithmetic but a change of representation — TSP quantifies over *orderings*
  of the cities where HAMILTONIAN CIRCUIT quantifies over walks — and that is
  `exists_isHamiltonianCycle_iff_exists_equiv` (`Hamiltonicity.lean`), proved
  once: a graph on three vertices or more has a Hamiltonian cycle exactly when
  its vertices enumerate cyclically along adjacencies. The certificate
  ([`FromHamiltonianCircuit/Certified.lean`](HardnessReductions/Networks/TravelingSalesman/FromHamiltonianCircuit/Certified.lean))
  emits the full `n²` distance matrix, which costs nothing in the size model
  and means the decoder's junk default is never consulted.
- **SET COVER** ([`Sets/SetCover.lean`](HardnessReductions/Sets/SetCover.lean))
  — hard from VERTEX COVER (cover the edges by vertex stars).
- **HITTING SET** ([`Sets/HittingSet.lean`](HardnessReductions/Sets/HittingSet.lean))
  — hard from VERTEX COVER (a vertex cover *is* a hitting set of the edge
  system). SET COVER's dual, over the same instance type: the two problem
  statements are each other's with the roles of positions and elements
  exchanged.
- **SET PACKING** ([`Sets/SetPacking.lean`](HardnessReductions/Sets/SetPacking.lean))
  — hard from INDEPENDENT SET and from CLIQUE. The construction is the
  *same* vertex-star system that SET COVER uses, read the other way round: two
  distinct vertices are non-adjacent exactly when their stars are disjoint.
  Composed with complementation, CLIQUE → SET PACKING is Karp's original
  reduction, whose ground elements are the non-edges.
- **3-DIMENSIONAL MATCHING** ([`Sets/Matching3D.lean`](HardnessReductions/Sets/Matching3D.lean))
  — hard from SAT and from 3SAT (Garey–Johnson's truth-setting /
  satisfaction-testing / garbage-collection construction, the catalog's first
  genuinely multi-part gadget).
- **EXACT COVER BY 3-SETS** ([`Sets/ExactCover3.lean`](HardnessReductions/Sets/ExactCover3.lean))
  — hard from 3-DIMENSIONAL MATCHING, and hence from SAT and 3SAT (merge
  the three coordinate sets into a disjoint union; the sets are automatically
  3-element because the three coordinates land in three different summands).
- **SUBSET SUM** ([`Numbers/SubsetSum.lean`](HardnessReductions/Numbers/SubsetSum.lean))
  — hard from VERTEX COVER (Karp's base-4 digit construction).
- **PARTITION** ([`Numbers/Partition.lean`](HardnessReductions/Numbers/Partition.lean))
  — hard from SUBSET SUM.
- **KNAPSACK** ([`Numbers/Knapsack.lean`](HardnessReductions/Numbers/Knapsack.lean))
  — hard from SUBSET SUM (sizes and values both the given numbers, so the
  capacity bounds from above exactly what the goal bounds from below).

Twenty-five problems and forty-one reductions, every one certified end to
end. Keeping the correctness catalog and the certified catalog equal is the
standing milestone — the library's thesis is that certification is cheap
enough to be universal — so a new entry lands with its certificate or
acquires one before the next entry starts. Certified reductions compose (the
certificate of a composite is the composite program), and every entry carries
its representation theorems (`<Domain>/Representation.lean`, all five
domains): each abstract problem reduces to its concrete encoding and back, so
the certified pipeline's conclusions transfer to the abstract problems by
composition.

## What exactly is proven

For every reduction in the catalog:

- a machine-checked equivalence `P x ↔ Q (map x)` for **every** instance `x` —
  including degenerate ones (empty formulas, empty clauses, isolated vertices,
  thresholds exceeding the vertex count). There are no well-formedness side
  conditions and no "WLOG".

For every certified reduction — today, all of them — additionally:

- the instance map is a program of the `Code` language, correct with respect
  to total decoding of concrete instances, and therefore of polynomially
  bounded cost and output size by the generic theorem.

Not proven, by design:

- anything about Turing machines, P, NP, or NP-completeness — there is no
  formal statement "SAT is NP-complete" here, and no claim of membership in
  NP for any problem;
- the connection between the `Code` cost model and a machine model (the
  deferred bridge above);
- the adequacy of the cost model, which is a design judgment enforced by
  discipline rather than by a theorem. The discipline is spelled out below,
  so it can be audited. (The adequacy of the *encodings* is deliberately not
  on this list: for every problem in the catalog it is the theorem pair of its
  domain's `Representation.lean`.)

## Size discipline

The certificates are only as honest as the size model, so the library follows
strict rules, chosen to make the eventual bridge theorem true rather than
convenient:

- **Explicit element lists.** Graph instances carry an explicit vertex list
  (isolated vertices are represented); SUBSET SUM instances carry a list of
  numbers (duplicates are distinct items). Instance size is never measured by
  a succinct proxy.
- **Numbers cost their bit length**, and no `Code` combinator can iterate a
  number of times given by a number's *value* — only list lengths drive
  iteration. Exponentiation is the sharp case: `natPowLen` takes its exponent
  from a list, never from a number, so a program wanting `b ^ j` must exhibit
  a list of length `j`. Base-4 place values are therefore exponentially large
  numbers of only linearly many bits.
- **Fresh names are tagged tuples.** Gadget constructions never generate
  fresh objects from a counter; a fresh vertex or variable is a tagged tuple
  of input objects (an occurrence is "clause × position within it"), so
  instance maps stay structural. A concrete instance has only `ℕ` labels, so
  a certificate has to *realize* those tags as numbers; it does so with an
  injective pairing (`Code.natPair`), and the reduction proof asks nothing of
  the realization but injectivity (`CNF.satisfiable_relabel`).
- **Junk-tolerant decoding.** Concrete instances decode *totally*: a graph's
  vertices are the positions of its vertex list, its edges are the in-range
  index pairs, everything else is ignored. Every value means something, so no
  well-formedness predicates infect the statements.

The discipline has visible mathematical consequences. For instance, the
DOMINATING SET reduction has threshold `k + (number of isolated vertices)`
where the textbook says "WLOG assume no isolated vertices": the WLOG is a
preprocessing pass that a formal reduction has to either implement or, as
here, absorb into the construction.

## Restrictions: "hard even if"

Garey and Johnson's "remains NP-complete even if …" is first-class and
promise-free: `P.restrict R` conjoins the side condition into the predicate
(`fun x ↦ R x ∧ P x`), so a reduction *into* a restriction is exactly a
hardness-even-if proof, and no promise infects the instance types.
`Reduction.codRestrict` builds such a reduction from one whose gadgets satisfy
`R` by construction; weakening in the other direction (`Reduction.ofRestrict`)
requires the restriction to be decidable — the classical requirement that
promises be checkable falls out of the formalization by itself. The
bounded-occurrence 3SAT entry is the model instance of the pattern.

## Building

Requires the Lean toolchain pinned in [`lean-toolchain`](lean-toolchain)
(elan installs it automatically) and mathlib's build cache:

```
lake exe cache get
lake build
```

CI builds every push. API documentation is generated with doc-gen4 and
published at <https://dominikpeters.github.io/HardnessReductionsLean/>.

Three documents carry the working conventions:
[`CLAUDE.md`](CLAUDE.md) for the architecture and file layout,
[`STYLE.md`](STYLE.md) for how to state a reduction, build a gadget, write a
certificate annex, and get past the tactic failures that recur here, and
[`ROADMAP.md`](ROADMAP.md) for what is next.

## Roadmap

The library is a growing prototype; [`ROADMAP.md`](ROADMAP.md) keeps the
prioritized queue. The standing themes:

- **Aggregation in `Code`.** The language deliberately has no general fold —
  an unrestricted fold would break the once-and-for-all polynomial theorem,
  since accumulators can grow exponentially. Instead, bounded aggregates are
  added one at a time, each paying for its own case of the polynomial theorem
  (`listSum` and the length-indexed exponentiation `natPowLen` are the two
  admitted so far). An operation is eligible exactly when its output size is
  bounded by the input's bit content, and it must carry its own case of the
  blanket theorem.
- **More catalog entries and restrictions** — with HAMILTONIAN CIRCUIT landed,
  Garey–Johnson's "six basic problems" are all present, and HAMILTONIAN PATH
  and TRAVELING SALESMAN are its cheap descendants, the latter opening the
  `Networks/` domain (GJ's ND section) and its weights convention for STEINER
  TREE and the weighted MAX CUT to reuse.
- **The machine-model bridge**, once mathlib has a formalization of
  polynomial-time computation to bridge to.

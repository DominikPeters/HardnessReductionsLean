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
compose, and the certificate of a composite is the composite program.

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
target is hard. Solid arrows are direct constructions, ✓ marks reductions
certified in the `Code` layer, and dotted arrows are one-line compositions.
Seven further edges exist in the library but are omitted from the picture to
keep it readable — SAT → INDEPENDENT SET, SAT → VERTEX COVER, SAT → HITTING
SET, SAT → SET PACKING, SAT → CLIQUE COVER, VERTEX COVER → CLIQUE, and the
weakening 3SAT → SAT — and all seven are certified: the first six are
composites of certified
reductions, and the weakening is an instance of
`CertifiedReduction.ofRestrict` (its width test is a program).

```mermaid
flowchart LR
  subgraph Logic
    SAT
    SAT3["3SAT"]
    OCC3["3SAT, clauses of length 2–3,<br>≤3 occurrences per variable"]
    NAE3["NOT-ALL-EQUAL 3SAT"]
  end
  subgraph Graphs
    CLIQUE
    IS["INDEPENDENT SET"]
    VC["VERTEX COVER"]
    DS["DOMINATING SET"]
    COL["K-COLORABILITY"]
    COL3["3-COLORABILITY"]
    CC["CLIQUE COVER"]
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
  SAT -- ✓ --> SAT3
  SAT -- ✓ --> OCC3
  SAT3 -. ✓ .-> OCC3
  SAT -- ✓ --> M3D
  SAT3 -. ✓ .-> M3D
  M3D -- ✓ --> X3C
  SAT -. ✓ .-> X3C
  SAT3 -. ✓ .-> X3C
  SAT -- ✓ --> CLIQUE
  CLIQUE -- ✓ --> IS
  IS -- ✓ --> CLIQUE
  IS -- ✓ --> VC
  VC -- ✓ --> IS
  VC -- ✓ --> DS
  VC -- ✓ --> SC
  VC -- ✓ --> HS
  IS -- ✓ --> SP
  CLIQUE -. ✓ .-> SP
  VC -- ✓ --> SS
  SS -- ✓ --> PART
  SS -- ✓ --> KNAP
  SAT3 -- ✓ --> NAE3
  SAT -- ✓ --> COL3
  SAT3 -. ✓ .-> COL3
  COL3 -- ✓ --> COL
  COL -- ✓ --> CC
  COL3 -. ✓ .-> CC
```

- **SAT** ([`Logic/Sat.lean`](HardnessReductions/Logic/Sat.lean)) — the root
  of the catalog.
- **3SAT** ([`Logic/Sat3.lean`](HardnessReductions/Logic/Sat3.lean)) — hard
  from SAT ✓ (clause splitting; the certificate builds the chain by
  enumerating clause positions, since `Code` cannot recurse, and realizes the
  tagged chain variables as odd labels).
- **3SAT with clauses of length 2 or 3 and at most 3 occurrences per
  variable** ([`Logic/Sat3/BoundedOcc.lean`](HardnessReductions/Logic/Sat3/BoundedOcc.lean))
  — hard from SAT ✓ and from 3SAT ✓ (the certificate's deduplication is a
  last-occurrence filter, its implication cycles a branch-and-successor
  enumeration, and the occurrence bound needs no counting at all — it holds
  for every output by construction). Length-2 clauses are essential: by
  Tovey's theorem, the exactly-length-3 variant is always satisfiable.
- **NOT-ALL-EQUAL 3SAT** ([`Logic/Nae3Sat.lean`](HardnessReductions/Logic/Nae3Sat.lean))
  — hard from 3SAT ✓ (one fresh variable per clause plus one global variable
  standing in for the constant `false`; the certificate's padding is the
  language's `getD`, built by appending a default to the one-element list
  `Code.listNth` returns). Its restriction is clause width *exactly* three,
  where 3SAT's is at most three: each entry states the sharpest restriction its
  own construction delivers.
- **CLIQUE** ([`Graph/Clique.lean`](HardnessReductions/Graph/Clique.lean)) —
  hard from SAT ✓, from INDEPENDENT SET ✓, from VERTEX COVER ✓.
- **INDEPENDENT SET** ([`Graph/IndepSet.lean`](HardnessReductions/Graph/IndepSet.lean))
  — hard from CLIQUE ✓, from VERTEX COVER ✓, from SAT ✓.
- **VERTEX COVER** ([`Graph/VertexCover.lean`](HardnessReductions/Graph/VertexCover.lean))
  — hard from INDEPENDENT SET ✓, from SAT ✓.
- **DOMINATING SET** ([`Graph/DominatingSet.lean`](HardnessReductions/Graph/DominatingSet.lean))
  — hard from VERTEX COVER ✓ (edge-vertex gadget; the certificate redoes the
  argument directly on concrete graphs, since duplicate edges rule out
  transporting the abstract one).
- **GRAPH K-COLORABILITY** and **GRAPH 3-COLORABILITY**
  ([`Graph/Colorability.lean`](HardnessReductions/Graph/Colorability.lean),
  [`Graph/Colorability3/FromSat.lean`](HardnessReductions/Graph/Colorability3/FromSat.lean),
  [`FromSat/Code.lean`](HardnessReductions/Graph/Colorability3/FromSat/Code.lean),
  [`FromSat/Adequacy.lean`](HardnessReductions/Graph/Colorability3/FromSat/Adequacy.lean))
  — 3-COLORABILITY is hard from SAT ✓, and hence from 3SAT ✓; K-COLORABILITY is
  hard from 3-COLORABILITY by weakening ✓ (a program tests the palette size, as
  the 3SAT → SAT weakening tests clause width). The two problems ask different
  questions of one Garey–Johnson instance (a graph and a number, the number
  being the palette size), so they share `GraphThresholdInstance` and its
  encoding, and 3-COLORABILITY is the `k = 3` restriction, promoted to its own
  entry as 3SAT is. The construction is the palette gadget: a `T`/`F`/`B`
  triangle names the three colours, a polarity pair per variable *is* the
  assignment, and a chain of OR components per clause checks it. Unusually for
  this reduction it starts from *unrestricted* SAT: seeding each clause's chain
  at a fresh vertex forced to `F`'s colour, instead of at the clause's first
  literal, makes clauses of every width — including the empty clause, which
  completes the palette to a `K₄` — uniform, with no width restriction and no
  case split. The chain is described positionally rather than recursively,
  which is what lets the certificate be a straight-line enumeration: the
  occurrence list carries each occurrence's position within its clause and its
  clause's width, so "opens the chain" and "closes it" are arithmetic rather
  than a prefix-sum scan the language cannot express. Occurrences form a
  *sigma* of `Fin`s rather than a rectangle — clauses differ in width — so the
  numbering is mathlib's `finSigmaFinEquiv` rather than a mixed radix, and its
  injectivity comes free.
- **CLIQUE COVER** ([`Graph/CliqueCover.lean`](HardnessReductions/Graph/CliqueCover.lean))
  — hard from K-COLORABILITY ✓ (complementation), and hence from
  3-COLORABILITY ✓ and SAT ✓. Garey–Johnson call it PARTITION INTO CLIQUES
  [GT15]; it is the third catalog entry asking a question of the graph-plus-
  number instance. A clique of `Gᶜ` is an independent set of `G`, so splitting
  `Gᶜ` into `k` cliques is colouring `G` with `k` colours — both halves are
  already in mathlib (`isIndepSet_compl`, `partitionable_iff_colorable`), so
  the reduction has no combinatorial content and the certificate is the
  `complementCode` program the INDEPENDENT SET ↔ CLIQUE pair already uses.
  The predicate is *defined* as a partition into cliques rather than as
  `Gᶜ.Colorable k`: defining it the second way would make the reduction true
  by definition and prove nothing.
- **SET COVER** ([`Sets/SetCover.lean`](HardnessReductions/Sets/SetCover.lean))
  — hard from VERTEX COVER ✓ (cover the edges by vertex stars).
- **HITTING SET** ([`Sets/HittingSet.lean`](HardnessReductions/Sets/HittingSet.lean))
  — hard from VERTEX COVER ✓ (a vertex cover *is* a hitting set of the edge
  system). SET COVER's dual, over the same instance type: the two problem
  statements are each other's with the roles of positions and elements
  exchanged.
- **SET PACKING** ([`Sets/SetPacking.lean`](HardnessReductions/Sets/SetPacking.lean))
  — hard from INDEPENDENT SET ✓ and from CLIQUE ✓. The construction is the
  *same* vertex-star system that SET COVER uses, read the other way round: two
  distinct vertices are non-adjacent exactly when their stars are disjoint. In
  the certificate layer it is literally the same program serving both, as
  `complementCode` serves both complementation reductions. Composed with
  complementation, CLIQUE → SET PACKING is Karp's original reduction, whose
  ground elements are the non-edges.
- **3-DIMENSIONAL MATCHING** ([`Sets/Matching3D.lean`](HardnessReductions/Sets/Matching3D.lean))
  — hard from SAT ✓ and from 3SAT ✓ (Garey–Johnson's truth-setting /
  satisfaction-testing / garbage-collection construction, the catalog's first
  genuinely multi-part gadget). The certificate numbers the gadget's tagged
  elements in mixed radix and shows the numbering is a *bijection* onto the
  positions of the element lists; 3DM is invariant under renaming its three
  coordinate sets, so that transports the whole construction.
- **EXACT COVER BY 3-SETS** ([`Sets/ExactCover3.lean`](HardnessReductions/Sets/ExactCover3.lean))
  — hard from 3-DIMENSIONAL MATCHING ✓, and hence from SAT ✓ and 3SAT ✓ (merge
  the three coordinate sets into a disjoint union; the sets are automatically
  3-element because the three coordinates land in three different summands).
  The certificate realizes that disjoint union as the *concatenation* of the
  three element lists, and has to sanitize: an index out of range for its own
  coordinate names no triple of the source instance, but may still be a
  position of the concatenation, so it would otherwise name a spurious 3-set.
- **SUBSET SUM** ([`Numbers/SubsetSum.lean`](HardnessReductions/Numbers/SubsetSum.lean))
  — hard from VERTEX COVER ✓ (Karp's base-4 digit construction; the
  certificate assigns one digit position per *occurrence* in the edge list,
  since concrete inputs may repeat an edge).
- **PARTITION** ([`Numbers/Partition.lean`](HardnessReductions/Numbers/Partition.lean))
  — hard from SUBSET SUM ✓.
- **KNAPSACK** ([`Numbers/Knapsack.lean`](HardnessReductions/Numbers/Knapsack.lean))
  — hard from SUBSET SUM ✓ (sizes and values both the given numbers, so the
  capacity bounds from above exactly what the goal bounds from below). Sizes
  and values ride as one list of pairs, not two parallel lists, which is what
  keeps the encoding junk-free.

Nineteen problems and thirty-five reductions, all of them certified end to
end. The
correctness graph and the certified-reduction graph — the subgraph of ✓ edges —
are deliberately tracked as distinct objects, and they currently coincide;
keeping them equal is the standing milestone, so a new entry lands with its
certificate or acquires one before the next entry starts. The certified graph
is closed under composition, because certified reductions compose — the
certificate of a composite is the composite program. Every entry additionally
carries its representation theorems (`<Domain>/Representation.lean`, all four
domains): each abstract problem reduces to its concrete encoding and back, so
the certified pipeline's conclusions transfer to the abstract problems by
composition.

## What exactly is proven

For every reduction in the catalog:

- a machine-checked equivalence `P x ↔ Q (map x)` for **every** instance `x` —
  including degenerate ones (empty formulas, empty clauses, isolated vertices,
  thresholds exceeding the vertex count). There are no well-formedness side
  conditions and no "WLOG".

For the certified reductions, additionally:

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
  so it can be audited. The adequacy of the *encodings* used to sit on this
  list too, and no longer does: for every problem in the catalog it is now the
  theorem pair of its domain's `Representation.lean`.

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
  added one at a time, each paying for its own case of the polynomial theorem.
  Two have landed: `listSum` (its output's bit length is bounded by the list's
  total bit content), which certifies SUBSET SUM → PARTITION, and
  length-indexed exponentiation `natPowLen`, which certifies VERTEX COVER →
  SUBSET SUM. Further aggregates will be admitted on the same terms: an
  operation is eligible exactly when its output size is bounded by the input's
  bit content, and it must carry its own case of the blanket theorem.
- **More catalog entries and restrictions** — next up are the rest of
  3-DIMENSIONAL MATCHING's and EXACT COVER BY 3-SETS' descendants,
  HAMILTONIAN CIRCUIT (the last member of Garey–Johnson's "six basic problems"
  the catalog is missing), and degree-bounded "hard even if" variants.
- **The machine-model bridge**, once mathlib has a formalization of
  polynomial-time computation to bridge to.

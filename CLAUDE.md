# HardnessReductionsLean

A prototype Lean 4 / mathlib library of NP-hardness (Karp) reductions that
deliberately avoids Turing machines and any formalization of P/NP.

## Build

- `lake build` (lake is at `~/.elan/bin/lake`). Mathlib is required via
  `lakefile.toml` and its olean cache is already downloaded; a clean build of
  just this library takes a few minutes, incremental builds seconds.
- Lean toolchain: see `lean-toolchain`. Mathlib uses the new module system
  (`module` / `public import`); this library uses plain imports, which is fine.

## Architecture (see materials/ for the design discussions)

Two-layer design, kept deliberately independent:

1. **Mathematical layer**: `Problem α := α → Prop`, `Reduction P Q` =
   instance map + correctness iff (`P ⟶ᵣ Q` notation), both in `Core.lean`.
   No resource bounds anywhere. Instances are bundled structures with a
   `V : Type` field plus `Fintype`/`DecidableEq`/decidable relation instance
   fields (registered via `attribute [instance]`), so correctness proofs can
   use mathlib's `SimpleGraph` API directly.
2. **Certificate layer** (`Cert/` — generic engine only): a deep-embedded,
   point-free combinator language `Code σ τ` over a closed universe `Ty` of
   first-order types, with evaluator, bit-charged cost model, and a
   once-and-for-all theorem that all programs have polynomially bounded cost
   and output size (`Code.cost_size_le_polyBound`). The bridge from `Code` to
   any future machine-model formalization of FP is a single theorem, to be
   proven when mathlib gets one.
3. **Bridge** (`Cert/Bridge.lean`): `CertifiedReduction` = `Code` program +
   correctness on *concrete* instances; abstract problems pull back along
   total decode functions (`Problem.comap`). Decode totality convention for
   graphs: vertices are the *positions* of the explicit vertex list, edges are
   index pairs, junk ignored — so no well-formedness predicates are needed
   anywhere. Proof gotchas: `omega` ignores hypotheses over variables typed
   `Ty.nat.denote` (reducible ≠ syntactic `ℕ`); `simp` won't rewrite inside
   instance arguments — use term-mode defeq (`Fintype.card_fin _`, plain
   `exact`) instead.

## File layout (Garey–Johnson-style catalog)

Files are organized as a catalog of hard problems, in domain folders
mirroring GJ's appendix sections (`Logic/`, `Graph/`, `Sets/`, `Numbers/`).
The rule: **a reduction is filed under its *target* problem** — it is a proof
that the target is hard.

- `<Domain>/<Problem>.lean` — the catalog entry: the problem definition, with
  a docstring pointing at its hardness proofs.
- `<Domain>/<Problem>/From<Source>.lean` — the reduction Source → Problem
  (correctness). One-line derived compositions get the same treatment
  (e.g. `Graph/VertexCover/FromSat.lean`).
- Certification artifacts are an annex of the reduction:
  `From<Source>/Code.lean` (the `Code` program) and `From<Source>/Adequacy.lean`
  (the `CertifiedReduction`), or a single `From<Source>/Certified.lean` when
  small.
- Shared per-domain material sits at domain level: instance types in
  `<Domain>/Defs.lean`, concrete `Ty` encodings + decoders + `Concrete.*`
  problems in `<Domain>/Encoding.lean` (or `<Domain>/<Problem>/Encoding.lean`
  where the instance type belongs to a single problem family, e.g.
  `Logic/Sat/Encoding.lean`). When several catalog entries ask *different
  questions of the same Garey–Johnson instance*, they share one instance type
  and one encoding, and each entry file holds only its question (precedent:
  `SetSystemInstance` — SET COVER, HITTING SET, SET PACKING).
- A gadget that two reductions read in different ways is not annex material:
  it gets a domain-level pair `<Domain>/<Gadget>.lean` (mathematical layer)
  and `<Domain>/<Gadget>/Code.lean` (program + decoding lemmas), and the
  annexes shrink to their correctness proofs (precedent: `Sets/StarSystem`,
  serving VERTEX COVER → SET COVER and INDEPENDENT SET → SET PACKING).
- Restrictions ("hard even if …", via `Problem.restrict`) nest under their
  problem: `<Domain>/<Problem>/<Restriction>.lean` + hardness in
  `<Problem>/<Restriction>/From<Source>.lean`. Famous restrictions with their
  own literature identity (3SAT) are promoted to top-level entries
  (`Logic/Sat3.lean`).
- Namespaces do NOT mirror paths: everything stays in `Hardness` /
  `Hardness.Cert` regardless of file location.

## Conventions

- Namespace everything under `Hardness`.
- `ROADMAP.md` is the prioritized work queue: delete items when they land,
  and distill any new style lessons into this file at the same time.
- Reduction arrows are `→` in docstrings and README prose; ASCII `->` only
  in commit messages.
- Commit discipline for multi-front batches: engine extensions first, then
  one commit per certificate, then wiring (root imports + README +
  CLAUDE.md). A promotion into a shared file must move the definition and
  all its use-sites in the same commit, so every commit builds.
- Problems are SCREAMING_SNAKE (`CLIQUE`, `INDEPENDENT_SET`, `VERTEX_COVER`,
  `SAT`) — complexity-theory convention, deliberate deviation from mathlib
  style.
- State the mathematical content of each reduction as a standalone lemma over
  unbundled data (e.g. `exists_indepSet_iff_exists_vertexCover`), then define
  the `Reduction` with a trivial glue proof. This avoids fighting structure
  projections and keeps the interesting mathematics reusable.
- Size-model discipline (critical for eventual honesty of the certificates):
  explicit vertex/element lists (isolated vertices are represented), numbers
  charged by bit length (`Nat.size`), no combinator may iterate a
  binary-encoded number of times.
- Fresh names in gadget constructions are *tagged tuples of input objects*,
  realized as dependent pairs / sum types (e.g. `CNF.Occ φ` = clause index ×
  position), never generated counters.
- Watch out: mathlib's `isClique_compl`/`isIndepSet_compl` take `G` explicitly,
  so dot-notation `.mp` fails on them — write `(isClique_compl G).mp`.
- The *direction* of a threshold decides what must be proved about a
  reduction's naming maps. Minimization targets (`s.card ≤ k`) transport
  selections with `Finset.card_image_le` and need nothing else; maximization
  targets (`k ≤ s.card`) need the transfer maps to be **injective**
  (`Finset.card_image_of_injective`). One construction can serve both — the
  vertex-star system covers for VERTEX COVER and packs for INDEPENDENT SET —
  so state the injectivity next to the construction, not in one reduction.

### Certificate-annex style (learned in the cohesion passes)

- Spec lemma names: `foo_eval_true` for `foo.eval x = true ↔ …` boolean
  specs, `mem_foo_eval` for `_ ∈ foo.eval x ↔ …` membership specs
  (precedents: `memEdge_eval_true`, `mem_positions_eval`).
- In a `Certified.lean` annex, wrap helper programs, their specs, and proof
  apparatus in a namespace named after the program (`ComplementCode`,
  `VcToDomSetCode`), reopening it after the top-level program definition when
  later lemmas mention it. Only program-qualified names live at
  `Hardness.Cert` level — this is what prevents clashes under parallel
  authoring (two subagents once both defined `touchTest`). The same rule
  governs `Adequacy.lean`: naming maps, closed-form spec lemmas, and
  unbundled-data combinatorics go inside the program namespace (`open` it
  once at the top; additions made later in the file are still visible
  through that `open`), leaving only the final correctness theorem, the
  `CertifiedReduction`, and the closing `example` at `Hardness.Cert` level
  (precedents: `Split3Code`, `VcToSubsetSumCode`;
  `Clique/FromSat/Adequacy.lean` predates the rule).
- Generic material must not hide in annexes: derived combinators go in the
  derived-combinators section of `Cert/Language.lean` (`Code.cross`,
  `Code.cons`), encodings/decoders/accessors/`Concrete.*` problems in the
  domain's `Encoding.lean`, and any decoded-instance lemma needed twice gets
  promoted to the toolkit (`decodeGraph_adj`, `isVertexCover_iff_goodEdges`,
  `isDominatingSet_iff_fin`).
- Annex template: module docstring citing the generic theorem for the free
  bounds, `rfl` examples exercising the program (include junk input where
  instructive), spec lemmas, correctness, the `CertifiedReduction`, and a
  closing sanity `example` projecting to `⟶ᵣ`.
- `rw` with `decodeGraph`/`Ty.denote`-flavored iff lemmas can fail the motive
  check at instance transparency; fall back to term-mode `Iff.trans` chains,
  `change`, or a closing `exact Iff.rfl`.
- Two more `rw` failures with the same fix (term mode). Lemmas of the shape
  `(∀ i : Fin l.length, p l[i]) ↔ ∀ a ∈ l, p a` are higher-order and `rw`
  will not match them — apply them with the predicate given explicitly
  (`(forall_getElem_iff_forall_mem _ fun S ↦ …).trans`). And `Finset`
  lemmas about a *decoded* family (`Finset.disjoint_left`,
  `Finset.not_disjoint_iff`) fail the instance-transparency check under `rw`
  — use `.mp`/`.mpr` instead.
- State a decoded family's shape as a **quantifier translation**
  (`forall_mem_family : (∀ S ∈ (decodeX …).family, P S) ↔ ∀ q ∈ …, P (…)`),
  not as a list equality to be rewritten with: prove it by
  `have h : … := Iff.rfl` down into the raw concrete lists first, then rewrite
  there. Rewriting a `decodeX (code.eval x)`-flavored list equation *in place*
  unfolds `Ty.denote` and leaves the goal ill-typed for every later tactic.
- `rw` also fails the motive check on `l[i]` when it would move the *list* or
  the *index* (the `i < l.length` proof depends on both). Rewrite with lemmas
  that eliminate the `getElem` (`List.getElem_append_left`, `getElem_map`,
  `getElem_range`, `getElem_zipIdx`) first, then fix up the leftover index
  arithmetic — by then the goal is non-dependent and `rw`/`omega` work.
- Local `Ty` synonyms used as `Code` indices must be `abbrev`, not `def`
  (precedents: `SatTy`, `PlacedTy`); at `def` transparency `rw` fails to match
  across the synonym.
- A `Code` program enumerates; it cannot recurse. When the mathematical layer
  builds a gadget by structural recursion (`chainSplit`), add a *closed form*
  over positions to the reduction file (`splitClause_eq`, proved by the same
  `fun_induction`) and have the certificate match that. The closed form is
  honest mathematics, reusable and worth stating on its own, and it leaves the
  recursion's correctness proofs untouched.
- Concrete instances carry only `ℕ` labels, so the tagged fresh names of a
  gadget have to be realized as numbers: `Code.natPair` for the tuple, plus a
  parity split to keep gadget labels off the input's (`splitVar`). Only
  *injectivity* of the realization is ever needed — `CNF.satisfiable_relabel`
  and `CNF.width_relabel` transport everything else — so prove that and state
  the adequacy lemma "up to relabelling" rather than on the nose.
- Pipeline stages can be certified independently "up to injective
  relabelling" and composed freely, provided every property transported
  between stages (satisfiability, widths, occurrence bounds) is
  relabel-invariant — no stage needs to know how the previous one named its
  variables (precedent: `occ3Code`).
- Define a certificate's naming map as the program's own evaluation
  (`occName := Code.natPair.eval …`, precedent `Occ3Code`): the bridging
  proofs then match syntactically with no under-binder eval rewrites, and
  only the map's injectivity — one `natPair_eval` rewrite — is ever proved
  about it.
- Never rewrite selectively inside `decide`'s Prop argument (`simp only`
  with projection lemmas, say): simp skips the Decidable *instance*
  argument, the term desyncs internally, and afterwards nothing — `rw`,
  `simp`, `kabstract` — matches it. Keep composite forms (`Prod.map …`)
  uniform instead, resolve a Bool `ite` by rewriting the whole `decide …`
  atom via `decide_eq_true`/`decide_eq_false`, and let the closing `rfl`
  absorb the defeq projections.
- `decide` of a bounded `∀ _ ∈ l.zipIdx …` can fail `Decidable` synthesis
  outright (an elaboration-order metavariable in the `Membership` instance);
  state list predicates Bool-natively with `List.all` and reason via
  `List.all_eq_true`.
- Closed forms with *computed* element indices (`(p + 1) % k`) should read
  elements with `getD`, not `getElem`: the index is then a plain `ℕ`
  argument, so `rw`/`omega` work on it without motive trouble, and
  `List.getElem_eq_getD` converts at the end (precedent: `cycleOf_eq`).
- Gadgets over *structured* element types (sums/products of `Fin`, as in 3DM's
  `Ext`/`Slot`) are certified by a **positional numbering**, the set analogue
  of the SAT gadgets' relabelling: give the tags a mixed-radix number
  (`extIdx`, `slotIdx`), prove *injectivity* only (`mulAdd_inj` is the one
  arithmetic fact needed), and upgrade to a bijection for free with
  `Fintype.bijective_iff_injective_and_card` — the element list has exactly as
  many positions as there are tags. The problem then transports along a
  renaming-invariance lemma stated once at the catalog entry
  (`matching3D_iff_of_equiv`), so the mathematical layer never learns that
  elements are numbers.
- When only a *length* matters — element lists whose entries are ignored
  labels — build the list with `Code.cross` from lists already in hand
  (`length_cross_eval`). The language has no `range`; `Code.indices` gets the
  positions when the numbers themselves are wanted.
- `simp only [foo_iff]` on an `↔` goal rewrites **both** sides, so witnesses
  afterwards must be supplied in the rewritten form (`Or.inl ⟨_, _, rfl⟩`
  rather than the membership lemma). Conversely `rw` with an iff cannot fire
  under a binder — `∃ T ∈ S, …` needs `simp only`.
- `Code.branch` yields a *Bool*-conditioned `ite`; relating it to a `Prop`
  `ite` (a closed form like `next_val`) fails `rw`'s motive check on the
  `Decidable` instance. Split with `by_cases` and close each side by
  `if_pos (decide_eq_true h)` / `if_neg`.
- **Sanitize when the tag space is smaller than the position space.** Junk
  input that names nothing in the *source* instance can still name something
  in the target: a 3DM index out of range for its own coordinate is often
  still a position of the concatenated element list, so it would name a
  spurious 3-set. Whenever the certificate's numbering is not onto the
  target's positions from raw input alone, the program must filter first
  (`goodEdges` is the older instance of the same obligation). The tell is that
  the transport lemma's `↔` fails in the backward direction.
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
- A decoded instance's type fields are only *definitionally* `Fin _`
  (`(decodeMatching3D x).W`), so `(t.1 : ℕ)` fails to elaborate and `rw` fails
  its motive check on anything mentioning them. Ascribe the binder type in the
  statement (`∃ t : Fin x.1.length × …, t ∈ (decode… x).triples ∧ …`) and close
  with term-mode `Eq.trans`/`Iff.trans` rather than `rw`.
- Every catalog entry whose elements a gadget will *tag* should ship a
  renaming-invariance lemma next to the problem definition
  (`matching3D_iff_of_equiv`, `exactCover3_iff_of_equiv`): it is what lets the
  certificate transport a tagged construction onto positions, and it is
  reusable by every later reduction into that problem.

### Adding a `Code` primitive

Rare, and deliberately expensive. A new constructor needs: the constructor
with a docstring saying *why it cannot break the blanket theorem*, an `eval`
case, a `cost` case charging at least the naive interpreter's work, a private
`..._case` lemma stated over plain `ℕ` (so the induction case closes by
`exact`, as for `natAdd_case`), and its case in `cost_size_le_polyBound`.
Prefer deriving: `Code.powEnum` is a derived combinator precisely so that only
`natPowLen` (`b ^ l.length`) had to be trusted. The rule an aggregate must
satisfy is that its output size is bounded by the input's bit content — which
is why there is no general fold and no value-indexed exponentiation.

## Known deviations / lint

- `weak.linter.style.header = false` in `lakefile.toml`: no mathlib copyright
  headers here.
- Use `change` not `show` when the goal changes up to defeq (mathlib lint).

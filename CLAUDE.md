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

1. **Mathematical layer** (`Core.lean`, `Problems/`, `Reductions/`):
   `Problem α := α → Prop`, `Reduction P Q` = instance map + correctness iff
   (`P ⟶ᵣ Q` notation). No resource bounds anywhere. Instances are bundled
   structures with a `V : Type` field plus `Fintype`/`DecidableEq`/decidable
   relation instance fields (registered via `attribute [instance]`), so
   correctness proofs can use mathlib's `SimpleGraph` API directly.
2. **Certificate layer** (`Cert/`): a deep-embedded, point-free combinator
   language `Code σ τ` over a closed universe `Ty` of first-order types, with
   evaluator, bit-charged cost model, and a once-and-for-all theorem that all
   programs have polynomially bounded cost and output size
   (`Code.cost_size_le_polyBound`). The bridge from `Code` to any future
   machine-model formalization of FP is a single theorem, to be proven when
   mathlib gets one.
3. **Bridge** (`Cert/Bridge.lean`): `CertifiedReduction` = `Code` program +
   correctness on *concrete* instances; abstract problems pull back along
   total decode functions (`Problem.comap`). Decode totality convention for
   graphs: vertices are the *positions* of the explicit vertex list, edges are
   index pairs, junk ignored — so no well-formedness predicates are needed
   anywhere. Proof gotchas: `omega` ignores hypotheses over variables typed
   `Ty.nat.denote` (reducible ≠ syntactic `ℕ`); `simp` won't rewrite inside
   instance arguments — use term-mode defeq (`Fintype.card_fin _`, plain
   `exact`) instead.

## Conventions

- Namespace everything under `Hardness`.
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

## Known deviations / lint

- `weak.linter.style.header = false` in `lakefile.toml`: no mathlib copyright
  headers here.
- Use `change` not `show` when the goal changes up to defeq (mathlib lint).

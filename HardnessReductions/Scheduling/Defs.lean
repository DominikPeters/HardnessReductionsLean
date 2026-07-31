import Mathlib.Data.List.Basic

/-!
# Scheduling instances

The instance types of Garey–Johnson's *sequencing and scheduling* section (A5),
whose problems are about placing tasks on a time line rather than about graphs,
sets or bare numbers.

## Tasks are an explicit list of numbers, not a carrier type

A task carries nothing but its numbers, so — unlike a graph's vertices or a set
system's ground elements — there is no abstract carrier to name. The instance
is therefore a list, as in `Numbers/`: the *positions* of the list are the
tasks, duplicate entries are distinct tasks, and every question is asked of
functions on `Fin lengths.length`. Nothing has to be transported along a
`Fintype.equivFin`, and the domain's representation pair is a repackaging
rather than a naming theorem (`Scheduling/Representation.lean`).

## Lengths, release times and deadlines are `ℕ`

Garey–Johnson states lengths and deadlines in `Z⁺` and release times in `Z₀⁺`.
We take `ℕ` throughout, for the reason `Networks/Defs.lean` gives for weights:
positivity is not load-bearing for hardness, and a positivity *field* would
have to be re-established by every decoder in the concrete layer, where junk
coordinates must still mean something.

The price is paid in one place, and it is worth naming: a task of length zero
occupies no instant at all, so it is invisible to every load count
(`Scheduling/Timing.lean`). That makes zero-length tasks free — which is
faithful, since a scheduler really is unbothered by them — and it is exactly
where scheduling parts company with packing, where an item of size zero still
has to be put in *some* bin. The reduction from BIN PACKING treats that
divergence explicitly rather than assuming it away.
-/

namespace Hardness

/-- An instance of MULTIPROCESSOR SCHEDULING: the lengths of the tasks, the
number of processors, and the overall deadline. Duplicate entries of `lengths`
are distinct tasks. -/
structure MultiprocessorInstance : Type where
  /-- The lengths of the tasks. -/
  lengths : List ℕ
  /-- The number of processors available. -/
  procs : ℕ
  /-- The deadline every task must meet. -/
  deadline : ℕ

/-- An instance of SEQUENCING WITH RELEASE TIMES AND DEADLINES: one triple
`(length, release, deadline)` per task. One list of triples rather than three
parallel lists, so that no length agreement has to be maintained by a decoder.
Duplicate entries are distinct tasks. -/
structure SequencingInstance : Type where
  /-- The tasks, each a `(length, release time, deadline)` triple. -/
  tasks : List (ℕ × ℕ × ℕ)

end Hardness

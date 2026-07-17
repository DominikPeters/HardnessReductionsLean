import HardnessReductions.Logic.Sat

/-!
# 3SAT with clauses of length 2 or 3 and at most 3 occurrences per variable

The bounded-occurrence version of 3SAT: clauses have length exactly two or
three, and every variable occurs at most three times (counting every literal
position). A restriction of SAT in the sense of `Problem.restrict`, filed
under 3SAT, whose restriction it refines.

Length-2 clauses must be allowed for the restriction to be honest: by
Tovey's theorem, with all clauses of length exactly three the bounded
occurrences make the formula *always* satisfiable.

Hardness proofs (in `BoundedOcc/`): from SAT and from 3SAT
(`FromSat.lean`; relabel occurrences and chain them with implication
cycles).
-/

namespace Hardness

variable {V : Type*}



/-- Number of occurrences of variable `v` in `φ`: every position in every
clause counts, so a variable used twice in one clause occurs twice. -/
def CNF.varOccs [DecidableEq V] (φ : CNF V) (v : V) : ℕ :=
  (φ.map fun c ↦ c.countP fun l ↦ decide (l.var = v)).sum

/-- `varOccs` distributes over concatenation of formulas. -/
theorem CNF.varOccs_append [DecidableEq V] (φ₁ φ₂ : CNF V) (v : V) :
    CNF.varOccs (φ₁ ++ φ₂) v = CNF.varOccs φ₁ v + CNF.varOccs φ₂ v := by
  unfold CNF.varOccs
  rw [List.map_append, List.sum_append]

/-- `varOccs` of a `flatMap` is the sum of the `varOccs` of the pieces. -/
theorem CNF.varOccs_flatMap [DecidableEq V] {ι : Type*} (t : List ι)
    (F : ι → CNF V) (v : V) :
    CNF.varOccs (t.flatMap F) v = (t.map fun a ↦ CNF.varOccs (F a) v).sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    exact CNF.varOccs_append ..

/-- 3SAT, restricted to clauses of length *two or three* with every variable
occurring at most three times — the bounded-occurrence version of 3SAT, in
the promise-free formulation of `Problem.restrict`.

Length-2 clauses must be allowed for the restriction to be honest: by Tovey's
theorem, a CNF all of whose clauses have length exactly three and whose
variables each occur at most three times is *always* satisfiable (via Hall's
theorem), so that variant is trivial rather than hard. Hardness proofs (in
`BoundedOcc/`): from SAT (`FromSat.lean`, `satToSat3Occ3`) and from 3SAT
(`sat3ToSat3Occ3`, by composition through weakening). -/
def SAT3_OCC3 : Problem SatInstance :=
  SAT.restrict fun x ↦
    (∀ c ∈ x.φ, 2 ≤ c.length ∧ c.length ≤ 3) ∧ ∀ v, x.φ.varOccs v ≤ 3

end Hardness

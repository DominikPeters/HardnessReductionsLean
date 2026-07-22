import HardnessReductions.Cert.Bridge
import HardnessReductions.Networks.TravelingSalesman

/-!
# Concrete encoding of network instances

A concrete TSP instance is `(cities, (weights, B))`, the cities an explicit
list (the size-model discipline again: the list's *length* is the number of
cities, its entries are labels) and the weights an association list of
`((i, j), w)`.

## Decoding discipline: the default is `0`, and it never fires

Decoding must be total, so a pair the weight list does not mention has to mean
something, and it means distance `0`. That is the *cheap* default — the
opposite of the `+∞` a minimization problem would morally want — and it is
harmless for two independent reasons. A program that builds a TSP instance
emits every pair, so the default never fires on an emitted instance; and on
junk input a defaulted pair simply names a different, perfectly legitimate
instance, distances being `ℕ` with no positivity demanded (`Networks/Defs.lean`
records why). The alternative — a saturating "larger than any tour" default —
would make the decoder traverse the whole weight list and would infect every
lemma downstream with that traversal.

Lookup is *first match wins* and reads the key `(min i j, max i j)`, which is
what makes the decoded distance symmetric **by construction**: `TSPInstance`'s
`dsymm` field is discharged by `Nat.min_comm` and `Nat.max_comm` and no
well-formedness predicate is needed. An emitter is free to list a pair in
either orientation, or both.
-/

namespace Hardness
namespace Cert

/-- Concrete TSP instances: `(cities, (weights, B))`, weights keyed by an
ordered pair of city positions. -/
abbrev TSPTy : Ty := .pair (.list .nat) (.pair (.list (.pair (.pair .nat .nat) .nat)) .nat)

/-- Look a key up in an association list of weights: first match wins, `0` if
absent. -/
def weightOf (ws : List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) : ℕ :=
  match ws with
  | [] => 0
  | q :: rest => if q.1 = p then q.2 else weightOf rest p

/-- **Reading a lookup off a membership.** If the key occurs with value `v` and
*every* entry under that key carries `v`, the lookup is `v` — no ordering or
distinctness argument needed. Emitters here list `((i, j), w i j)`, whose value
is a function of the key, so the uniqueness hypothesis is free. -/
theorem weightOf_eq_of_mem {ws : List ((ℕ × ℕ) × ℕ)} {p : ℕ × ℕ} {v : ℕ}
    (hmem : (p, v) ∈ ws) (huniq : ∀ q ∈ ws, q.1 = p → q.2 = v) : weightOf ws p = v := by
  induction ws with
  | nil => exact absurd hmem (List.not_mem_nil)
  | cons q rest ih =>
    rw [weightOf]
    by_cases hq : q.1 = p
    · rw [if_pos hq]
      exact huniq q List.mem_cons_self hq
    · rw [if_neg hq]
      refine ih ?_ fun r hr ↦ huniq r (List.mem_cons_of_mem _ hr)
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (congrArg Prod.fst h.symm) hq
      · exact h

/-- Decode a concrete TSP instance. Cities are the *positions* of the city
list; the distance between two of them is the weight listed under the key
`(min, max)`, defaulting to `0`; the bound passes through. -/
def decodeTSP (y : TSPTy.denote) : TSPInstance where
  V := Fin y.1.length
  d := fun a b ↦ weightOf y.2.1 (min a.val b.val, max a.val b.val)
  dsymm := fun a b ↦ by rw [Nat.min_comm, Nat.max_comm]
  B := y.2.2

@[simp] theorem card_decodeTSP (y : TSPTy.denote) :
    Fintype.card (decodeTSP y).V = y.1.length := by
  change Fintype.card (Fin y.1.length) = y.1.length
  rw [Fintype.card_fin]

/-- The decoded distance, unfolded. -/
theorem decodeTSP_d (y : TSPTy.denote) (a b : (decodeTSP y).V) :
    (decodeTSP y).d a b = weightOf y.2.1 (min a.val b.val, max a.val b.val) := rfl

namespace Concrete

/-- TRAVELING SALESMAN on concrete instances. -/
def TRAVELING_SALESMAN : Problem TSPTy.denote :=
  Hardness.TRAVELING_SALESMAN.comap decodeTSP

end Concrete

end Cert
end Hardness

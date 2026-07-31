import HardnessReductions.Cert.Bridge
import HardnessReductions.Networks.TravelingSalesman
import HardnessReductions.Networks.SteinerTree

/-!
# Concrete encoding of network instances

The `Networks/` domain's two concrete encodings, sharing a weight convention:
weights ride in an association list keyed by an *ordered* index pair, read at
`(min i j, max i j)` so that symmetry is a property of the decoder rather than
a side condition on the instance.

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

/-! ## Steiner instances

A concrete STEINER TREE instance is `(vertices, (weighted edges, (required, B)))`.
The weighted-edge list does double duty: an entry `((i, j), w)` says both that
`i` and `j` are joined and that the edge weighs `w`. A separate edge list beside
a weight table would have to be kept consistent by the decoder; one list is
consistent by construction, and matches the shape a program emits anyway (an
edge is emitted with its weight or not at all).

Adjacency is read as `decodeGraph` reads it — either orientation of the index
pair, out-of-range and diagonal pairs ignored — while the *weight* is looked up
under the normalized key `(min i j, max i j)`, exactly as TSP's is, so that the
`Sym2` weight function is well defined with no side condition. An emitter that
lists a pair in one orientation only must therefore list the normalized one;
the program here emits every key with its smaller position first.
-/

/-- Concrete STEINER TREE instances:
`(vertices, (weighted edges, (required vertices, B)))`. -/
abbrev SteinerTy : Ty :=
  .pair (.list .nat) (.pair (.list (.pair (.pair .nat .nat) .nat)) (.pair (.list .nat) .nat))

/-- Decode a concrete STEINER TREE instance. Vertices are the positions of the
vertex list; two of them are joined when the weighted-edge list carries their
index pair in either orientation; the weight of a pair is looked up under the
normalized key, defaulting to `0`; the required vertices are the positions
named by the third component, junk names ignored. -/
def decodeSteiner (y : SteinerTy.denote) : SteinerInstance where
  V := Fin y.1.length
  G := SimpleGraph.fromRel fun i j ↦ ((i : ℕ), (j : ℕ)) ∈ y.2.1.map Prod.fst
  w := Sym2.lift ⟨fun a b ↦ weightOf y.2.1 (min a.val b.val, max a.val b.val),
    fun a b ↦ by simp only []; rw [Nat.min_comm, Nat.max_comm]⟩
  R := Finset.univ.filter fun v ↦ (v : ℕ) ∈ y.2.2.1
  B := y.2.2.2

@[simp] theorem card_decodeSteiner (y : SteinerTy.denote) :
    Fintype.card (decodeSteiner y).V = y.1.length := by
  change Fintype.card (Fin y.1.length) = y.1.length
  rw [Fintype.card_fin]

/-- Adjacency in a decoded Steiner instance, unfolded. -/
theorem decodeSteiner_adj (y : SteinerTy.denote) (u v : (decodeSteiner y).V) :
    (decodeSteiner y).G.Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ y.2.1.map Prod.fst ∨ (v.val, u.val) ∈ y.2.1.map Prod.fst) := by
  rw [show (decodeSteiner y).G = SimpleGraph.fromRel
    (fun i j : Fin y.1.length ↦ ((i : ℕ), (j : ℕ)) ∈ y.2.1.map Prod.fst) from rfl,
    SimpleGraph.fromRel_adj]
  exact Iff.rfl

/-- The decoded weight of a pair, unfolded. -/
theorem decodeSteiner_w (y : SteinerTy.denote) (a b : (decodeSteiner y).V) :
    (decodeSteiner y).w s(a, b) = weightOf y.2.1 (min a.val b.val, max a.val b.val) := rfl

/-- The decoded required set, unfolded. -/
theorem mem_decodeSteiner_R (y : SteinerTy.denote) (v : Fin y.1.length) :
    v ∈ (decodeSteiner y).R ↔ (v : ℕ) ∈ y.2.2.1 := by
  change (v ∈ Finset.univ.filter fun v : Fin y.1.length ↦ (v : ℕ) ∈ y.2.2.1) ↔ _
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

namespace Concrete

/-- TRAVELING SALESMAN on concrete instances. -/
def TRAVELING_SALESMAN : Problem TSPTy.denote :=
  Hardness.TRAVELING_SALESMAN.comap decodeTSP

/-- STEINER TREE IN GRAPHS on concrete instances. -/
def STEINER_TREE : Problem SteinerTy.denote :=
  Hardness.STEINER_TREE.comap decodeSteiner

end Concrete

end Cert
end Hardness

import HardnessReductions.Logic.Sat

/-!
# Slots: reading a clause at `w` fixed positions

Reductions from SAT are written in the literature against clauses of *exactly*
`w` literals — "if any clause has fewer than 3 literals, we may replace it by
an equivalent clause which has exactly 3 literals, merely by repeating one of
the literals which it contains" (Garey–Johnson–Stockmeyer, Theorem 1.1), and
again at width two in their Theorem 1.2. Taken literally that is a preprocessing
pass, and a certified one would need its own program and its own correctness
proof before the interesting construction even starts.

This file discharges the assumption *positionally* instead. Every clause is
given `w` **slots** whatever its width, and a slot past the clause's width
reads the clause's first literal again. The duplication the paper asks for
happens, but nothing is rewritten: the construction reads the original formula
through `slotLit?`, and its index type stays the rectangle `Fin p × Fin w` — no
sigma, no dependence of the names on the widths, and the same `w`-entry block
per clause on the certificate side (`Slots/Code.lean`).

## The width is a parameter

`w` is explicit exactly where nothing else carries it — `Slot`, `allSlots`,
`WidthsOk`, `slotsOf`, `slotKeys` — and implicit everywhere else, where it is
recovered by unification from the type `Slot φ w` of the slot argument. So a
client that reads slots but never enumerates them mentions the width only in the
type ascriptions it already writes.

Clients: degree-bounded VERTEX COVER (`Graph/VertexCover/BoundedDegree/`), whose
circuits are indexed by slots, and MAX 2SAT (`Logic/MaxSat/`), whose ten-clause
blocks are built from the three literals of each clause — both at width three;
and SIMPLE MAX CUT (`Graph/MaxCut/`), which reads a 2CNF at width two.

## The two junk widths

A slot reads an `Option`, because the two widths the technique does not cover
show up here and nowhere else:

* an **empty clause** has no literal at any slot, so `slotLit?` is `none`. The
  conventions at such a slot (`slotPol = true`, `slotVal = false`) are chosen so
  that `SlotHolds` is *false* — the right reading, an empty clause being
  unsatisfiable.
* an **over-wide clause** has literals past position `w - 1` that no slot reads.
  Nothing local can repair that, and `SlotHolds` silently ignores them.

Neither is a soundness problem for a client, because neither can occur in a
yes-instance: `widthsOk_of_satisfiable` says a satisfiable formula of width at
most `w` has `WidthsOk φ w`, and a construction guards its *threshold* on
`WidthsOk` so that everything else is a no-instance. What each client owes is a
proof that its objective is unconditionally bounded on the wrong side of that
guarded threshold.

## `varSlot` is a different thing

`Logic/Sat.lean` has `varSlot`, the position of a *variable* in a variable list.
The two never meet: `varSlot` names a variable, a `Slot` names a position inside
a clause.
-/

namespace Hardness

variable {V : Type*} {φ : CNF V} {w : ℕ}

/-! ## Slots and what they read -/

/-- A slot of `φ`: a clause index together with one of `w` positions. -/
abbrev Slot (φ : CNF V) (w : ℕ) : Type := Fin φ.length × Fin w

/-- Every slot of `φ`, clause by clause. -/
def allSlots (φ : CNF V) (w : ℕ) : List (Slot φ w) :=
  (List.finRange φ.length).flatMap fun i ↦ (List.finRange w).map fun t ↦ (i, t)

theorem mem_allSlots (s : Slot φ w) : s ∈ allSlots φ w :=
  List.mem_flatMap.mpr ⟨s.1, List.mem_finRange _,
    List.mem_map.mpr ⟨s.2, List.mem_finRange _, rfl⟩⟩

theorem nodup_allSlots (φ : CNF V) (w : ℕ) : (allSlots φ w).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · exact (List.nodup_finRange w).map fun t t' h ↦ (Prod.mk.injEq .. ▸ h).2
  · refine (List.nodup_finRange _).imp_of_mem fun _ _ hne ↦ ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨t, -, rfl⟩ ⟨t', -, hc⟩
    exact hne (congrArg Prod.fst hc).symm

/-- The position of its clause that a slot reads: its own, or position zero
when the clause is shorter. -/
def slotPos (φ : CNF V) (s : Slot φ w) : ℕ :=
  if s.2.1 < (φ[s.1.1]'s.1.isLt).length then s.2.1 else 0

/-- The literal a slot reads — `none` exactly for the slots of an empty
clause. -/
def slotLit? (φ : CNF V) (s : Slot φ w) : Option (Literal V) :=
  (φ[s.1.1]'s.1.isLt)[slotPos φ s]?

/-- The variable a slot reads. -/
def slotVar? (φ : CNF V) (s : Slot φ w) : Option V := (slotLit? φ s).map Literal.var

/-- The polarity a slot reads; `true` at a slot reading nothing. -/
def slotPol (φ : CNF V) (s : Slot φ w) : Bool :=
  ((slotLit? φ s).map Literal.polarity).getD true

/-- The value an assignment gives a slot's variable; `false` at a slot reading
nothing. -/
def slotVal (φ : CNF V) (σ : V → Bool) (s : Slot φ w) : Bool :=
  ((slotVar? φ s).map σ).getD false

/-- A slot's literal holds: its variable's value matches its polarity. At a slot
reading nothing this is `false = true`, so such a slot never holds — which is
the right junk convention, an empty clause being unsatisfiable. -/
def SlotHolds (φ : CNF V) (σ : V → Bool) (s : Slot φ w) : Prop :=
  slotVal φ σ s = slotPol φ s

instance (φ : CNF V) (σ : V → Bool) (s : Slot φ w) : Decidable (SlotHolds φ σ s) := by
  unfold SlotHolds
  infer_instance

/-- A slot of a nonempty clause reads a literal of that clause. -/
theorem exists_slotLit? {s : Slot φ w} (h : 0 < (φ[s.1.1]'s.1.isLt).length) :
    ∃ l, slotLit? φ s = some l ∧ l ∈ (φ[s.1.1]'s.1.isLt) := by
  have hlt : slotPos φ s < (φ[s.1.1]'s.1.isLt).length := by
    unfold slotPos
    split <;> omega
  exact ⟨_, List.getElem?_eq_getElem hlt, List.getElem_mem hlt⟩

/-- A literal a slot reads lies in the slot's clause. -/
theorem slotLit?_mem {s : Slot φ w} {l : Literal V} (h : slotLit? φ s = some l) :
    l ∈ (φ[s.1.1]'s.1.isLt) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem_mem hlt

/-- A position inside its clause is read by the slot of that position. -/
theorem slotLit?_mk {i : Fin φ.length} {j : ℕ} (hw : j < w)
    (hj : j < (φ[i.1]'i.isLt).length) :
    slotLit? φ ((i, ⟨j, hw⟩) : Slot φ w) = some ((φ[i.1]'i.isLt)[j]'hj) := by
  have h : slotPos φ ((i, ⟨j, hw⟩) : Slot φ w) = j := if_pos hj
  unfold slotLit?
  rw [h]
  exact List.getElem?_eq_getElem hj

/-- **The bridge**: at a slot that reads a literal, holding is that literal's
holding. -/
theorem slotHolds_iff {σ : V → Bool} {s : Slot φ w} {l : Literal V}
    (h : slotLit? φ s = some l) : SlotHolds φ σ s ↔ l.Holds σ := by
  unfold SlotHolds slotVal slotVar? slotPol Literal.Holds
  rw [h]
  simp

/-- A slot that holds reads a literal: the junk conventions were chosen so that
a slot reading nothing never holds. -/
theorem exists_slotLit?_of_slotHolds {σ : V → Bool} {s : Slot φ w}
    (h : SlotHolds φ σ s) : ∃ l, slotLit? φ s = some l := by
  match hl : slotLit? φ s with
  | some l => exact ⟨l, rfl⟩
  | none =>
    rw [SlotHolds, slotVal, slotVar?, slotPol, hl] at h
    simp at h

/-- Slots reading the same variable get the same value. -/
theorem slotVal_congr {σ : V → Bool} {w' : ℕ} {s : Slot φ w} {s' : Slot φ w'}
    (h : slotVar? φ s = slotVar? φ s') : slotVal φ σ s = slotVal φ σ s' := by
  unfold slotVal
  rw [h]

/-! ## The slots see exactly the clause

The pair of lemmas that is the whole point of the technique: for a clause of
width at most `w`, "some slot of clause `i` holds" and "clause `i` is
satisfied" are the same statement. The forward direction is free — a holding
slot reads a literal of the clause; the backward direction is where the width
bound is spent, a literal at position `j` needing `j < w` to have a slot. -/

/-- A holding slot satisfies its clause. -/
theorem sat_of_slotHolds {σ : V → Bool} {s : Slot φ w} (h : SlotHolds φ σ s) :
    Clause.Sat σ (φ[s.1.1]'s.1.isLt) := by
  obtain ⟨l, hl⟩ := exists_slotLit?_of_slotHolds h
  exact ⟨l, slotLit?_mem hl, (slotHolds_iff hl).mp h⟩

/-- A satisfied clause of width at most `w` has a holding slot. -/
theorem exists_slotHolds_of_sat {σ : V → Bool} {i : Fin φ.length}
    (hw : (φ[i.1]'i.isLt).length ≤ w) (h : Clause.Sat σ (φ[i.1]'i.isLt)) :
    ∃ t : Fin w, SlotHolds φ σ ((i, t) : Slot φ w) := by
  obtain ⟨l, hl, hh⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have hjw : j < w := lt_of_lt_of_le hj hw
  exact ⟨⟨j, hjw⟩, (slotHolds_iff (slotLit?_mk hjw hj)).mpr hh⟩

/-! ## The widths a slot construction is built for -/

/-- The widths the slot technique covers: every clause has between one and `w`
literals. Below it a clause has no readable slot, above it the slots miss
literals; a construction guards its threshold on this predicate rather than
trying to repair either case. -/
def WidthsOk (φ : CNF V) (w : ℕ) : Prop := ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ w

instance (φ : CNF V) (w : ℕ) : Decidable (WidthsOk φ w) := by
  unfold WidthsOk
  infer_instance

/-- **Nothing is lost by the guard**: a satisfiable formula of width at most
`w` has the widths the technique covers, a satisfied clause being nonempty. So
a guarded construction rejects only instances the source problem rejects
anyway. -/
theorem widthsOk_of_satisfiable (hw : ∀ c ∈ φ, c.length ≤ w)
    (hsat : φ.Satisfiable) : WidthsOk φ w := by
  obtain ⟨σ, hσ⟩ := hsat
  refine fun c hc ↦ ⟨?_, hw c hc⟩
  obtain ⟨l, hl, -⟩ := hσ c hc
  exact List.length_pos_of_mem hl

/-! ## The groups

The slots reading one variable, in the order `allSlots` lists them — what a
construction with one component per variable is indexed by. -/

variable [DecidableEq V]

/-- The slots reading variable `u`. -/
def slotsOf (φ : CNF V) (w : ℕ) (u : V) : List (Slot φ w) :=
  (allSlots φ w).filter fun s ↦ decide (slotVar? φ s = some u)

theorem mem_slotsOf {u : V} {s : Slot φ w} : s ∈ slotsOf φ w u ↔ slotVar? φ s = some u := by
  rw [slotsOf, List.mem_filter]
  simp [mem_allSlots]

theorem nodup_slotsOf (φ : CNF V) (w : ℕ) (u : V) : (slotsOf φ w u).Nodup :=
  (nodup_allSlots φ w).filter _

/-- The variables the slots read, without duplicates: the groups a construction
builds a component for. Not `cnfVars`: what matters here is what the *slots*
read, which on an over-wide clause is less than what the formula contains — and
the certificate computes this list from its slot table, so the two layers agree
by construction. -/
def slotKeys (φ : CNF V) (w : ℕ) : List V := ((allSlots φ w).filterMap (slotVar? φ)).dedup

theorem nodup_slotKeys (φ : CNF V) (w : ℕ) : (slotKeys φ w).Nodup := List.nodup_dedup _

/-- The variable a slot reads is one of the keys — so the slot lies in a group
the construction actually builds a component for. -/
theorem mem_slotKeys_of_slotVar? {s : Slot φ w} {u : V} (h : slotVar? φ s = some u) :
    u ∈ slotKeys φ w := by
  rw [slotKeys, List.mem_dedup, List.mem_filterMap]
  exact ⟨s, mem_allSlots s, h⟩

end Hardness

import Mathlib.Data.List.GetD
import HardnessReductions.Logic.Sat

/-!
# Padding a clause to a triple

A gadget reading a 3SAT clause is written against three literals, but 3SAT's
clauses have width *at most* three, so a narrow clause has to be filled up
first. `pad3` fills it with a literal `s` the construction holds false, which
under the intended assignment changes nothing (`sat_pad3Clause_iff`).

The wide case is the reason padding is not merely a convenience. A clause of
four or more literals makes its instance a no-instance of 3SAT, but its first
three literals may well be satisfiable, so a gadget must not truncate: `pad3`
sends such a clause to the constant triple `(s, s, s)` instead, and the target's
own gadget then rejects it. That is what makes the width condition *reflected*
rather than assumed — the backward direction of a correctness proof derives it
(precedents: `naeSatisfiable_naeSplit_iff`, `oneSatisfiable_oneSplit_iff`).

`Logic/Slots.lean` discharges the same "we may assume width exactly `w`" by
re-reading the clause's first literal at an out-of-range slot. The two are for
different situations: slots need no false constant and keep the index type a
rectangle, but they cannot collapse a wide clause, so a construction that has a
literal held false available pads, and one that does not guards its threshold
on `WidthsOk`.
-/

namespace Hardness

variable {V : Type*}

/-- Reading a list at a position either finds an element of the list or falls
back on the default. -/
theorem getD_mem_or_eq {α : Type*} (l : List α) (k : ℕ) (d : α) :
    l.getD k d ∈ l ∨ l.getD k d = d := by
  by_cases h : k < l.length
  · exact Or.inl (by rw [List.getD_eq_getElem l d h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default l d (by omega))

/-- Pad a clause to exactly three literals with the literal `s`, which the
gadget will hold false. A clause of four or more literals is *not* truncated —
it collapses to the constant triple, so that its gadget becomes unsatisfiable
and the width restriction of the source is reflected. -/
def pad3 (s : Literal V) (c : Clause V) : Literal V × Literal V × Literal V :=
  if c.length ≤ 3 then (c.getD 0 s, c.getD 1 s, c.getD 2 s) else (s, s, s)

/-- The padded triple, read as a clause: the shape a gadget's clauses and the
satisfaction lemmas both want. -/
def pad3Clause (s : Literal V) (c : Clause V) : Clause V :=
  [(pad3 s c).1, (pad3 s c).2.1, (pad3 s c).2.2]

/-- Every padded literal is either the padding literal or a literal of the
clause: padding invents nothing. -/
theorem mem_pad3Clause {s : Literal V} {c : Clause V} {l : Literal V}
    (hl : l ∈ pad3Clause s c) : l = s ∨ l ∈ c := by
  have hcomp : ∀ k : ℕ, c.getD k s = s ∨ c.getD k s ∈ c :=
    fun k ↦ (getD_mem_or_eq c k s).symm
  unfold pad3Clause pad3 at hl
  split at hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    exacts [hcomp 0, hcomp 1, hcomp 2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> exact Or.inl rfl

/-- A clause of four or more literals collapses to the constant triple. -/
theorem pad3Clause_of_lt {s : Literal V} {c : Clause V} (h : 3 < c.length) :
    pad3Clause s c = [s, s, s] := by
  unfold pad3Clause pad3
  rw [if_neg (by omega)]

/-- **Padding changes nothing a narrow clause could say**: as long as the
padding literal fails, the padded triple is satisfied exactly when the clause
is. -/
theorem sat_pad3Clause_iff {σ : V → Bool} {s : Literal V} (hs : ¬s.Holds σ)
    {c : Clause V} (hc : c.length ≤ 3) :
    Clause.Sat σ (pad3Clause s c) ↔ Clause.Sat σ c := by
  unfold pad3Clause pad3
  rw [if_pos hc]
  match c with
  | [] => simp [Clause.Sat, hs]
  | [_] => simp [Clause.Sat, hs]
  | [_, _] => simp [Clause.Sat, hs]
  | [_, _, _] => simp [Clause.Sat]
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hc; omega

end Hardness

import HardnessReductions.Counting
import HardnessReductions.Logic.MaxSat
import HardnessReductions.Logic.Sat3
import HardnessReductions.Logic.Slots

/-!
# 3SAT → MAX 2SAT

Garey–Johnson–Stockmeyer's Theorem 1.1. Each source clause `(a ∨ b ∨ c)` is
replaced by ten clauses of at most two literals, over one fresh variable `d`:

```
(a)  (b)  (c)  (d)
(¬a ∨ ¬b)  (¬a ∨ ¬c)  (¬b ∨ ¬c)
(a ∨ ¬d)   (b ∨ ¬d)   (c ∨ ¬d)
```

and the threshold is seven per source clause. The whole content is a count over
the sixteen ways of assigning `a`, `b`, `c`, `d`: **seven of the ten can always
be satisfied if one of `a`, `b`, `c` is true, and only six if none is** — so
`7p` is reached exactly when every source clause has a true literal.

## Counting instead of exhibiting

This is the catalog's first reduction whose correctness is a count rather than a
construction, and the argument has a shape the later counting entries reuse
(`Counting.lean`). The ten clauses of one source clause form a *block*; the
output is the concatenation of the blocks; each block contributes at most seven
whatever the assignment; and the threshold is seven per block. So reaching the
threshold forces *every* block to contribute exactly seven — that is
`eq_of_sum_map_ge` — and only then does a local statement about each source
clause come back out.

Note which direction each half of the block bound is used in. The upper bound
`boolCount_le_seven` holds for *all* sixteen assignments and so needs no
hypothesis at all; it is what makes the junk threshold below sound. The forcing
step is what extracts the satisfying assignment.

## The sixteen cases, decided

`boolCount` is the count as a function of the four Booleans alone, and the three
facts about it — at most seven, seven is attainable when some literal is true,
seven is attained only then — are each `by decide` over `Bool⁴`. Doing the
combinatorics on `Bool` rather than on literals is what keeps this file short:
`numSat_gadgetClauses` transfers the ten clauses to the four bits once, and no
proof afterwards mentions a clause.

## Three slots, and the junk threshold

The paper's "we may assume each clause contains exactly 3 literals, merely by
repeating one of the literals" is discharged positionally by `Logic/Slots.lean`.
The two widths slots do not cover are handled as in degree-bounded VERTEX COVER,
by guarding the *threshold* rather than the formula: the count never exceeds
`7p` (`numSat_le_seven_mul`, which assumes nothing), so asking for `7p + 1` on a
formula with an empty or over-wide clause makes it a no-instance — which is
right, since such a formula is a no-instance of 3SAT. Note the direction: the
VERTEX COVER guard lowered its threshold below an unconditional *lower* bound on
a minimization objective; here it is raised above an unconditional *upper* bound
on a maximization one.
-/

namespace Hardness

variable {V W : Type*} {φ : CNF V}

/-! ## The gadget, as ten clauses over four literals -/

/-- The ten clauses Garey–Johnson–Stockmeyer put in place of `(a ∨ b ∨ c)`,
over the fresh literal `d`. Stated over four arbitrary literals, so that the
counting lemma below never has to look at a slot. -/
def gadgetClauses (a b c d : Literal W) : CNF W :=
  [[a], [b], [c], [d],
    [a.neg, b.neg], [a.neg, c.neg], [b.neg, c.neg],
    [a, d.neg], [b, d.neg], [c, d.neg]]

/-- The gadget is a 2CNF: every one of its ten clauses has one or two
literals. -/
theorem length_le_two_of_mem_gadgetClauses {a b c d : Literal W} :
    ∀ cl ∈ gadgetClauses a b c d, cl.length ≤ 2 := by
  intro cl hcl
  simp only [gadgetClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The number of the ten clauses that hold, as a function of the four truth
values alone. -/
def boolCount (A B C D : Bool) : ℕ :=
  [A, B, C, D, !A || !B, !A || !C, !B || !C, A || !D, B || !D, C || !D].countP id

/-- **At most seven of the ten, always.** No hypothesis: this is what bounds the
objective on junk inputs too, and so what makes the guarded threshold sound. -/
theorem boolCount_le_seven : ∀ A B C D : Bool, boolCount A B C D ≤ 7 := by decide

/-- The value of the fresh variable that attains seven: true exactly when at
least two of the three literals hold. (With one true literal the fresh variable
must be false, with three it must be true, and with two either will do.) -/
def dBit (A B C : Bool) : Bool := (A && B) || (A && C) || (B && C)

/-- **Seven is attained** when one of the three literals holds, at the right
value of the fresh variable. -/
theorem boolCount_dBit : ∀ A B C : Bool,
    (A || B || C) = true → boolCount A B C (dBit A B C) = 7 := by decide

/-- **Seven is attained only then**: six is the ceiling when all three literals
fail, whatever the fresh variable is set to. -/
theorem or_of_le_boolCount : ∀ A B C D : Bool,
    7 ≤ boolCount A B C D → (A || B || C) = true := by decide

/-- **The transfer**: the number of the ten clauses an assignment satisfies is
`boolCount` of the four literals' truth values. Everything after this is
arithmetic on `Bool`. -/
theorem numSat_gadgetClauses (τ : W → Bool) (a b c d : Literal W) :
    (gadgetClauses a b c d).numSat τ =
      boolCount (decide (a.Holds τ)) (decide (b.Holds τ)) (decide (c.Holds τ))
        (decide (d.Holds τ)) := by
  simp [CNF.numSat, gadgetClauses, boolCount, List.countP_cons,
    Clause.sat_singleton_iff, Clause.sat_pair_iff, Literal.holds_neg]

/-! ## The constructed formula -/

/-- A variable of the constructed formula: one of the source variables, or the
fresh variable of a source clause. A *tagged tuple of input objects*, as the
naming discipline requires — no counters. -/
abbrev MaxVar (φ : CNF V) : Type _ := V ⊕ Fin φ.length

/-- The fresh literal of a source clause, positive. -/
def dLit (φ : CNF V) (i : Fin φ.length) : Literal (MaxVar φ) := ⟨Sum.inr i, true⟩

/-- The literal a slot contributes to the gadget: its own, embedded into the
extended variable set. A slot reading nothing — only possible in an empty
clause, which the threshold guard rejects — falls back on the clause's own fresh
literal, a total default that no correctness proof ever looks at. -/
def slotLitE (φ : CNF V) (s : Slot φ 3) : Literal (MaxVar φ) :=
  ((slotLit? φ s).map Literal.embed).getD (dLit φ s.1)

/-- The ten clauses of one source clause. -/
def blockOf (φ : CNF V) (i : Fin φ.length) : CNF (MaxVar φ) :=
  gadgetClauses (slotLitE φ (i, (0 : Fin 3))) (slotLitE φ (i, (1 : Fin 3)))
    (slotLitE φ (i, (2 : Fin 3))) (dLit φ i)

/-- The constructed formula: ten clauses per source clause. -/
def maxSatFormula (φ : CNF V) : CNF (MaxVar φ) :=
  (List.finRange φ.length).flatMap (blockOf φ)

/-- The constructed formula is a 2CNF — the restriction the target problem
imposes, and the only property of it that does not depend on the count. -/
theorem length_le_two_of_mem_maxSatFormula (φ : CNF V) :
    ∀ cl ∈ maxSatFormula φ, cl.length ≤ 2 := by
  intro cl hcl
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hcl
  exact length_le_two_of_mem_gadgetClauses cl hi

/-- The threshold: seven per source clause, or one more — above the largest
attainable count, hence unreachable — on the inputs the slots do not cover. -/
def maxSatThreshold (φ : CNF V) : ℕ :=
  if WidthsOk φ 3 then 7 * φ.length else 7 * φ.length + 1

/-! ## The count, block by block -/

/-- The count splits into the blocks, one per source clause. -/
theorem numSat_maxSatFormula (φ : CNF V) (τ : MaxVar φ → Bool) :
    (maxSatFormula φ).numSat τ =
      ((List.finRange φ.length).map fun i ↦ (blockOf φ i).numSat τ).sum :=
  countP_flatMap _ _ _

/-- Each block contributes at most seven, whatever the formula looks like. -/
theorem numSat_blockOf_le (φ : CNF V) (τ : MaxVar φ → Bool) (i : Fin φ.length) :
    (blockOf φ i).numSat τ ≤ 7 := by
  rw [blockOf, numSat_gadgetClauses]
  exact boolCount_le_seven _ _ _ _

/-- **The unconditional upper bound**: no assignment satisfies more than seven
clauses per source clause. This is what the junk threshold sits above. -/
theorem numSat_le_seven_mul (φ : CNF V) (τ : MaxVar φ → Bool) :
    (maxSatFormula φ).numSat τ ≤ 7 * φ.length := by
  rw [numSat_maxSatFormula]
  have h := sum_map_le_mul_length (l := List.finRange φ.length)
    (g := fun i ↦ (blockOf φ i).numSat τ) (m := 7)
    fun i _ ↦ numSat_blockOf_le φ τ i
  rwa [List.length_finRange, Nat.mul_comm] at h

/-! ## Reading the gadget's literals back

Under `WidthsOk` every slot reads a literal, so `slotLitE` is that literal
embedded, and its holding under an assignment of the extended variable set is
the slot's holding under the restriction. -/

/-- At a slot of a nonempty clause, the gadget's literal holds exactly when the
slot does. -/
theorem holds_slotLitE {σ : V → Bool} {τ : MaxVar φ → Bool}
    (hτ : ∀ v, τ (Sum.inl v) = σ v) {s : Slot φ 3}
    (h : 0 < (φ[s.1.1]'s.1.isLt).length) :
    (slotLitE φ s).Holds τ ↔ SlotHolds φ σ s := by
  obtain ⟨l, hl, -⟩ := exists_slotLit? h
  rw [slotHolds_iff hl, slotLitE, hl]
  simp only [Option.map_some, Option.getD_some]
  unfold Literal.Holds Literal.embed
  rw [hτ]

/-- The three bits a block is counted by, at a clause of a formula with the
widths the slots cover. -/
theorem decide_holds_slotLitE {σ : V → Bool} {τ : MaxVar φ → Bool}
    (hτ : ∀ v, τ (Sum.inl v) = σ v) (hw : WidthsOk φ 3) {i : Fin φ.length} (t : Fin 3) :
    decide ((slotLitE φ (i, t)).Holds τ) = decide (SlotHolds φ σ (i, t)) :=
  decide_eq_decide.mpr (holds_slotLitE hτ (hw _ (List.getElem_mem i.isLt)).1)

/-! ## Correctness -/

/-- **From a satisfying assignment to a count of `7p`**: extend the assignment
to the fresh variables by `dBit`, which is exactly the value each block needs to
reach seven. -/
theorem exists_numSat_of_sat (hw : WidthsOk φ 3) {σ : V → Bool} (hσ : φ.Sat σ) :
    ∃ τ : MaxVar φ → Bool, 7 * φ.length ≤ (maxSatFormula φ).numSat τ := by
  refine ⟨Sum.elim σ fun i ↦ dBit (decide (SlotHolds φ σ (i, (0 : Fin 3))))
    (decide (SlotHolds φ σ (i, (1 : Fin 3)))) (decide (SlotHolds φ σ (i, (2 : Fin 3)))), ?_⟩
  set τ : MaxVar φ → Bool := Sum.elim σ fun i ↦ dBit (decide (SlotHolds φ σ (i, (0 : Fin 3))))
    (decide (SlotHolds φ σ (i, (1 : Fin 3)))) (decide (SlotHolds φ σ (i, (2 : Fin 3)))) with hτdef
  have hτ : ∀ v, τ (Sum.inl v) = σ v := fun _ ↦ rfl
  have hblock : ∀ i : Fin φ.length, (blockOf φ i).numSat τ = 7 := by
    intro i
    -- some slot of clause `i` holds, since the clause is satisfied
    obtain ⟨t, ht⟩ := exists_slotHolds_of_sat (hw _ (List.getElem_mem i.isLt)).2
      (hσ _ (List.getElem_mem i.isLt))
    have hor : (decide (SlotHolds φ σ (i, (0 : Fin 3))) || decide (SlotHolds φ σ (i, (1 : Fin 3)))
        || decide (SlotHolds φ σ (i, (2 : Fin 3)))) = true := by
      have h3 : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
      rcases h3 t with rfl | rfl | rfl <;> simp [decide_eq_true ht]
    have hd : decide ((dLit φ i).Holds τ) = dBit (decide (SlotHolds φ σ (i, (0 : Fin 3))))
        (decide (SlotHolds φ σ (i, (1 : Fin 3)))) (decide (SlotHolds φ σ (i, (2 : Fin 3)))) := by
      simp [dLit, Literal.Holds, hτdef]
    rw [blockOf, numSat_gadgetClauses, decide_holds_slotLitE hτ hw,
      decide_holds_slotLitE hτ hw, decide_holds_slotLitE hτ hw, hd]
    exact boolCount_dBit _ _ _ hor
  rw [numSat_maxSatFormula, sum_map_const fun i _ ↦ hblock i, List.length_finRange]
  omega

/-- **From a count of `7p` to a satisfying assignment**: every block must
contribute exactly seven, and a block reaches seven only when one of its three
slots holds. -/
theorem sat_of_le_numSat (hw : WidthsOk φ 3) {τ : MaxVar φ → Bool}
    (hcount : 7 * φ.length ≤ (maxSatFormula φ).numSat τ) :
    φ.Sat fun v ↦ τ (Sum.inl v) := by
  set σ : V → Bool := fun v ↦ τ (Sum.inl v) with hσdef
  have hτ : ∀ v, τ (Sum.inl v) = σ v := fun _ ↦ rfl
  -- the threshold forces every block to seven
  have hall : ∀ i ∈ List.finRange φ.length, (blockOf φ i).numSat τ = 7 := by
    refine eq_of_sum_map_ge (fun i _ ↦ numSat_blockOf_le φ τ i) ?_
    rw [List.length_finRange, ← numSat_maxSatFormula, Nat.mul_comm]
    exact hcount
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have h7 := hall ⟨i, hi⟩ (List.mem_finRange _)
  rw [blockOf, numSat_gadgetClauses, decide_holds_slotLitE hτ hw,
    decide_holds_slotLitE hτ hw, decide_holds_slotLitE hτ hw] at h7
  -- so one of its three slots holds, and that slot's literal satisfies the clause
  have hor := or_of_le_boolCount _ _ _ _ h7.ge
  have hslot : ∃ t : Fin 3, SlotHolds φ σ ((⟨i, hi⟩ : Fin φ.length), t) := by
    rcases Bool.or_eq_true_iff.mp hor with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨0, of_decide_eq_true h⟩
      · exact ⟨1, of_decide_eq_true h⟩
    · exact ⟨2, of_decide_eq_true h⟩
  obtain ⟨t, ht⟩ := hslot
  exact sat_of_slotHolds ht

/-- **The reduction is correct**: the constructed formula admits `maxSatThreshold`
satisfied clauses exactly when the source is a yes-instance of 3SAT. -/
theorem maxSatAtLeast_maxSatFormula_iff (φ : CNF V) :
    (maxSatFormula φ).MaxSatAtLeast (maxSatThreshold φ) ↔
      (∀ c ∈ φ, c.length ≤ 3) ∧ φ.Satisfiable := by
  constructor
  · rintro ⟨τ, hτ⟩
    by_cases hw : WidthsOk φ 3
    · rw [maxSatThreshold, if_pos hw] at hτ
      exact ⟨fun c hc ↦ (hw c hc).2, _, sat_of_le_numSat hw hτ⟩
    · -- the junk threshold is above the unconditional upper bound
      rw [maxSatThreshold, if_neg hw] at hτ
      exact absurd (hτ.trans (numSat_le_seven_mul φ τ)) (by omega)
  · rintro ⟨h3, σ, hσ⟩
    have hw : WidthsOk φ 3 := widthsOk_of_satisfiable h3 ⟨σ, hσ⟩
    rw [maxSatThreshold, if_pos hw]
    exact exists_numSat_of_sat hw hσ

/-! ## The reduction -/

/-- The instance map: ten clauses per source clause, threshold seven per source
clause. -/
def sat3ToMaxSat2Map (x : SatInstance) : SatThresholdInstance where
  V := MaxVar x.φ
  φ := maxSatFormula x.φ
  k := maxSatThreshold x.φ

/-- **3SAT → MAX 2SAT** (Garey–Johnson–Stockmeyer, Theorem 1.1). -/
def sat3ToMaxSat2 : SAT3 ⟶ᵣ MAX_2SAT :=
  ⟨sat3ToMaxSat2Map, fun x ↦
    ⟨fun h ↦ ⟨length_le_two_of_mem_maxSatFormula x.φ,
      (maxSatAtLeast_maxSatFormula_iff x.φ).mpr h⟩,
      fun h ↦ (maxSatAtLeast_maxSatFormula_iff x.φ).mp h.2⟩⟩

end Hardness

import HardnessReductions.Logic.OneInThree3Sat.FalseBlock
import HardnessReductions.Logic.OneInThree3Sat.Monotone

/-!
# ONE-IN-THREE 3SAT → MONOTONE ONE-IN-THREE 3SAT

Negation is removed by *naming* it: every variable `v` gets a companion `v'`,
every negated literal `¬v` is replaced by the positive literal `v'`, and the
clause

  `ONE(v, v', s)`

pins `v'` to the complement of `v` — provided `s` is held false, which is what
the three clauses of `falseBlock` (`FalseBlock.lean`) are for. Exactly-one
satisfaction of that clause says `v + v' + s = 1`, so with `s` false it says
`v' = ¬v`, which is precisely the demand; there is nothing weaker available,
since an all-positive clause can express no implication.

Two economies keep the construction small. The companion is tagged by the
*variable*, not by the occurrence, so a variable's two literals share one
companion and no clause index enters the fresh names; and the pinning clause is
emitted for every literal rather than only for the negated ones, which costs a
clause and saves the filter — a companion nothing reads is still consistently
pinned.

Every clause emitted is the image of an input clause or has three literals, so
the width condition transfers in both directions and no padding is needed:
unlike the reduction into ONE-IN-THREE 3SAT, this one carries a source whose
clauses already have exactly three literals, and a clause of any other width
makes both instances no-instances for the same reason.

Fresh names are tagged tuples: the extended variable type is
`V ⊕ (Fin 4 ⊕ V)`, with `Sum.inl u` the four variables of the forcing block and
`Sum.inr v` the companion of `v`.
-/

namespace Hardness

variable {V : Type*}

/-! ## The construction -/

/-- The four variables of the forcing block. -/
def monoGlobal (V : Type*) (u : Fin 4) : V ⊕ (Fin 4 ⊕ V) := Sum.inr (Sum.inl u)

/-- A literal, made positive: a positive literal keeps its variable, a negated
one is replaced by the positive literal of that variable's companion. -/
def monoLit (l : Literal V) : Literal (V ⊕ (Fin 4 ⊕ V)) :=
  if l.polarity then ⟨Sum.inl l.var, true⟩ else ⟨Sum.inr (Sum.inr l.var), true⟩

/-- The clause pinning `v`'s companion to its complement: `ONE(v, v', s)`. -/
def compClause (V : Type*) (v : V) : Clause (V ⊕ (Fin 4 ⊕ V)) :=
  [⟨Sum.inl v, true⟩, ⟨Sum.inr (Sum.inr v), true⟩, ⟨monoGlobal V 0, true⟩]

/-- The monotone gadget: the forcing block, then each clause made positive
together with one pinning clause per literal of it. -/
def monoSplit (φ : CNF V) : CNF (V ⊕ (Fin 4 ⊕ V)) :=
  falseBlock (monoGlobal V) ++
    φ.flatMap fun c ↦ c.map monoLit :: c.map fun l ↦ compClause V l.var

/-- The intended extension of an assignment: the original values, the forcing
block's unique solution, and each companion at the complement of its
variable. -/
def monoAssign (σ : V → Bool) : V ⊕ (Fin 4 ⊕ V) → Bool
  | .inl v => σ v
  | .inr (.inl u) => decide (u = 1)
  | .inr (.inr v) => !σ v

/-! ## What the gadget preserves -/

/-- No literal of the gadget formula is negated: that is the whole point of the
construction, and it holds of every input. -/
theorem monoSplit_positive (φ : CNF V) : (monoSplit φ).Positive := by
  intro e he l hl
  rcases List.mem_append.mp he with he | he
  · exact falseBlock_polarity e he l hl
  · simp only [List.mem_flatMap] at he
    obtain ⟨c, -, he⟩ := he
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hl
      unfold monoLit
      split <;> rfl
    · obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp he
      simp only [compClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> rfl

/-- The width condition transfers in both directions: the gadget's own clauses
have three literals, and each input clause is copied literal for literal. -/
theorem monoSplit_length_iff (φ : CNF V) :
    (∀ e ∈ monoSplit φ, e.length = 3) ↔ ∀ c ∈ φ, c.length = 3 := by
  constructor
  · intro h c hc
    have hm : c.map monoLit ∈ monoSplit φ :=
      List.mem_append_right _
        (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩)
    have := h _ hm
    rwa [List.length_map] at this
  · intro h e he
    rcases List.mem_append.mp he with he | he
    · exact falseBlock_width e he
    · simp only [List.mem_flatMap] at he
      obtain ⟨c, hc, he⟩ := he
      rcases List.mem_cons.mp he with rfl | he
      · rw [List.length_map]
        exact h c hc
      · obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp he
        rfl

/-! ## Correctness

Both directions run through one lemma: as soon as every companion carries the
complement of its variable, a positive-made clause has exactly the true
literals its original had. -/

/-- **The companion reads the complement**: an exactly-one satisfied pinning
clause, with the global variable false, says the companion is the complement of
its variable. -/
theorem eq_not_of_oneOf3_comp (A B : Bool) (h : oneOf3 A B false = true) : B = !A := by
  revert A B
  decide

/-- A literal and its positive image have the same truth value, once the
companion of its variable carries the complement. -/
theorem decide_holds_monoLit {τ : V ⊕ (Fin 4 ⊕ V) → Bool} {l : Literal V}
    (h : τ (Sum.inr (Sum.inr l.var)) = !τ (Sum.inl l.var)) :
    decide ((monoLit l).Holds τ) = decide (l.Holds fun v ↦ τ (Sum.inl v)) := by
  obtain ⟨v, p⟩ := l
  cases p
  · have h' : τ (Sum.inr (Sum.inr v)) = !τ (Sum.inl v) := h
    simp only [monoLit, Literal.Holds, if_neg (Bool.false_ne_true), h']
    simp
  · simp [monoLit, Literal.Holds]

/-- **The clause is preserved**: a positive-made clause is exactly-one
satisfied precisely when the original is, under the assignment read off the
original variables. -/
theorem one_map_monoLit {τ : V ⊕ (Fin 4 ⊕ V) → Bool} {c : Clause V}
    (h : ∀ l ∈ c, τ (Sum.inr (Sum.inr l.var)) = !τ (Sum.inl l.var)) :
    Clause.One τ (c.map monoLit) ↔ Clause.One (fun v ↦ τ (Sum.inl v)) c := by
  have hc : ((c.map monoLit).countP fun l ↦ decide (l.Holds τ))
      = c.countP fun l ↦ decide (l.Holds fun v ↦ τ (Sum.inl v)) := by
    rw [List.countP_map]
    exact List.countP_congr fun l hl ↦ by
      simp only [Function.comp_apply, decide_holds_monoLit (h l hl)]
  unfold Clause.One
  rw [hc]

/-- **Correctness of the gadget**: the formula is exactly-one satisfiable
exactly when its monotone image is. No width hypothesis enters — the
construction copies each clause literal for literal, and the pinning clauses
are satisfiable whatever the input looks like. -/
theorem oneSatisfiable_monoSplit_iff (φ : CNF V) :
    φ.OneSatisfiable ↔ (monoSplit φ).OneSatisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨monoAssign σ, fun e he ↦ ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact oneSat_falseBlock (fun u ↦ rfl) e he
    · simp only [List.mem_flatMap] at he
      obtain ⟨c, hc, he⟩ := he
      rcases List.mem_cons.mp he with rfl | he
      · exact (one_map_monoLit fun l _ ↦ rfl).mpr (hσ c hc)
      · obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp he
        rw [compClause, Clause.one_triple, decide_holds_pos, decide_holds_pos,
          decide_holds_pos]
        have h0 : monoAssign σ (Sum.inl l₀.var) = σ l₀.var := rfl
        have h1 : monoAssign σ (Sum.inr (Sum.inr l₀.var)) = !σ l₀.var := rfl
        have h2 : monoAssign σ (monoGlobal V 0) = false := rfl
        rw [h0, h1, h2]
        cases σ l₀.var <;> rfl
  · rintro ⟨τ, hτ⟩
    have hs : τ (monoGlobal V 0) = false :=
      eq_false_of_oneSat_falseBlock fun e he ↦ hτ e (List.mem_append_left _ he)
    have hcomp : ∀ c ∈ φ, ∀ l ∈ c,
        τ (Sum.inr (Sum.inr l.var)) = !τ (Sum.inl l.var) := by
      intro c hc l hl
      have hmem : compClause V l.var ∈ monoSplit φ :=
        List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨c, hc, List.mem_cons_of_mem _ (List.mem_map_of_mem hl)⟩)
      have h1 := (Clause.one_triple ..).mp (hτ (compClause V l.var) hmem)
      rw [decide_holds_pos, decide_holds_pos, decide_holds_pos, hs] at h1
      exact eq_not_of_oneOf3_comp _ _ h1
    exact ⟨fun v ↦ τ (Sum.inl v), fun c hc ↦
      (one_map_monoLit (hcomp c hc)).mp
        (hτ _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩)))⟩

/-- ONE-IN-THREE 3SAT reduces to MONOTONE ONE-IN-THREE 3SAT: the gadget
preserves the width condition and the question, and its outputs are positive by
construction, so it strengthens into the restriction
(`Reduction.codRestrict`). -/
def oneInThree3SatToMonotone : ONE_IN_THREE_SAT3 ⟶ᵣ MONOTONE_ONE_IN_THREE_SAT3 :=
  Reduction.codRestrict
    (⟨fun x ↦ { V := x.V ⊕ (Fin 4 ⊕ x.V), φ := monoSplit x.φ },
      fun x ↦ and_congr (monoSplit_length_iff x.φ).symm
        (oneSatisfiable_monoSplit_iff x.φ)⟩ : ONE_IN_THREE_SAT3 ⟶ᵣ ONE_IN_THREE_SAT3)
    (fun x ↦ x.φ.Positive)
    fun x ↦ monoSplit_positive x.φ

end Hardness

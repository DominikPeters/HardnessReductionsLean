import Mathlib.Data.List.FinRange
import HardnessReductions.Logic.Pad3
import HardnessReductions.Logic.Sat3
import HardnessReductions.Logic.OneInThree3Sat.FalseBlock

/-!
# 3SAT → ONE-IN-THREE 3SAT

Schaefer's chain gadget. A clause padded to three literals `(u, v, w)` is
replaced by the three exactly-one clauses

  `ONE(¬u, a, b)`, `ONE(v, b, c)`, `ONE(¬w, c, d)`

over four fresh variables `a, b, c, d` of that clause. The chain propagates:
if `u`, `v` and `w` all fail then `¬u` is true, forcing `a = b = false`; the
middle clause then forces `c` true; and the last clause already has `¬w` true,
so `c` true is one too many. Conversely a holding literal always leaves a legal
choice — `oneVal` names it, and the seven satisfying triples are checked
exhaustively rather than argued (`oneOf3_gadget_of_or`).

The asymmetry of the three positions is essential and is what makes the gadget
unlike NAE3SAT's. Not-all-equal satisfaction is invariant under complementing
the assignment, which is what lets that reduction *assume* its global variable
false; exactly-one satisfaction has no such symmetry, so this reduction has to
**force** the variable it wants held false, with the three clauses of
`falseBlock` (`FalseBlock.lean`).

With `s` held false the padding of `Logic/Pad3.lean` applies unchanged: a
narrow clause is filled up with `s`, and a clause of four or more literals —
whose instance is a no-instance of 3SAT, but whose first three literals might
be satisfiable — collapses to the constant triple `(s, s, s)`, whose chain no
assignment can satisfy. The width condition is therefore *reflected*: the
backward direction derives it rather than assuming it.

Fresh names are tagged tuples: the extended variable type is
`V ⊕ (Option (Fin φ.length) × Fin 4)`, with `(none, u)` the four variables of
the forcing block — `(none, 0)` being `s` — and `(some i, u)` the four
variables of clause `i`'s chain.
-/

namespace Hardness

variable {V W : Type*}

/-! ## The gadget's Boolean core

Everything the chain does depends on the input only through the truth values of
the three padded literals, so the whole case analysis lives on `Bool` and is
discharged by `decide`. -/

/-- The intended values of a chain's four fresh variables, as a function of the
three padded literals' truth values: `a` and `b` split the first clause
according to `u`, `c` fires exactly when `u` and `v` both fail, and `d` carries
`w` whenever `c` does not already. -/
def oneVal (X Y Z : Bool) (u : Fin 4) : Bool :=
  if u = 0 then X && Y else if u = 1 then X && !Y else if u = 2 then !X && !Y
  else Z && (X || Y)

/-- **Soundness of the chain, on Booleans**: however the four fresh variables
are set, the three exactly-one demands can be met only if one of the three
padded literals holds. -/
theorem or_of_oneOf3_gadget (X Y Z A B C D : Bool) (h₁ : oneOf3 (!X) A B = true)
    (h₂ : oneOf3 Y B C = true) (h₃ : oneOf3 (!Z) C D = true) :
    (X || Y || Z) = true := by
  revert X Y Z A B C D
  decide

/-- **Completeness of the chain, on Booleans**: when one of the three padded
literals holds, `oneVal` meets all three exactly-one demands. -/
theorem oneOf3_gadget_of_or (X Y Z : Bool) (h : (X || Y || Z) = true) :
    oneOf3 (!X) (oneVal X Y Z 0) (oneVal X Y Z 1) = true
      ∧ oneOf3 Y (oneVal X Y Z 1) (oneVal X Y Z 2) = true
      ∧ oneOf3 (!Z) (oneVal X Y Z 2) (oneVal X Y Z 3) = true := by
  revert X Y Z
  decide

/-- Relabeling commutes with negation — a literal's polarity is not what a
naming map touches. Two of the three clauses of a chain read a padded literal
negated, so this is what lets the certificate move the negation across the
realization of the tags. -/
theorem Literal.relabel_neg (f : V → W) (l : Literal V) :
    Literal.relabel f l.neg = (Literal.relabel f l).neg := rfl

/-! ## The gadget on one clause -/

/-- The chain replacing a clause padded to `(u, v, w)`: three exactly-one
clauses over the clause's four fresh variables. -/
def oneGadget (fresh : Fin 4 → V) (t : Literal V × Literal V × Literal V) : CNF V :=
  [[t.1.neg, ⟨fresh 0, true⟩, ⟨fresh 1, true⟩],
    [t.2.1, ⟨fresh 1, true⟩, ⟨fresh 2, true⟩],
    [t.2.2.neg, ⟨fresh 2, true⟩, ⟨fresh 3, true⟩]]

/-- Every clause of the chain has exactly three literals — which is what lets
the reduction land in the restriction `= 3`. -/
theorem oneGadget_width {fresh : Fin 4 → V} {t : Literal V × Literal V × Literal V} :
    ∀ e ∈ oneGadget fresh t, e.length = 3 := by
  intro e he
  simp only [oneGadget, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

/-- **Soundness of the gadget**: an assignment exactly-one satisfying the whole
chain satisfies the padded triple. -/
theorem sat_of_oneSat_gadget {σ : V → Bool} {fresh : Fin 4 → V}
    {t : Literal V × Literal V × Literal V}
    (h : ∀ e ∈ oneGadget fresh t, Clause.One σ e) :
    Clause.Sat σ [t.1, t.2.1, t.2.2] := by
  have h₁ := (Clause.one_triple ..).mp
    (h [t.1.neg, ⟨fresh 0, true⟩, ⟨fresh 1, true⟩] (by simp [oneGadget]))
  have h₂ := (Clause.one_triple ..).mp
    (h [t.2.1, ⟨fresh 1, true⟩, ⟨fresh 2, true⟩] (by simp [oneGadget]))
  have h₃ := (Clause.one_triple ..).mp
    (h [t.2.2.neg, ⟨fresh 2, true⟩, ⟨fresh 3, true⟩] (by simp [oneGadget]))
  rw [decide_holds_neg, decide_holds_pos, decide_holds_pos] at h₁
  rw [decide_holds_pos, decide_holds_pos] at h₂
  rw [decide_holds_neg, decide_holds_pos, decide_holds_pos] at h₃
  rw [Clause.sat_triple]
  exact or_of_oneOf3_gadget _ _ _ _ _ _ _ h₁ h₂ h₃

/-- **Completeness of the gadget**: with the four fresh variables set to their
intended values, a satisfying assignment of the padded triple exactly-one
satisfies the whole chain. -/
theorem oneSat_gadget_of_sat {σ : V → Bool} {fresh : Fin 4 → V}
    {t : Literal V × Literal V × Literal V}
    (hf : ∀ u, σ (fresh u) = oneVal (decide (t.1.Holds σ)) (decide (t.2.1.Holds σ))
      (decide (t.2.2.Holds σ)) u)
    (h : Clause.Sat σ [t.1, t.2.1, t.2.2]) :
    ∀ e ∈ oneGadget fresh t, Clause.One σ e := by
  rw [Clause.sat_triple] at h
  obtain ⟨h₁, h₂, h₃⟩ := oneOf3_gadget_of_or _ _ _ h
  intro e he
  simp only [oneGadget, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rw [Clause.one_triple, decide_holds_neg, decide_holds_pos, decide_holds_pos, hf 0, hf 1]
    exact h₁
  · rw [Clause.one_triple, decide_holds_pos, decide_holds_pos, hf 1, hf 2]
    exact h₂
  · rw [Clause.one_triple, decide_holds_neg, decide_holds_pos, decide_holds_pos, hf 2, hf 3]
    exact h₃

/-! ## The gadget on a formula -/

/-- The stand-in for the constant `false`: the positive literal of the global
variable the forcing block holds false. -/
def oneFalse (V : Type*) (n : ℕ) : Literal (V ⊕ (Option (Fin n) × Fin 4)) :=
  ⟨Sum.inr (none, 0), true⟩

/-- The four variables of the forcing block. -/
def oneGlobal (V : Type*) (n : ℕ) (u : Fin 4) : V ⊕ (Option (Fin n) × Fin 4) :=
  Sum.inr (none, u)

/-- The four variables of clause `i`'s chain. -/
def oneFresh (V : Type*) {n : ℕ} (i : Fin n) (u : Fin 4) : V ⊕ (Option (Fin n) × Fin 4) :=
  Sum.inr (some i, u)

/-- The three literals clause `i` is padded to, over the extended variable
type. -/
def oneTriple (φ : CNF V) (i : Fin φ.length) :
    Literal (V ⊕ (Option (Fin φ.length) × Fin 4)) ×
      Literal (V ⊕ (Option (Fin φ.length) × Fin 4)) ×
      Literal (V ⊕ (Option (Fin φ.length) × Fin 4)) :=
  pad3 (oneFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)

/-- The exactly-one gadget on formulas: the forcing block, then one chain of
three clauses per clause of `φ`. -/
def oneSplit (φ : CNF V) : CNF (V ⊕ (Option (Fin φ.length) × Fin 4)) :=
  falseBlock (oneGlobal V φ.length) ++
    (List.finRange φ.length).flatMap fun i ↦ oneGadget (oneFresh V i) (oneTriple φ i)

/-- Every clause of the gadget formula has exactly three literals. -/
theorem oneSplit_width (φ : CNF V) : ∀ e ∈ oneSplit φ, e.length = 3 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact falseBlock_width e he
  · simp only [List.mem_flatMap] at he
    obtain ⟨i, -, he⟩ := he
    exact oneGadget_width e he

/-! ### The intended assignment -/

/-- The assignment of the extended variables that ignores the fresh ones: the
original assignment, with every gadget variable false. The intended assignment
agrees with it wherever a padded literal can look. -/
def oneBase (φ : CNF V) (σ : V → Bool) : V ⊕ (Option (Fin φ.length) × Fin 4) → Bool :=
  Sum.elim σ fun _ ↦ false

/-- The values clause `i`'s four fresh variables take in the intended
extension. -/
def oneExt (φ : CNF V) (σ : V → Bool) (i : Fin φ.length) (u : Fin 4) : Bool :=
  oneVal (decide ((oneTriple φ i).1.Holds (oneBase φ σ)))
    (decide ((oneTriple φ i).2.1.Holds (oneBase φ σ)))
    (decide ((oneTriple φ i).2.2.Holds (oneBase φ σ))) u

/-- The intended extension of a satisfying assignment: the original values on
the original variables, the forcing block's unique solution on the globals, and
`oneVal` on each chain. -/
def oneAssign (φ : CNF V) (σ : V → Bool) : V ⊕ (Option (Fin φ.length) × Fin 4) → Bool
  | .inl v => σ v
  | .inr (none, u) => decide (u = 1)
  | .inr (some i, u) => oneExt φ σ i u

/-- The intended extension agrees with the base assignment on every literal a
padded clause contains — padding produces only the global variable `s`, false
under both, and literals of the original clause. So the circularity in "set the
chain according to the values of the literals" is only apparent. -/
theorem oneAssign_eq_oneBase {φ : CNF V} {σ : V → Bool} {i : Fin φ.length}
    {l : Literal (V ⊕ (Option (Fin φ.length) × Fin 4))}
    (hl : l ∈ pad3Clause (oneFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)) :
    oneAssign φ σ l.var = oneBase φ σ l.var := by
  rcases mem_pad3Clause hl with rfl | hl'
  · rfl
  · obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hl'
    rfl

/-- The padded triple of clause `i`, as a clause. -/
theorem pad3Clause_oneTriple (φ : CNF V) (i : Fin φ.length) :
    pad3Clause (oneFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)
      = [(oneTriple φ i).1, (oneTriple φ i).2.1, (oneTriple φ i).2.2] := rfl

/-- The global variable is false under the base assignment. -/
theorem not_holds_oneFalse_oneBase (φ : CNF V) (σ : V → Bool) :
    ¬(oneFalse V φ.length).Holds (oneBase φ σ) := by
  change ¬(oneBase φ σ (Sum.inr (none, 0)) = true)
  simp [oneBase]

/-! ### Correctness -/

/-- **Correctness of the gadget**: the formula is a yes-instance of 3SAT —
narrow *and* satisfiable — exactly when its gadget formula is exactly-one
satisfiable. Both conjuncts come out of the backward direction together: a wide
clause would have collapsed to the constant triple, whose chain no assignment
satisfies once the forcing block has held the global variable false. -/
theorem oneSatisfiable_oneSplit_iff (φ : CNF V) :
    ((∀ c ∈ φ, c.length ≤ 3) ∧ φ.Satisfiable) ↔ (oneSplit φ).OneSatisfiable := by
  constructor
  · rintro ⟨hw, σ, hσ⟩
    refine ⟨oneAssign φ σ, fun e he ↦ ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact oneSat_falseBlock (fun u ↦ rfl) e he
    · simp only [List.mem_flatMap] at he
      obtain ⟨i, -, he⟩ := he
      have hagree : ∀ l ∈ pad3Clause (oneFalse V φ.length)
          ((φ[i.1]'i.isLt).map Literal.embed),
          oneAssign φ σ l.var = oneBase φ σ l.var := fun _ hl ↦ oneAssign_eq_oneBase hl
      have hlen : ((φ[i.1]'i.isLt).map
          (Literal.embed (W := Option (Fin φ.length) × Fin 4))).length ≤ 3 := by
        rw [List.length_map]
        exact hw _ (List.getElem_mem _)
      have hsatBase : Clause.Sat (oneBase φ σ)
          (pad3Clause (oneFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)) :=
        (sat_pad3Clause_iff (not_holds_oneFalse_oneBase φ σ) hlen).mpr
          ((Clause.sat_map_embed _ _).mpr (hσ _ (List.getElem_mem _)))
      have hsat : Clause.Sat (oneAssign φ σ)
          (pad3Clause (oneFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)) :=
        (Clause.sat_congr hagree).mpr hsatBase
      have hX : decide ((oneTriple φ i).1.Holds (oneAssign φ σ))
          = decide ((oneTriple φ i).1.Holds (oneBase φ σ)) :=
        decide_eq_decide.mpr
          (Literal.holds_congr (hagree _ (by rw [pad3Clause_oneTriple]; simp)))
      have hY : decide ((oneTriple φ i).2.1.Holds (oneAssign φ σ))
          = decide ((oneTriple φ i).2.1.Holds (oneBase φ σ)) :=
        decide_eq_decide.mpr
          (Literal.holds_congr (hagree _ (by rw [pad3Clause_oneTriple]; simp)))
      have hZ : decide ((oneTriple φ i).2.2.Holds (oneAssign φ σ))
          = decide ((oneTriple φ i).2.2.Holds (oneBase φ σ)) :=
        decide_eq_decide.mpr
          (Literal.holds_congr (hagree _ (by rw [pad3Clause_oneTriple]; simp)))
      refine oneSat_gadget_of_sat (fun u ↦ ?_) hsat e he
      change oneExt φ σ i u = oneVal (decide ((oneTriple φ i).1.Holds (oneAssign φ σ)))
        (decide ((oneTriple φ i).2.1.Holds (oneAssign φ σ)))
        (decide ((oneTriple φ i).2.2.Holds (oneAssign φ σ))) u
      unfold oneExt
      rw [hX, hY, hZ]
  · rintro ⟨τ, hτ⟩
    have hs : τ (Sum.inr (none, 0)) = false :=
      eq_false_of_oneSat_falseBlock (g := oneGlobal V φ.length)
        fun e he ↦ hτ e (List.mem_append_left _ he)
    have hnf : ¬(oneFalse V φ.length).Holds τ := by
      change ¬(τ (Sum.inr (none, 0)) = true)
      rw [hs]
      simp
    have hgadget : ∀ i : Fin φ.length, Clause.Sat τ
        (pad3Clause (oneFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)) := by
      intro i
      rw [pad3Clause_oneTriple]
      refine sat_of_oneSat_gadget (fresh := oneFresh V i) fun e he ↦ hτ e ?_
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, he⟩)
    have hw : ∀ c ∈ φ, c.length ≤ 3 := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      by_contra hlt
      have h3 : 3 < ((φ[j]'hj).map
          (Literal.embed (W := Option (Fin φ.length) × Fin 4))).length := by
        rw [List.length_map]
        omega
      obtain ⟨l, hl, hh⟩ := hgadget ⟨j, hj⟩
      rw [pad3Clause_of_lt h3] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact absurd hh hnf
    refine ⟨hw, fun v ↦ τ (Sum.inl v), fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    refine (Clause.sat_map_embed (W := Option (Fin φ.length) × Fin 4) _ τ).mp ?_
    have hlen : ((φ[j]'hj).map
        (Literal.embed (W := Option (Fin φ.length) × Fin 4))).length ≤ 3 := by
      rw [List.length_map]
      exact hw _ (List.getElem_mem _)
    exact (sat_pad3Clause_iff hnf hlen).mp (hgadget ⟨j, hj⟩)

/-- 3SAT reduces to ONE-IN-THREE 3SAT: the gadget is a correct
3SAT → ONE-IN-THREE SAT reduction whose outputs all have clauses of exactly
three literals, so it strengthens into the restriction
(`Reduction.codRestrict`). -/
def sat3ToOneInThree3Sat : SAT3 ⟶ᵣ ONE_IN_THREE_SAT3 :=
  Reduction.codRestrict
    (⟨fun x ↦ { V := x.V ⊕ (Option (Fin x.φ.length) × Fin 4), φ := oneSplit x.φ },
      fun x ↦ oneSatisfiable_oneSplit_iff x.φ⟩ : SAT3 ⟶ᵣ ONE_IN_THREE_SAT)
    (fun x ↦ ∀ c ∈ x.φ, c.length = 3)
    fun x ↦ oneSplit_width x.φ

end Hardness

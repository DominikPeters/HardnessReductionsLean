import HardnessReductions.Logic.OneInThree3Sat

/-!
# The forcing block: a variable held false

Exactly-one satisfaction has no complementation symmetry, so a gadget building
an exactly-one instance cannot *assume* a distinguished variable false the way
a not-all-equal gadget can (`CNF.exists_naeSat_eq_false`). It has to force it,
and three clauses over four fresh variables do:

  `ONE(s, p, q)`, `ONE(s, p, r)`, `ONE(p, q, r)`

The first two agree except in their last literal, so `q = r`; the third then
reads `p` plus twice `q`, so `q` is false and `p` true; and the first leaves `s`
no room. The block is satisfiable — `p` true, the rest false — so it costs a
construction nothing beyond its three clauses.

Every reduction into an exactly-one problem wants this, so it lives here rather
than in one of them: `FromSat3.lean` pads its narrow clauses with `s`, and
`Monotone/FromOneInThree3Sat.lean` uses `s` as the third literal of the clause
that forces a complementary variable. The certificate side is
`FalseBlock/Code.lean`, which fixes the labels the block is emitted on.
-/

namespace Hardness

variable {V : Type*}

/-- **The forcing block, on Booleans**: its three demands pin the first
variable to `false`. -/
theorem eq_false_of_oneOf3_block (S P Q R : Bool) (h₁ : oneOf3 S P Q = true)
    (h₂ : oneOf3 S P R = true) (h₃ : oneOf3 P Q R = true) : S = false := by
  revert S P Q R
  decide

/-- Three exactly-one clauses over four fresh variables whose only solution
holds the first of them false. -/
def falseBlock (g : Fin 4 → V) : CNF V :=
  [[⟨g 0, true⟩, ⟨g 1, true⟩, ⟨g 2, true⟩],
    [⟨g 0, true⟩, ⟨g 1, true⟩, ⟨g 3, true⟩],
    [⟨g 1, true⟩, ⟨g 2, true⟩, ⟨g 3, true⟩]]

/-- Every clause of the forcing block has exactly three literals. -/
theorem falseBlock_width {g : Fin 4 → V} : ∀ e ∈ falseBlock g, e.length = 3 := by
  intro e he
  simp only [falseBlock, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

/-- Every literal of the forcing block is positive, so a monotone construction
may use it. -/
theorem falseBlock_polarity {g : Fin 4 → V} :
    ∀ e ∈ falseBlock g, ∀ l ∈ e, l.polarity = true := by
  intro e he l hl
  simp only [falseBlock, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> rfl

/-- **The block forces**: an assignment exactly-one satisfying it holds the
first variable false. -/
theorem eq_false_of_oneSat_falseBlock {σ : V → Bool} {g : Fin 4 → V}
    (h : ∀ e ∈ falseBlock g, Clause.One σ e) : σ (g 0) = false := by
  have h₁ := (Clause.one_triple ..).mp
    (h [⟨g 0, true⟩, ⟨g 1, true⟩, ⟨g 2, true⟩] (by simp [falseBlock]))
  have h₂ := (Clause.one_triple ..).mp
    (h [⟨g 0, true⟩, ⟨g 1, true⟩, ⟨g 3, true⟩] (by simp [falseBlock]))
  have h₃ := (Clause.one_triple ..).mp
    (h [⟨g 1, true⟩, ⟨g 2, true⟩, ⟨g 3, true⟩] (by simp [falseBlock]))
  rw [decide_holds_pos, decide_holds_pos, decide_holds_pos] at h₁ h₂ h₃
  exact eq_false_of_oneOf3_block _ _ _ _ h₁ h₂ h₃

/-- **The block is satisfiable**: at its intended values — the second variable
true and the rest false — all three of its clauses are exactly-one
satisfied. -/
theorem oneSat_falseBlock {σ : V → Bool} {g : Fin 4 → V}
    (hg : ∀ u, σ (g u) = decide (u = 1)) : ∀ e ∈ falseBlock g, Clause.One σ e := by
  intro e he
  simp only [falseBlock, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    rw [Clause.one_triple, decide_holds_pos, decide_holds_pos, decide_holds_pos] <;>
    simp [hg 0, hg 1, hg 2, hg 3, oneOf3]

end Hardness

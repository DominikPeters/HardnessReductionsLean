import HardnessReductions.Cert.Bridge
import HardnessReductions.Logic.OneInThree3Sat.FalseBlock.Code
import HardnessReductions.Logic.OneInThree3Sat.Monotone.FromOneInThree3Sat

/-!
# ONE-IN-THREE 3SAT → MONOTONE ONE-IN-THREE 3SAT, certified

The gadget of `oneInThree3SatToMonotone` as a `Code` program, together with its
adequacy. By the generic theorem (`Code.cost_size_le_polyBound`) the program is
polynomial-cost and polynomial-size with no further proof.

Both pieces are small. The program never looks at a clause index — a companion
is tagged by its variable alone — so it is a `listMap` of a `listMap`, with no
enumeration anywhere; and the naming needs no pairing function, the tag space
being one-dimensional: original variables are doubled, the forcing block takes
`1, 3, 5, 7` (`FalseBlock/Code.lean`) and the companion of the variable
labelled `a` takes `2a + 9`.
-/

namespace Hardness
namespace Cert

namespace MonoCode

/-- The label of the companion of the variable labelled `a`: odd, so clear of
the doubled original labels, and above `7`, so clear of the forcing block's. -/
def compLabel (a : ℕ) : ℕ := 2 * a + 9

/-- A literal, made positive: a positive literal keeps its (doubled) variable,
a negated one becomes the positive literal of its companion. -/
def monoLitCode : Code LitTy LitTy :=
  .branch .snd embedLit
    (.pair (Code.add (Code.mul (.const .nat 2) .fst) (.const .nat 9)) (.const .bool true))

/-- The clause pinning a literal's companion to its complement. -/
def compClauseCode : Code LitTy ClauseTy :=
  Code.cons (.pair (Code.mul (.const .nat 2) .fst) (.const .bool true))
    (Code.cons
      (.pair (Code.add (Code.mul (.const .nat 2) .fst) (.const .nat 9)) (.const .bool true))
      (.const ClauseTy [(globalLabel 0, true)]))

/-- One clause's contribution: the clause made positive, then one pinning
clause per literal of it. -/
def monoClauseCode : Code ClauseTy (.list ClauseTy) :=
  Code.cons (.listMap monoLitCode) (.listMap compClauseCode)

/-- The naming map realizing the tags as labels. -/
def monoVar : ℕ ⊕ (Fin 4 ⊕ ℕ) → ℕ
  | .inl v => 2 * v
  | .inr (.inl u) => globalLabel u
  | .inr (.inr v) => compLabel v

theorem monoVar_injective : Function.Injective monoVar := by
  rintro (v | (u | v)) (w | (u' | w')) h
  · have h' : 2 * v = 2 * w := h
    exact congrArg Sum.inl (by omega)
  · have h' : 2 * v = 2 * u'.1 + 1 := h
    omega
  · have h' : 2 * v = 2 * w' + 9 := h
    omega
  · have h' : 2 * u.1 + 1 = 2 * w := h
    omega
  · have h' : 2 * u.1 + 1 = 2 * u'.1 + 1 := h
    have : u = u' := Fin.ext (by omega)
    rw [this]
  · have h' : 2 * u.1 + 1 = 2 * w' + 9 := h
    have := u.isLt
    omega
  · have h' : 2 * v + 9 = 2 * w := h
    omega
  · have h' : 2 * v + 9 = 2 * u'.1 + 1 := h
    have := u'.isLt
    omega
  · have h' : 2 * v + 9 = 2 * w' + 9 := h
    exact congrArg (Sum.inr ∘ Sum.inr) (by omega)

/-! ## What the program computes -/

/-- The positive image of a literal, with the tag realized as a label. -/
theorem litOf_monoLitCode (p : LitTy.denote) :
    litOf (monoLitCode.eval p) = Literal.relabel monoVar (monoLit (litOf p)) := by
  have hbranch : monoLitCode.eval p =
      if p.2 = true then embedLit.eval p else (2 * p.1 + 9, true) := rfl
  cases hp : p.2
  · rw [hbranch, if_neg (by simp [hp])]
    simp [litOf, monoLit, Literal.relabel, monoVar, compLabel, hp]
  · rw [hbranch, if_pos hp, embedLit_eval]
    simp [litOf, monoLit, Literal.relabel, monoVar, hp]

/-- The pinning clause of a literal, with the tags realized as labels. -/
theorem map_litOf_compClauseCode (p : LitTy.denote) :
    (compClauseCode.eval p).map litOf
      = (compClause ℕ (litOf p).var).map (Literal.relabel monoVar) := rfl

/-- The program's output on one clause is the mathematical layer's block for
that clause, with the tags realized by `monoVar`. -/
theorem monoClauseCode_eval_relabel (d : ClauseTy.denote) :
    (monoClauseCode.eval d).map (List.map litOf)
      = CNF.relabel monoVar ((d.map litOf).map monoLit
          :: (d.map litOf).map fun l ↦ compClause ℕ l.var) := by
  have hval : monoClauseCode.eval d
      = (d.map monoLitCode.eval) :: d.map compClauseCode.eval := rfl
  rw [hval, CNF.relabel]
  simp only [List.map_cons, List.map_map]
  refine congrArg₂ List.cons ?_ (List.map_congr_left fun p _ ↦ ?_)
  · exact List.map_congr_left fun p _ ↦ litOf_monoLitCode p
  · exact map_litOf_compClauseCode p

end MonoCode

open MonoCode in
/-- ONE-IN-THREE 3SAT → MONOTONE ONE-IN-THREE 3SAT as a program of the builder
language: the forcing block, then each clause made positive with its pinning
clauses. -/
def monoCode : Code SatTy SatTy :=
  Code.append (.const SatTy blockConst) (.comp (.listMap monoClauseCode) .listJoin)

open MonoCode

/-- A clause with one negated literal keeps its two positive variables doubled
and reads the third through the companion `2 * 2 + 9 = 13`; each of the three
literals is pinned, and the forcing block comes first. -/
example : monoCode.eval [[(0, true), (1, true), (2, false)]] =
    [[(1, true), (3, true), (5, true)], [(1, true), (3, true), (7, true)],
     [(3, true), (5, true), (7, true)],
     [(0, true), (2, true), (13, true)],
     [(0, true), (9, true), (1, true)], [(2, true), (11, true), (1, true)],
     [(4, true), (13, true), (1, true)]] := by rfl

/-! ## Adequacy -/

/-- The program builds the gadget formula, with the tags realized as labels. -/
theorem monoCode_eval_relabel (x : SatTy.denote) :
    decodeCNF (monoCode.eval x) = (monoSplit (decodeCNF x)).relabel monoVar := by
  have hleft : decodeCNF (monoCode.eval x)
      = decodeCNF blockConst
        ++ (x.map fun d ↦ (monoClauseCode.eval d).map (List.map litOf)).flatten := by
    have h : monoCode.eval x = blockConst ++ (x.map monoClauseCode.eval).flatten := rfl
    simp only [decodeCNF]
    rw [h, List.map_append, List.map_flatten, List.map_map]
    rfl
  have hright : (monoSplit (decodeCNF x)).relabel monoVar
      = (falseBlock (monoGlobal ℕ)).relabel monoVar
        ++ (x.map fun d ↦ CNF.relabel monoVar ((d.map litOf).map monoLit
            :: (d.map litOf).map fun l ↦ compClause ℕ l.var)).flatten := by
    rw [monoSplit, CNF.relabel_append]
    refine congrArg₂ (· ++ ·) rfl ?_
    rw [CNF.relabel, List.flatMap_def, List.map_flatten, List.map_map, decodeCNF,
      List.map_map]
    rfl
  have hblock : decodeCNF blockConst = (falseBlock (monoGlobal ℕ)).relabel monoVar := rfl
  rw [hleft, hright, hblock]
  refine congrArg₂ (· ++ ·) rfl (congrArg List.flatten
    (List.map_congr_left fun d _ ↦ monoClauseCode_eval_relabel d))

/-- Exactly-one satisfiability of the output tracks the source formula's, for
every input. -/
theorem monoCode_oneSat_iff (x : SatTy.denote) :
    (decodeCNF (monoCode.eval x)).OneSatisfiable ↔ (decodeCNF x).OneSatisfiable := by
  rw [monoCode_eval_relabel, CNF.oneSatisfiable_relabel monoVar_injective]
  exact (oneSatisfiable_monoSplit_iff _).symm

/-- The program's outputs are positive — junk inputs included. -/
theorem monoCode_positive (x : SatTy.denote) : (decodeCNF (monoCode.eval x)).Positive := by
  rw [monoCode_eval_relabel, CNF.positive_relabel]
  exact monoSplit_positive _

/-- The width condition transfers in both directions. -/
theorem monoCode_length_iff (x : SatTy.denote) :
    (∀ c ∈ decodeCNF (monoCode.eval x), c.length = 3) ↔ ∀ c ∈ decodeCNF x, c.length = 3 := by
  rw [monoCode_eval_relabel, CNF.forall_length_relabel (P := (· = 3))]
  exact monoSplit_length_iff _

/-- Correctness of the certificate. -/
theorem monoCode_correct (x : SatTy.denote) :
    Concrete.ONE_IN_THREE_SAT3 x ↔ Concrete.MONOTONE_ONE_IN_THREE_SAT3 (monoCode.eval x) := by
  rw [Concrete.oneInThree3Sat_iff, Concrete.monotoneOneInThree3Sat_iff,
    ← decodeSat_positive_iff, ← decodeSat_lengths_iff (P := (· = 3)),
    ← decodeSat_lengths_iff (P := (· = 3))]
  constructor
  · rintro ⟨hw, hone⟩
    exact ⟨monoCode_positive x, (monoCode_length_iff x).mpr hw,
      (monoCode_oneSat_iff x).mpr hone⟩
  · rintro ⟨-, hw, hone⟩
    exact ⟨(monoCode_length_iff x).mp hw, (monoCode_oneSat_iff x).mp hone⟩

/-- ONE-IN-THREE 3SAT → MONOTONE ONE-IN-THREE 3SAT, certified. -/
def monoCertified : CertifiedReduction Concrete.ONE_IN_THREE_SAT3
    Concrete.MONOTONE_ONE_IN_THREE_SAT3 where
  code := monoCode
  correct := monoCode_correct

example : Concrete.ONE_IN_THREE_SAT3 ⟶ᵣ Concrete.MONOTONE_ONE_IN_THREE_SAT3 :=
  monoCertified.toReduction

end Cert
end Hardness

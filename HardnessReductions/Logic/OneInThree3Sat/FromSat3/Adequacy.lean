import HardnessReductions.Cert.Bridge
import HardnessReductions.Logic.OneInThree3Sat.FromSat3
import HardnessReductions.Logic.OneInThree3Sat.FromSat3.Code

/-!
# Adequacy of the 3SAT → ONE-IN-THREE 3SAT program

The program of `Code.lean` computes the gadget of `sat3ToOneInThree3Sat`, up to
the naming of variables, and is therefore a
`CertifiedReduction Concrete.SAT3 Concrete.ONE_IN_THREE_SAT3`.

The naming is the whole of the bridge, as always. The tag space
`Option (Fin n) × Fin 4` has a bounded second dimension, so `oneVar` needs no
pairing function: doubled labels for the original variables, `2u + 1` for the
forcing block and `8i + 2u + 9` for clause `i`'s chain. Injectivity is one
`omega` per case, given that a tag is below four, and
`CNF.oneSatisfiable_relabel` then transports exactly-one satisfiability across
it while `CNF.forall_length_relabel` transports the width.

What is left is the computation that the program really does build the gadget
formula. It splits the way the formula does: a constant forcing block, then
three clauses of three literals per input clause, matched after the padding
lemma (`relabel_getD`) and its negated twin.
-/

namespace Hardness
namespace Cert

open OneCode

namespace OneCode

/-! ## Realizing the tags as labels -/

/-- The naming map: original variables are doubled, the forcing block takes the
labels `1, 3, 5, 7` and clause `i`'s chain the four labels above `8i + 8`.
Parity keeps the fresh labels off the original ones, and the block bound `u < 4`
keeps the chains off the forcing block and off each other. -/
def oneVar (n : ℕ) : ℕ ⊕ (Option (Fin n) × Fin 4) → ℕ
  | .inl v => 2 * v
  | .inr (none, u) => globalLabel u
  | .inr (some i, u) => freshLabel i u

theorem oneVar_injective (n : ℕ) : Function.Injective (oneVar n) := by
  have hlab : ∀ (i : Fin n) (u : Fin 4), oneVar n (.inr (some i, u)) = 8 * i.1 + (2 * u.1 + 9) :=
    fun _ _ ↦ rfl
  have hglob : ∀ u : Fin 4, oneVar n (.inr (none, u)) = 2 * u.1 + 1 := fun _ ↦ rfl
  rintro (v | ⟨_ | i, u⟩) (w | ⟨_ | j, u'⟩) h
  · have h' : 2 * v = 2 * w := h
    exact congrArg Sum.inl (by omega)
  · have h' : 2 * v = 2 * u'.1 + 1 := h
    omega
  · have h' : 2 * v = 8 * j.1 + (2 * u'.1 + 9) := h
    omega
  · have h' : 2 * u.1 + 1 = 2 * w := h
    omega
  · have h' : 2 * u.1 + 1 = 2 * u'.1 + 1 := h
    have : u = u' := Fin.ext (by omega)
    rw [this]
  · have h' : 2 * u.1 + 1 = 8 * j.1 + (2 * u'.1 + 9) := h
    have := u.isLt
    omega
  · have h' : 8 * i.1 + (2 * u.1 + 9) = 2 * w := h
    omega
  · have h' : 8 * i.1 + (2 * u.1 + 9) = 2 * u'.1 + 1 := h
    have := u'.isLt
    omega
  · have h' : 8 * i.1 + (2 * u.1 + 9) = 8 * j.1 + (2 * u'.1 + 9) := h
    have hu := u.isLt
    have hu' := u'.isLt
    have hij : i = j := Fin.ext (by omega)
    have huu : u = u' := Fin.ext (by omega)
    rw [hij, huu]

/-! ## What the program computes -/

/-- A chain variable's literal. -/
theorem freshLit_eval (u : ℕ) (d : ClauseTy.denote) (i : ℕ) :
    (freshLit u).eval (d, i) = [(freshLabel i u, true)] := rfl

/-- Negating a produced clause flips each of its polarities. -/
theorem negLits_eval (p : Code (.pair ClauseTy .nat) ClauseTy) (d : ClauseTy.denote)
    (i : ℕ) : (negLits p).eval (d, i) = (p.eval (d, i)).map fun q ↦ (q.1, !q.2) := rfl

/-- The three emitted clauses, in closed form. -/
theorem gadgetOf_eval (p₀ p₁ p₂ : Code (.pair ClauseTy .nat) ClauseTy)
    (d : ClauseTy.denote) (i : ℕ) :
    (gadgetOf p₀ p₁ p₂).eval (d, i) =
      [(p₀.eval (d, i)).map (fun q ↦ (q.1, !q.2))
          ++ ([(freshLabel i 0, true)] ++ [(freshLabel i 1, true)]),
        p₁.eval (d, i) ++ ([(freshLabel i 1, true)] ++ [(freshLabel i 2, true)]),
        (p₂.eval (d, i)).map (fun q ↦ (q.1, !q.2))
          ++ ([(freshLabel i 2, true)] ++ [(freshLabel i 3, true)])] := rfl

/-! ## Adequacy, clause by clause -/

/-- **The padding matches**: the mathematical layer's `List.getD` against the
global literal, realized as a label, is the program's padded literal. -/
theorem relabel_getD (n : ℕ) (d : ClauseTy.denote) (k : ℕ) :
    Literal.relabel (oneVar n)
        (((d.map litOf).map (Literal.embed (W := Option (Fin n) × Fin 4))).getD k
          (oneFalse ℕ n))
      = litOf (padOf (globalLabel 0, true) d k) := by
  by_cases hk : k < d.length
  · have hlen : k < ((d.map litOf).map
        (Literal.embed (W := Option (Fin n) × Fin 4))).length := by
      rw [List.length_map, List.length_map]
      exact hk
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_map]
    simp [Literal.relabel, Literal.embed, oneVar, litOf, padOf,
      List.getElem?_eq_getElem hk, embedLit_eval]
  · have hlen : ((d.map litOf).map
        (Literal.embed (W := Option (Fin n) × Fin 4))).length ≤ k := by
      rw [List.length_map, List.length_map]
      omega
    rw [List.getD_eq_default _ _ hlen]
    simp [Literal.relabel, oneFalse, oneVar, globalLabel, litOf, padOf,
      List.getElem?_eq_none_iff.mpr (by omega : d.length ≤ k)]

/-- The negated padded literal matches too: the naming map does not touch a
polarity (`Literal.relabel_neg`), so the negation may be taken on either
side. -/
theorem relabel_getD_neg (n : ℕ) (d : ClauseTy.denote) (k : ℕ) :
    Literal.relabel (oneVar n)
        ((((d.map litOf).map (Literal.embed (W := Option (Fin n) × Fin 4))).getD k
          (oneFalse ℕ n)).neg)
      = litOf ((padOf (globalLabel 0, true) d k).1, !(padOf (globalLabel 0, true) d k).2) := by
  rw [Literal.relabel_neg, relabel_getD]
  rfl

/-- The program's output on one indexed clause is the mathematical layer's
chain for that clause, with the tags realized by `oneVar`. Both branches are
the same nine literals; they differ only in what the padding produced. -/
theorem oneClauseCode_eval_relabel (n : ℕ) (i : Fin n) (d : ClauseTy.denote) :
    (oneClauseCode.eval (d, (i : ℕ))).map (List.map litOf)
      = (oneGadget (oneFresh ℕ i)
          (pad3 (oneFalse ℕ n) ((d.map litOf).map Literal.embed))).relabel (oneVar n) := by
  have hlen : ((d.map litOf).map
      (Literal.embed (W := Option (Fin n) × Fin 4))).length = d.length := by
    rw [List.length_map, List.length_map]
  have hbranch : oneClauseCode.eval (d, (i : ℕ)) =
      if decide (d.length ≤ 3) = true then
        (gadgetOf (padLit (globalLabel 0, true) 0) (padLit (globalLabel 0, true) 1)
          (padLit (globalLabel 0, true) 2)).eval (d, (i : ℕ))
      else (gadgetOf sLit sLit sLit).eval (d, (i : ℕ)) := rfl
  have hs : sLit.eval (d, (i : ℕ)) = [((globalLabel 0), true)] := rfl
  by_cases hd : d.length ≤ 3
  · rw [hbranch, if_pos (by simpa using hd), gadgetOf_eval, padLit_eval, padLit_eval,
      padLit_eval]
    unfold oneGadget CNF.relabel pad3
    rw [if_pos (by rw [hlen]; exact hd)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [relabel_getD_neg, relabel_getD, relabel_getD_neg]
    rfl
  · rw [hbranch, if_neg (by simpa using hd), gadgetOf_eval, hs]
    unfold oneGadget CNF.relabel pad3
    rw [if_neg (by rw [hlen]; exact hd)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl

end OneCode

/-! ## Adequacy -/

/-- The program builds the gadget formula, with the tags realized as labels:
the constant forcing block, then the chains clause by clause. -/
theorem oneCode_eval_relabel (x : SatTy.denote) :
    decodeCNF (oneCode.eval x)
      = (oneSplit (decodeCNF x)).relabel (oneVar (decodeCNF x).length) := by
  have hlen : (decodeCNF x).length = x.length := List.length_map ..
  have hleft : decodeCNF (oneCode.eval x)
      = decodeCNF blockConst
        ++ (x.zipIdx.map fun q ↦ (oneClauseCode.eval q).map (List.map litOf)).flatten := by
    have h : oneCode.eval x
        = blockConst ++ (x.zipIdx.map fun q ↦ oneClauseCode.eval q).flatten := rfl
    simp only [decodeCNF]
    rw [h, List.map_append, List.map_flatten, List.map_map]
    rfl
  have hright : (oneSplit (decodeCNF x)).relabel (oneVar (decodeCNF x).length)
      = (falseBlock (oneGlobal ℕ (decodeCNF x).length)).relabel (oneVar (decodeCNF x).length)
        ++ ((List.finRange (decodeCNF x).length).map fun i ↦
          (oneGadget (oneFresh ℕ i) (oneTriple (decodeCNF x) i)).relabel
            (oneVar (decodeCNF x).length)).flatten := by
    rw [oneSplit, CNF.relabel_append]
    refine congrArg₂ (· ++ ·) rfl ?_
    rw [CNF.relabel, List.flatMap_def, List.map_flatten, List.map_map]
    rfl
  have hblock : decodeCNF blockConst
      = (falseBlock (oneGlobal ℕ (decodeCNF x).length)).relabel
          (oneVar (decodeCNF x).length) := rfl
  rw [hleft, hright, hblock]
  refine congrArg₂ (· ++ ·) rfl
    (congrArg List.flatten (List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_))
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_finRange]
  have hk : k < x.length := by simpa using hk1
  have hphi : (decodeCNF x)[k]'(by omega) = x[k].map litOf :=
    List.getElem_map (List.map litOf)
  simp only [Fin.val_cast, Nat.zero_add, oneTriple]
  rw [hphi]
  exact oneClauseCode_eval_relabel _ ⟨k, by omega⟩ x[k]

/-- Exactly-one satisfiability of the output tracks the source problem — junk
inputs included, the width condition being reflected by the gadget rather than
assumed. -/
theorem oneCode_oneSat_iff (x : SatTy.denote) :
    (decodeCNF (oneCode.eval x)).OneSatisfiable
      ↔ (∀ c ∈ decodeCNF x, c.length ≤ 3) ∧ (decodeCNF x).Satisfiable := by
  rw [oneCode_eval_relabel, CNF.oneSatisfiable_relabel (oneVar_injective _)]
  exact (oneSatisfiable_oneSplit_iff _).symm

/-- The program's outputs have clauses of exactly three literals — junk inputs
included. -/
theorem oneCode_width (x : SatTy.denote) :
    ∀ c ∈ decodeCNF (oneCode.eval x), c.length = 3 := by
  rw [oneCode_eval_relabel]
  exact CNF.forall_length_relabel (P := (· = 3)).mpr (oneSplit_width _)

/-- Correctness of the certificate: the program is a 3SAT → ONE-IN-THREE 3SAT
reduction on concrete instances. -/
theorem oneCode_correct (x : SatTy.denote) :
    Concrete.SAT3 x ↔ Concrete.ONE_IN_THREE_SAT3 (oneCode.eval x) := by
  rw [Concrete.sat3_iff, Concrete.oneInThree3Sat_iff,
    ← decodeSat_lengths_iff (P := (· = 3)), ← decodeSat_width_iff]
  exact ⟨fun hx ↦ ⟨oneCode_width x, (oneCode_oneSat_iff x).mpr hx⟩,
    fun hy ↦ (oneCode_oneSat_iff x).mp hy.2⟩

/-- 3SAT → ONE-IN-THREE 3SAT, certified. -/
def oneCertified : CertifiedReduction Concrete.SAT3 Concrete.ONE_IN_THREE_SAT3 where
  code := oneCode
  correct := oneCode_correct

example : Concrete.SAT3 ⟶ᵣ Concrete.ONE_IN_THREE_SAT3 := oneCertified.toReduction

end Cert
end Hardness

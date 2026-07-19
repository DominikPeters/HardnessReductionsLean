import HardnessReductions.Cert.Bridge
import HardnessReductions.Logic.Nae3Sat.FromSat3
import HardnessReductions.Logic.Nae3Sat.FromSat3.Code

/-!
# Adequacy of the 3SAT → NAE3SAT program

The program of `Code.lean` computes the gadget of `sat3ToNae3Sat`, up to the
naming of variables, and is therefore a
`CertifiedReduction Concrete.SAT3 Concrete.NAE_SAT3`.

The naming is the whole of the bridge, as always, and it is unusually cheap
here: the tag space `Option (Fin n)` is one-dimensional, so `naeVar` needs no
pairing function — doubling the original labels, `1` for the global variable
and `2 * i + 3` for clause `i`'s. Injectivity is one `omega` per case, and
`CNF.naeSatisfiable_relabel` then transports not-all-equal satisfiability
across it while `CNF.forall_length_relabel` transports the width.

What is left is the computation that the program really does build the gadget
formula. Both sides are two clauses of three literals per input clause, so
after the padding lemma (`relabel_getD`, matching the language's `getD` against
`List.getD`) the clause-by-clause identity is a matter of laying the six
literals side by side.
-/

namespace Hardness
namespace Cert

open Nae3Code

namespace Nae3Code

/-! ## Realizing the tags as labels -/

/-- The naming map: original variables are doubled, the global variable is `1`,
and clause `i`'s fresh variable is `2 * i + 3`. Parity keeps the fresh labels
off the original ones and size keeps the global one off the clause ones — no
pairing function, the tag space having only one dimension. -/
def naeVar (n : ℕ) : ℕ ⊕ Option (Fin n) → ℕ
  | .inl v => 2 * v
  | .inr none => 1
  | .inr (some i) => 2 * (i : ℕ) + 3

theorem naeVar_injective (n : ℕ) : Function.Injective (naeVar n) := by
  rintro (v | (_ | i)) (w | (_ | j)) h
  · have h' : 2 * v = 2 * w := h
    exact congrArg Sum.inl (by omega)
  · have h' : 2 * v = 1 := h
    omega
  · have h' : 2 * v = 2 * (j : ℕ) + 3 := h
    omega
  · have h' : 1 = 2 * w := h
    omega
  · rfl
  · have h' : 1 = 2 * (j : ℕ) + 3 := h
    omega
  · have h' : 2 * (i : ℕ) + 3 = 2 * w := h
    omega
  · have h' : 2 * (i : ℕ) + 3 = 1 := h
    omega
  · have h' : 2 * (i : ℕ) + 3 = 2 * (j : ℕ) + 3 := h
    exact congrArg (Sum.inr ∘ some) (Fin.ext (by omega))

/-! ## What the program computes -/

/-- The padded literal the program produces at position `k`: the doubled
literal there, or the global variable's literal when the clause is shorter. -/
def padOf (d : ClauseTy.denote) (k : ℕ) : LitTy.denote :=
  (d[k]?.map embedLit.eval).getD (1, true)

/-- **The padding is the language's `getD`**: appending the default to the
one-element list `nthLit` returns and reading position `0` of the result. -/
theorem padLit_eval (k : ℕ) (d : ClauseTy.denote) (i : ℕ) :
    (padLit k).eval (d, i) = [padOf d k] := by
  have h : (padLit k).eval (d, i)
      = Code.listNth.eval (nthLit.eval (d, k) ++ [((1 : ℕ), true)], 0) := rfl
  by_cases hk : k < d.length
  · rw [h, nthLit_eval hk, listNth_eval (by simp)]
    simp [padOf, List.getElem?_eq_getElem hk]
  · have hnone : d[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [h, nthLit_eval_of_le (by omega), listNth_eval (by simp)]
    simp [padOf, hnone]

/-- The fresh variable's literal. -/
theorem aLit_eval (b : Bool) (d : ClauseTy.denote) (i : ℕ) :
    (aLit b).eval (d, i) = [(2 * i + 3, b)] := rfl

/-- The two emitted clauses, in closed form. -/
theorem gadgetOf_eval (p₀ p₁ p₂ : Code (.pair ClauseTy .nat) ClauseTy)
    (d : ClauseTy.denote) (i : ℕ) :
    (gadgetOf p₀ p₁ p₂).eval (d, i) =
      [p₀.eval (d, i) ++ (p₁.eval (d, i) ++ [(2 * i + 3, true)]),
        [(2 * i + 3, false)] ++ (p₂.eval (d, i) ++ [(1, true)])] := rfl

/-! ## Adequacy, clause by clause -/

/-- **The padding matches**: the mathematical layer's `List.getD` against the
global literal, realized as a label, is the program's padded literal. -/
theorem relabel_getD (n : ℕ) (d : ClauseTy.denote) (k : ℕ) :
    Literal.relabel (naeVar n)
        (((d.map litOf).map (Literal.embed (W := Option (Fin n)))).getD k
          (naeFalse ℕ n))
      = litOf (padOf d k) := by
  by_cases hk : k < d.length
  · have hlen : k < ((d.map litOf).map
        (Literal.embed (W := Option (Fin n)))).length := by
      rw [List.length_map, List.length_map]
      exact hk
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_map]
    simp [Literal.relabel, Literal.embed, naeVar, litOf, padOf,
      List.getElem?_eq_getElem hk, embedLit_eval]
  · have hlen : ((d.map litOf).map
        (Literal.embed (W := Option (Fin n)))).length ≤ k := by
      rw [List.length_map, List.length_map]
      omega
    rw [List.getD_eq_default _ _ hlen]
    simp [Literal.relabel, naeFalse, naeVar, litOf, padOf,
      List.getElem?_eq_none_iff.mpr (by omega : d.length ≤ k)]

/-- The program's output on one indexed clause is the mathematical layer's
gadget for that clause, with the tags realized by `naeVar`. Both branches are
the same six literals; they differ only in what the padding produced. -/
theorem naeClauseCode_eval_relabel (n : ℕ) (i : Fin n) (d : ClauseTy.denote) :
    (naeClauseCode.eval (d, (i : ℕ))).map (List.map litOf)
      = (naeGadget (Sum.inr none) (Sum.inr (some i))
          (pad3 (naeFalse ℕ n) ((d.map litOf).map Literal.embed))).relabel
            (naeVar n) := by
  have hlen : ((d.map litOf).map
      (Literal.embed (W := Option (Fin n)))).length = d.length := by
    rw [List.length_map, List.length_map]
  have hbranch : naeClauseCode.eval (d, (i : ℕ)) =
      if decide (d.length ≤ 3) = true then
        (gadgetOf (padLit 0) (padLit 1) (padLit 2)).eval (d, (i : ℕ))
      else (gadgetOf sLit sLit sLit).eval (d, (i : ℕ)) := rfl
  have hs : sLit.eval (d, (i : ℕ)) = [((1 : ℕ), true)] := rfl
  by_cases hd : d.length ≤ 3
  · rw [hbranch, if_pos (by simpa using hd), gadgetOf_eval, padLit_eval,
      padLit_eval, padLit_eval]
    unfold naeGadget CNF.relabel pad3
    rw [if_pos (by rw [hlen]; exact hd)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [relabel_getD, relabel_getD, relabel_getD]
    rfl
  · rw [hbranch, if_neg (by simpa using hd), gadgetOf_eval, hs]
    unfold naeGadget CNF.relabel pad3
    rw [if_neg (by rw [hlen]; exact hd)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl

end Nae3Code

/-! ## Adequacy -/

/-- The program builds the gadget formula, with the tags realized as labels. -/
theorem naeCode_eval_relabel (x : SatTy.denote) :
    decodeCNF (naeCode.eval x)
      = (naeSplit (decodeCNF x)).relabel (naeVar (decodeCNF x).length) := by
  have hlen : (decodeCNF x).length = x.length := List.length_map ..
  have hleft : decodeCNF (naeCode.eval x)
      = (x.zipIdx.map fun q ↦ (naeClauseCode.eval q).map (List.map litOf)).flatten := by
    have h : naeCode.eval x
        = (x.zipIdx.map fun q ↦ naeClauseCode.eval q).flatten := rfl
    simp only [decodeCNF]
    rw [h, List.map_flatten, List.map_map]
    rfl
  have hright : (naeSplit (decodeCNF x)).relabel (naeVar (decodeCNF x).length)
      = ((List.finRange (decodeCNF x).length).map fun i ↦
          (naeGadget (Sum.inr none) (Sum.inr (some i))
            (naeTriple (decodeCNF x) i)).relabel
              (naeVar (decodeCNF x).length)).flatten := by
    rw [naeSplit, CNF.relabel, List.flatMap_def, List.map_flatten, List.map_map]
    rfl
  rw [hleft, hright]
  refine congrArg List.flatten (List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_)
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_finRange]
  have hk : k < x.length := by simpa using hk1
  have hphi : (decodeCNF x)[k]'(by omega) = x[k].map litOf :=
    List.getElem_map (List.map litOf)
  simp only [Fin.val_cast, Nat.zero_add, naeTriple]
  rw [hphi]
  exact naeClauseCode_eval_relabel _ ⟨k, by omega⟩ x[k]

/-- Not-all-equal satisfiability of the output tracks the source problem —
junk inputs included, the width condition being reflected by the gadget rather
than assumed. -/
theorem naeCode_naeSat_iff (x : SatTy.denote) :
    (decodeCNF (naeCode.eval x)).NaeSatisfiable
      ↔ (∀ c ∈ decodeCNF x, c.length ≤ 3) ∧ (decodeCNF x).Satisfiable := by
  rw [naeCode_eval_relabel, CNF.naeSatisfiable_relabel (naeVar_injective _)]
  exact (naeSatisfiable_naeSplit_iff _).symm

/-- The program's outputs have clauses of exactly three literals — junk inputs
included. -/
theorem naeCode_width (x : SatTy.denote) :
    ∀ c ∈ decodeCNF (naeCode.eval x), c.length = 3 := by
  rw [naeCode_eval_relabel]
  exact CNF.forall_length_relabel (P := (· = 3)).mpr (naeSplit_width _)

/-- Correctness of the certificate: the program is a 3SAT → NAE3SAT reduction
on concrete instances. -/
theorem naeCode_correct (x : SatTy.denote) :
    Concrete.SAT3 x ↔ Concrete.NAE_SAT3 (naeCode.eval x) := by
  rw [Concrete.sat3_iff, Concrete.nae3Sat_iff, ← decodeSat_lengths_iff (P := (· = 3)),
    ← decodeSat_width_iff]
  exact ⟨fun hx ↦ ⟨naeCode_width x, (naeCode_naeSat_iff x).mpr hx⟩,
    fun hy ↦ (naeCode_naeSat_iff x).mp hy.2⟩

/-- 3SAT → NAE3SAT, certified. -/
def naeCertified : CertifiedReduction Concrete.SAT3 Concrete.NAE_SAT3 where
  code := naeCode
  correct := naeCode_correct

example : Concrete.SAT3 ⟶ᵣ Concrete.NAE_SAT3 := naeCertified.toReduction

end Cert
end Hardness

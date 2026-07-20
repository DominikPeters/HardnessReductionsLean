import HardnessReductions.Logic.MaxSat.FromSat3
import HardnessReductions.Logic.MaxSat.FromSat3.Code

/-!
# Adequacy of the 3SAT → MAX 2SAT program

The program of `Code.lean` computes the construction of `FromSat3.lean`, up to
the naming of variables — the shape every gadget certificate in this library
takes.

The naming is the whole of the bridge, and here it is as cheap as it ever gets:
the output is a formula rather than a combinatorial structure, so there are no
positions to number and no bijection to establish. `maxName` doubles the source
labels and gives clause `i`'s fresh variable the odd label `2 * ⟨i, 0⟩ + 1`, and
`maxName_injective` is a parity argument.

## Matching as a map image

`decodeCNF_formulaCode` states the match in the form the library prefers: the
decoded output *is* the mathematical formula relabeled, with no disjunction over
clause families to bookkeep. It follows block by block from `blockCode_eval`,
because both layers iterate the same list — the program over `x.zipIdx`, the
mathematical layer over `List.finRange`.

The two branches of a slot meet in one statement rather than two. `slotClause`
appends the fresh literal as a default before reading position zero, and
`slotLit?` is an `Option`; `slotClause_eval` proves both sides agree in both
branches at once, by case-splitting on whether the slot's position is inside the
clause — the same split, made once.

## What the counting predicate costs here

Nothing extra. The transfer is `CNF.maxSatAtLeast_relabel_of_injOn`, which was
proved in `Logic/MaxSat.lean` for exactly this use; the count is invariant under
relabeling because a relabeled formula is a `map` of the clause list, so the
clauses correspond one for one.
-/

namespace Hardness
namespace Cert

open MaxSatCode

namespace MaxSatCode

/-! ## The naming -/

/-- The naming map: original variables are doubled, the fresh variable of clause
`i` gets the odd label `2 * ⟨i, 0⟩ + 1` (the shared scheme of
`Sat/Encoding.lean`). -/
def maxName (x : SatTy.denote) : MaxVar (decodeCNF x) → ℕ
  | .inl v => 2 * v
  | .inr i => oddLabel (i : ℕ) 0

/-- The naming separates the two families by parity, and distinct clauses by
`Nat.pair`. -/
theorem maxName_injective (x : SatTy.denote) : Function.Injective (maxName x) := by
  rintro (v | i) (w | i') h
  · have h' : 2 * v = 2 * w := h
    exact congrArg Sum.inl (by omega)
  · have h' : 2 * v = 2 * Nat.pair (i' : ℕ) 0 + 1 := h
    omega
  · have h' : 2 * Nat.pair (i : ℕ) 0 + 1 = 2 * w := h
    omega
  · have h' : 2 * Nat.pair (i : ℕ) 0 + 1 = 2 * Nat.pair (i' : ℕ) 0 + 1 := h
    have hp : Nat.pair (i : ℕ) 0 = Nat.pair (i' : ℕ) 0 := by omega
    exact congrArg Sum.inr (Fin.ext (Nat.pair_eq_pair.mp hp).1)

/-! ## One clause of the gadget -/

/-- The fresh literal, on both sides. -/
theorem dClause_eval (x : SatTy.denote) {k : ℕ} (hk : k < (decodeCNF x).length)
    (hkx : k < x.length) :
    (dClause.eval (x[k]'hkx, k)).map litOf
      = [(dLit (decodeCNF x) ⟨k, hk⟩).relabel (maxName x)] := by
  have h : dClause.eval (x[k]'hkx, k) = [(oddVar.eval (k, 0), true)] := rfl
  rw [h, oddVar_eval]
  rfl

/-- **A slot's literal, in both branches at once**: the literal the slot reads
when its position is inside the clause, and the clause's fresh literal when it
is not — which is exactly what `slotLitE` is defined to be. -/
theorem slotClause_eval (x : SatTy.denote) {k : ℕ} (hk : k < (decodeCNF x).length)
    {t : ℕ} (ht : t < 3) (hkx : k < x.length) :
    ((slotClause t).eval (x[k]'hkx, k)).map litOf
      = [(slotLitE (decodeCNF x)
          ((⟨k, hk⟩ : Fin (decodeCNF x).length), ⟨t, ht⟩)).relabel (maxName x)] := by
  set s : Slot (decodeCNF x) 3 := ((⟨k, hk⟩ : Fin (decodeCNF x).length), ⟨t, ht⟩) with hs
  have hd : dClause.eval (x[k]'hkx, k) = [(oddVar.eval (k, 0), true)] := rfl
  have hread : (readLitE t).eval (x[k]'hkx, k)
      = nthLit.eval (x[k]'hkx, slotPos (decodeCNF x) s) := by
    have h : (readLitE t).eval (x[k]'hkx, k)
        = nthLit.eval (x[k]'hkx, (readPos t).eval (x[k]'hkx, k)) := rfl
    rw [h, readPos_eval x hk ht hkx]
  have hnth : (slotClause t).eval (x[k]'hkx, k)
      = Code.listNth.eval ((readLitE t).eval (x[k]'hkx, k)
          ++ dClause.eval (x[k]'hkx, k), 0) := rfl
  have hlit := slotLit?_eq_getElem? x hk ht hkx
  by_cases hin : slotPos (decodeCNF x) s < (x[k]'hkx).length
  · -- the slot reads a literal of the clause
    have hsome : slotLit? (decodeCNF x) s
        = some (litOf ((x[k]'hkx)[slotPos (decodeCNF x) s]'hin)) := by
      rw [hlit, List.getElem?_eq_getElem hin]
      rfl
    rw [hnth, hread, nthLit_eval hin, hd]
    rw [show ([embedLit.eval ((x[k]'hkx)[slotPos (decodeCNF x) s]'hin)]
        ++ [(oddVar.eval (k, 0), true)])
        = embedLit.eval ((x[k]'hkx)[slotPos (decodeCNF x) s]'hin)
          :: [(oddVar.eval (k, 0), true)] from rfl]
    rw [listNth_eval (by simp)]
    simp only [List.getElem_cons_zero, List.map_cons, List.map_nil]
    rw [slotLitE, hsome]
    rfl
  · -- the slot reads nothing, and the default is the fresh literal
    have hnone : slotLit? (decodeCNF x) s = none := by
      rw [hlit, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hin)]
      rfl
    rw [hnth, hread, nthLit_eval_of_le (Nat.le_of_not_lt hin), hd, List.nil_append,
      listNth_eval (by simp)]
    simp only [List.getElem_cons_zero, List.map_cons, List.map_nil]
    rw [slotLitE, hnone, oddVar_eval]
    rfl

/-- Negating a clause of the program is negating its literals. -/
theorem map_litOf_negClause {σ : Ty} (c : Code σ ClauseTy) (e : σ.denote) :
    ((negClause c).eval e).map litOf = ((c.eval e).map litOf).map Literal.neg := by
  have h : (negClause c).eval e = (c.eval e).map negLit.eval := rfl
  rw [h, List.map_map, List.map_map]
  rfl

/-! ## The block -/

/-- Relabeling the gadget is the gadget of the relabeled literals — the ten
clauses being built from the four by operations that commute with relabeling. -/
theorem relabel_gadgetClauses {V W : Type*} (g : V → W) (a b c d : Literal V) :
    (gadgetClauses a b c d).relabel g
      = gadgetClauses (a.relabel g) (b.relabel g) (c.relabel g) (d.relabel g) := rfl

/-- **The block matches**: the ten clauses the program emits for one enumerated
source clause are the ten clauses of the mathematical layer, relabeled. -/
theorem blockCode_eval (x : SatTy.denote) {k : ℕ} (hk : k < (decodeCNF x).length)
    (hkx : k < x.length) :
    (blockCode.eval (x[k]'hkx, k)).map (List.map litOf)
      = (blockOf (decodeCNF x) ⟨k, hk⟩).relabel (maxName x) := by
  -- stated at the `Fin 3` numerals, which is the form `blockOf` produces
  have h0 : ((slotClause 0).eval (x[k]'hkx, k)).map litOf
      = [(slotLitE (decodeCNF x) ((⟨k, hk⟩ : Fin (decodeCNF x).length), 0)).relabel
          (maxName x)] := slotClause_eval x hk (by omega) hkx
  have h1 : ((slotClause 1).eval (x[k]'hkx, k)).map litOf
      = [(slotLitE (decodeCNF x) ((⟨k, hk⟩ : Fin (decodeCNF x).length), 1)).relabel
          (maxName x)] := slotClause_eval x hk (by omega) hkx
  have h2 : ((slotClause 2).eval (x[k]'hkx, k)).map litOf
      = [(slotLitE (decodeCNF x) ((⟨k, hk⟩ : Fin (decodeCNF x).length), 2)).relabel
          (maxName x)] := slotClause_eval x hk (by omega) hkx
  have hd := dClause_eval x hk hkx
  rw [blockOf, relabel_gadgetClauses]
  have hb : blockCode.eval (x[k]'hkx, k) =
      [(slotClause 0).eval (x[k]'hkx, k), (slotClause 1).eval (x[k]'hkx, k),
        (slotClause 2).eval (x[k]'hkx, k), dClause.eval (x[k]'hkx, k),
        (negClause (slotClause 0)).eval (x[k]'hkx, k)
          ++ (negClause (slotClause 1)).eval (x[k]'hkx, k),
        (negClause (slotClause 0)).eval (x[k]'hkx, k)
          ++ (negClause (slotClause 2)).eval (x[k]'hkx, k),
        (negClause (slotClause 1)).eval (x[k]'hkx, k)
          ++ (negClause (slotClause 2)).eval (x[k]'hkx, k),
        (slotClause 0).eval (x[k]'hkx, k) ++ (negClause dClause).eval (x[k]'hkx, k),
        (slotClause 1).eval (x[k]'hkx, k) ++ (negClause dClause).eval (x[k]'hkx, k),
        (slotClause 2).eval (x[k]'hkx, k) ++ (negClause dClause).eval (x[k]'hkx, k)] := rfl
  have n0 : ((negClause (slotClause 0)).eval (x[k]'hkx, k)).map litOf
      = [((slotLitE (decodeCNF x) ((⟨k, hk⟩ : Fin (decodeCNF x).length),
          0)).relabel (maxName x)).neg] := by
    rw [map_litOf_negClause, h0]; rfl
  have n1 : ((negClause (slotClause 1)).eval (x[k]'hkx, k)).map litOf
      = [((slotLitE (decodeCNF x) ((⟨k, hk⟩ : Fin (decodeCNF x).length),
          1)).relabel (maxName x)).neg] := by
    rw [map_litOf_negClause, h1]; rfl
  have n2 : ((negClause (slotClause 2)).eval (x[k]'hkx, k)).map litOf
      = [((slotLitE (decodeCNF x) ((⟨k, hk⟩ : Fin (decodeCNF x).length),
          2)).relabel (maxName x)).neg] := by
    rw [map_litOf_negClause, h2]; rfl
  have nd : ((negClause dClause).eval (x[k]'hkx, k)).map litOf
      = [((dLit (decodeCNF x) ⟨k, hk⟩).relabel (maxName x)).neg] := by
    rw [map_litOf_negClause, hd]; rfl
  rw [hb]
  simp only [List.map_cons, List.map_nil, List.map_append, h0, h1, h2, hd,
    n0, n1, n2, nd, List.cons_append, List.nil_append, gadgetClauses]

/-! ## The whole output -/

/-- **The decoded output is the constructed formula, relabeled.** Both layers
iterate the same list — the program over `x.zipIdx`, the mathematical layer over
`List.finRange` — so the match is block by block. -/
theorem decodeCNF_formulaCode (x : SatTy.denote) :
    decodeCNF (formulaCode.eval x) = (maxSatFormula (decodeCNF x)).relabel (maxName x) := by
  have hL : decodeCNF (formulaCode.eval x)
      = (x.zipIdx.map fun q ↦ (blockCode.eval q).map (List.map litOf)).flatten := by
    have h : formulaCode.eval x = (x.zipIdx.map fun q ↦ blockCode.eval q).flatten := rfl
    rw [decodeCNF, h, List.map_flatten, List.map_map]
    rfl
  have hR : (maxSatFormula (decodeCNF x)).relabel (maxName x)
      = ((List.finRange (decodeCNF x).length).map fun i ↦
          (blockOf (decodeCNF x) i).relabel (maxName x)).flatten := by
    rw [maxSatFormula, CNF.relabel, List.flatMap_def, List.map_flatten, List.map_map]
    rfl
  rw [hL, hR]
  refine congrArg List.flatten
    (List.ext_getElem (by simp [length_decodeCNF]) fun k h1 h2 ↦ ?_)
  have hkx : k < x.length := by simpa using h1
  have hk : k < (decodeCNF x).length := by rw [length_decodeCNF]; exact hkx
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_finRange]
  rw [show (x[k]'hkx, 0 + k) = (x[k]'hkx, k) by rw [Nat.zero_add]]
  exact blockCode_eval x hk hkx

/-- The output is a 2CNF, as the target problem's restriction demands. -/
theorem width_formulaCode (x : SatTy.denote) :
    ∀ c ∈ formulaCode.eval x, c.length ≤ 2 := by
  rw [← decodeSat_width_iff, decodeCNF_formulaCode]
  exact CNF.width_relabel (length_le_two_of_mem_maxSatFormula (decodeCNF x))

/-- The threshold: seven per source clause, raised by one on the inputs the
slots do not cover. -/
theorem thresholdCode_eval (x : SatTy.denote) :
    thresholdCode.eval x = maxSatThreshold (decodeCNF x) := by
  have h : thresholdCode.eval x =
      if (widthsOkTest 3).eval x = true then 7 * x.length else 7 * x.length + 1 := rfl
  by_cases hw : WidthsOk (decodeCNF x) 3
  · rw [h, if_pos ((widthsOkTest_eval 3 x).mpr hw), maxSatThreshold, if_pos hw, length_decodeCNF]
  · rw [h, if_neg (fun hc ↦ hw ((widthsOkTest_eval 3 x).mp hc)), maxSatThreshold, if_neg hw,
      length_decodeCNF]

end MaxSatCode

/-- **3SAT → MAX 2SAT, certified.** -/
def sat3ToMaxSat2Certified : CertifiedReduction Concrete.SAT3 Concrete.MAX_2SAT where
  code := sat3ToMaxSat2Code
  correct x := by
    rw [Concrete.sat3_iff, Concrete.maxSat2_iff]
    have hf : (sat3ToMaxSat2Code.eval x).1 = formulaCode.eval x := rfl
    have hk : (sat3ToMaxSat2Code.eval x).2 = thresholdCode.eval x := rfl
    rw [hf, hk, thresholdCode_eval, decodeCNF_formulaCode,
      CNF.maxSatAtLeast_relabel_of_injOn (maxName_injective x).injOn,
      maxSatAtLeast_maxSatFormula_iff, decodeSat_width_iff]
    exact (and_iff_right (width_formulaCode x)).symm

end Cert
end Hardness

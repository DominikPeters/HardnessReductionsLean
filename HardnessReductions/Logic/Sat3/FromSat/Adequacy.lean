import HardnessReductions.Cert.Bridge
import HardnessReductions.Logic.Sat3.FromSat
import HardnessReductions.Logic.Sat3.FromSat.Code

/-!
# Adequacy of the SAT → 3SAT program

The program of `Code.lean` computes the clause splitting of `satTo3Sat`, up to
the naming of variables, and is therefore a
`CertifiedReduction Concrete.SAT Concrete.SAT3`.

"Up to the naming of variables" is the whole content of the bridge here. The
mathematical layer splits a formula over `V` into a formula over
`V ⊕ (Fin φ.length × ℕ)`, tagging each chain variable with the clause it
belongs to; a concrete instance carries `ℕ` labels only. `splitVar` is the
realization of those tags as numbers — doubling the original labels and
sending the tag `(i, k)` to the odd number `2 * ⟨i, k⟩ + 1` — and it is
injective, so `CNF.satisfiable_relabel` transports satisfiability across it
and `CNF.width_relabel` transports the width bound. What is left is the
computation that the program really does build the split formula: the closed
form `splitClause_eq` matched against the program's enumeration, position by
position.
-/

namespace Hardness
namespace Cert

open Split3Code

namespace Split3Code

/-! ## Realizing the tags as labels -/

/-- The concrete label of the chain variable tagged `(i, k)`. -/
def chainLabel (i k : ℕ) : ℕ := 2 * Nat.pair i k + 1

/-- The naming map: original variables are doubled, chain variables get odd
labels. Parity keeps the two families apart and `Nat.pair` keeps distinct tags
apart, which is all that is asked of it. -/
def splitVar (n : ℕ) : ℕ ⊕ (Fin n × ℕ) → ℕ
  | .inl v => 2 * v
  | .inr q => chainLabel (q.1 : ℕ) q.2

theorem splitVar_injective (n : ℕ) : Function.Injective (splitVar n) := by
  rintro (v | ⟨i, k⟩) (w | ⟨i', k'⟩) h
  · have h' : 2 * v = 2 * w := h
    exact congrArg Sum.inl (by omega)
  · have h' : 2 * v = 2 * Nat.pair (i' : ℕ) k' + 1 := h
    omega
  · have h' : 2 * Nat.pair (i : ℕ) k + 1 = 2 * w := h
    omega
  · have h' : 2 * Nat.pair (i : ℕ) k + 1 = 2 * Nat.pair (i' : ℕ) k' + 1 := h
    obtain ⟨h1, h2⟩ :=
      Nat.pair_eq_pair.mp (show Nat.pair (i : ℕ) k = Nat.pair (i' : ℕ) k' by omega)
    exact congrArg Sum.inr (Prod.ext (Fin.ext h1) h2)

/-! ## What the program computes -/

theorem embedLit_eval (p : LitTy.denote) : embedLit.eval p = (2 * p.1, p.2) := rfl

theorem chainVar_eval (i k : ℕ) : chainVar.eval (i, k) = chainLabel i k := by
  have h : chainVar.eval (i, k) = 2 * Code.natPair.eval (i, k) + 1 := rfl
  rw [h, natPair_eval]
  rfl

/-- Reading the literal at a position: the enumeration filtered down to that
position, which `filter_zipIdx_eq_singleton` identifies. -/
theorem nthLit_eval {d : ClauseTy.denote} {k : ℕ} (h : k < d.length) :
    nthLit.eval (d, k) = [embedLit.eval d[k]] := by
  have h1 : nthLit.eval (d, k) =
      ((d.zipIdx.map fun q ↦ if decide (q.2 = k) = true then [q] else []).flatten).map
        fun q ↦ embedLit.eval q.1 := rfl
  rw [h1, flatten_map_ite_eq_filter, filter_zipIdx_eq_singleton h, List.map_cons, List.map_nil]

theorem splitEnv_eval (d : ClauseTy.denote) (i : ℕ) :
    splitEnv.eval (d, i) =
      ((i, d.length), (nthLit.eval (d, 0), nthLit.eval (d, d.length - 1))) := rfl

/-- The clause emitted at one position, in closed form. -/
theorem posClause_eval (e : SplitEnvTy.denote) (q : LitTy.denote × ℕ) :
    posClause.eval (e, q) =
      if decide (1 ≤ q.2 ∧ q.2 + 2 ≤ e.1.2) = true then
        [(if q.2 = 1 then e.2.1 else [(chainLabel e.1.1 (q.2 - 1), false)]) ++
          (embedLit.eval q.1 ::
            (if q.2 + 2 = e.1.2 then e.2.2 else [(chainLabel e.1.1 q.2, true)]))]
      else [] := by
  have hp : posClause.eval (e, q) =
      if (decide (1 ≤ q.2) && decide (q.2 + 2 ≤ e.1.2)) = true then
        [(if decide (q.2 = 1) = true then e.2.1
          else [(chainVar.eval (e.1.1, q.2 - 1), false)]) ++
          (embedLit.eval q.1 ::
            (if decide (q.2 + 2 = e.1.2) = true then e.2.2
             else [(chainVar.eval (e.1.1, q.2), true)]))]
      else [] := rfl
  rw [hp, chainVar_eval e.1.1 (q.2 - 1), chainVar_eval e.1.1 q.2]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- The program on a clause that is already narrow: it is kept, relabelled. -/
theorem splitClauseCode_eval_narrow (i : ℕ) {d : ClauseTy.denote} (h : d.length ≤ 2) :
    splitClauseCode.eval (d, i) = [d.map embedLit.eval] := by
  have hb : splitClauseCode.eval (d, i) =
      if decide (d.length ≤ 2) = true then [d.map embedLit.eval]
      else (d.zipIdx.map fun q ↦ posClause.eval (splitEnv.eval (d, i), q)).flatten := rfl
  rw [hb, if_pos (by simpa using h)]

/-- The program on a wide clause: exactly the shape of `splitClause_eq`, with
the tags already realized as labels. -/
theorem splitClauseCode_eval_wide (i : ℕ) {d : ClauseTy.denote} {a z : LitTy.denote}
    (h : 3 ≤ d.length) (ha : d.head? = some a) (hz : d.getLast? = some z) :
    splitClauseCode.eval (d, i) =
      (d.zipIdx.filter fun q ↦ decide (1 ≤ q.2 ∧ q.2 + 2 ≤ d.length)).map fun q ↦
        (if q.2 = 1 then [embedLit.eval a] else [(chainLabel i (q.2 - 1), false)]) ++
          (embedLit.eval q.1 ::
            (if q.2 + 2 = d.length then [embedLit.eval z]
             else [(chainLabel i q.2, true)])) := by
  have hb : splitClauseCode.eval (d, i) =
      if decide (d.length ≤ 2) = true then [d.map embedLit.eval]
      else (d.zipIdx.map fun q ↦ posClause.eval (splitEnv.eval (d, i), q)).flatten := rfl
  have ha' : a = d[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    exact (Option.some_inj.mp ha).symm
  have hz' : z = d[d.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
    exact (Option.some_inj.mp hz).symm
  have hfun : ∀ q : LitTy.denote × ℕ, posClause.eval (splitEnv.eval (d, i), q) =
      if decide (1 ≤ q.2 ∧ q.2 + 2 ≤ d.length) = true then
        [(if q.2 = 1 then [embedLit.eval a] else [(chainLabel i (q.2 - 1), false)]) ++
          (embedLit.eval q.1 ::
            (if q.2 + 2 = d.length then [embedLit.eval z]
             else [(chainLabel i q.2, true)]))]
      else [] := by
    intro q
    rw [posClause_eval, splitEnv_eval, nthLit_eval (show 0 < d.length by omega),
      nthLit_eval (show d.length - 1 < d.length by omega), ha', hz']
  rw [hb, if_neg (by simp; omega)]
  simp only [hfun]
  rw [flatten_map_ite_eq_map_filter]

/-! ## Adequacy, clause by clause -/

/-- The program's output on one indexed clause is the mathematical layer's
split of that clause, with the tags realized by `splitVar`. -/
theorem splitClauseCode_eval_relabel (n : ℕ) (i : Fin n) (d : ClauseTy.denote) :
    (splitClauseCode.eval (d, (i : ℕ))).map (List.map litOf)
      = (splitClause (fun k ↦ Sum.inr (i, k)) ((d.map litOf).map Literal.embed)).relabel
          (splitVar n) := by
  have hlen : ((d.map litOf).map (Literal.embed (W := Fin n × ℕ))).length = d.length := by
    rw [List.length_map, List.length_map]
  by_cases hsmall : d.length ≤ 2
  · rw [splitClauseCode_eval_narrow _ hsmall,
      splitClause_of_length_le_two _ _ (by omega)]
    simp only [CNF.relabel, List.map_cons, List.map_nil, List.map_map]
    rfl
  · have h3 : 3 ≤ d.length := by omega
    have ha : d.head? = some d[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have hz : d.getLast? = some d[d.length - 1] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have hmap : (d.map litOf).map (Literal.embed (W := Fin n × ℕ))
        = d.map fun p ↦ Literal.embed (W := Fin n × ℕ) (litOf p) := by
      rw [List.map_map]
      rfl
    rw [splitClauseCode_eval_wide _ h3 ha hz,
      splitClause_eq _ _ (by omega)
        (a := Literal.embed (litOf d[0])) (z := Literal.embed (litOf d[d.length - 1]))
        (by rw [hmap, List.head?_map, ha]; rfl)
        (by rw [hmap, List.getLast?_map, hz]; rfl)]
    rw [hlen, hmap, CNF.relabel]
    simp only [List.map_map]
    rw [filter_map_zipIdx]
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_apply]
    split_ifs <;> rfl

end Split3Code

/-! ## Adequacy -/

/-- The program builds the split formula, with the tags realized as labels. -/
theorem split3Code_eval_relabel (x : SatTy.denote) :
    decodeCNF (split3Code.eval x)
      = (split3 (decodeCNF x)).relabel (splitVar (decodeCNF x).length) := by
  have hlen : (decodeCNF x).length = x.length := List.length_map ..
  have hleft : decodeCNF (split3Code.eval x)
      = (x.zipIdx.map fun q ↦ (splitClauseCode.eval q).map (List.map litOf)).flatten := by
    have h : split3Code.eval x = (x.zipIdx.map fun q ↦ splitClauseCode.eval q).flatten := rfl
    simp only [decodeCNF]
    rw [h, List.map_flatten, List.map_map]
    rfl
  have hright : (split3 (decodeCNF x)).relabel (splitVar (decodeCNF x).length)
      = ((List.finRange (decodeCNF x).length).map fun i ↦
          (splitClause (fun k ↦ Sum.inr (i, k))
            (((decodeCNF x)[i.1]'i.isLt).map Literal.embed)).relabel
              (splitVar (decodeCNF x).length)).flatten := by
    rw [split3, CNF.relabel, List.flatMap_def, List.map_flatten, List.map_map]
    rfl
  rw [hleft, hright]
  refine congrArg List.flatten (List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_)
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_finRange]
  have hk : k < x.length := by simpa using hk1
  have hphi : (decodeCNF x)[k]'(by omega) = x[k].map litOf :=
    List.getElem_map (List.map litOf)
  simp only [Fin.val_cast, Nat.zero_add]
  rw [hphi]
  exact splitClauseCode_eval_relabel _ ⟨k, by omega⟩ x[k]

/-- Correctness of the certificate: the program is a SAT → 3SAT reduction on
concrete instances. -/
theorem split3Code_correct (x : SatTy.denote) :
    Concrete.SAT x ↔ Concrete.SAT3 (split3Code.eval x) := by
  have hkey := split3Code_eval_relabel x
  have hsat : (decodeCNF (split3Code.eval x)).Satisfiable ↔ (decodeCNF x).Satisfiable := by
    rw [hkey, CNF.satisfiable_relabel (splitVar_injective _)]
    exact (satisfiable_split3_iff _).symm
  have hwidth : ∀ c ∈ decodeCNF (split3Code.eval x), c.length ≤ 3 := by
    rw [hkey]
    exact CNF.width_relabel (split3_width _)
  rw [Concrete.sat_iff, Concrete.sat3_iff]
  exact ⟨fun hx ↦ ⟨(decodeSat_width_iff _).mp hwidth, hsat.mpr hx⟩, fun hy ↦ hsat.mp hy.2⟩

/-- SAT → 3SAT, certified. -/
def split3Certified : CertifiedReduction Concrete.SAT Concrete.SAT3 where
  code := split3Code
  correct := split3Code_correct

example : Concrete.SAT ⟶ᵣ Concrete.SAT3 := split3Certified.toReduction

end Cert
end Hardness

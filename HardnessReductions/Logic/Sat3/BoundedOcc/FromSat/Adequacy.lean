import HardnessReductions.Cert.Bridge
import HardnessReductions.Logic.Sat3.BoundedOcc.FromSat
import HardnessReductions.Logic.Sat3.BoundedOcc.FromSat.Code
import HardnessReductions.Logic.Sat3.FromSat.Adequacy

/-!
# Adequacy of the SAT → bounded-occurrence 3SAT program

Each stage of `occ3Code` computes its mathematical counterpart up to an
injective renaming of variables, and every property the target asks for —
satisfiability, the width window `[2, 3]`, the occurrence bound — is
invariant under such renamings. So no stage needs to know how the previous
one named its variables, and the pipeline's correctness is the composition of
three independent "up to relabelling" adequacy lemmas:

* the padding stage relabels along `padVar` (originals doubled, the four
  gadget variables of clause `i` odd) and computes `pad`;
* the relabeling stage renames along `occName` (the occurrence `(i, j)`
  becomes `⟨i, j⟩`; every output variable is fresh, so no parity split) and
  computes `relabelCycles`.

The occurrence bound deserves note: `varOccs_relabelCycles_le` holds for
*every* formula, so the certificate never counts anything — the bound is
transported by `CNF.varOccs_relabel_le` alone.

The file closes with the certified weakening `Concrete.SAT3 → Concrete.SAT`
(an instance of `CertifiedReduction.ofRestrict` — the width test is a
program) and the certified 3SAT → bounded-occurrence 3SAT reduction, obtained
by composing it with the pipeline, mirroring `sat3ToSat3Occ3`.
-/

namespace Hardness
namespace Cert

open Occ3Code

namespace Occ3Code

/-- `List.sigma` over explicit lists is a `flatMap` of tagged fibers. -/
private theorem sigma_eq_flatMap {α : Type*} {β : α → Type*} :
    ∀ (l : List α) (g : ∀ a, List (β a)),
      l.sigma g = l.flatMap fun a ↦ (g a).map (Sigma.mk a)
  | [], _ => rfl
  | a :: t, g => by
    rw [List.sigma_cons, List.flatMap_cons, sigma_eq_flatMap t g]

/-! ## Stage 2: the padding stage relabels `pad` -/

/-- The naming map of the padding stage: original variables are doubled, the
gadget variable `(i, t)` gets the odd label `2 * ⟨i, t⟩ + 1` (the shared
scheme of `Sat/Encoding.lean`). -/
def padVar (n : ℕ) : ℕ ⊕ (Fin n × Fin 4) → ℕ
  | .inl v => 2 * v
  | .inr q => oddLabel (q.1 : ℕ) (q.2 : ℕ)

theorem padVar_injective (n : ℕ) : Function.Injective (padVar n) := by
  rintro (v | ⟨i, t⟩) (w | ⟨i', t'⟩) h
  · have h' : 2 * v = 2 * w := h
    exact congrArg Sum.inl (by omega)
  · have h' : 2 * v = 2 * Nat.pair (i' : ℕ) (t' : ℕ) + 1 := h
    omega
  · have h' : 2 * Nat.pair (i : ℕ) (t : ℕ) + 1 = 2 * w := h
    omega
  · have h' : 2 * Nat.pair (i : ℕ) (t : ℕ) + 1
        = 2 * Nat.pair (i' : ℕ) (t' : ℕ) + 1 := h
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp
      (show Nat.pair (i : ℕ) (t : ℕ) = Nat.pair (i' : ℕ) (t' : ℕ) by omega)
    exact congrArg Sum.inr (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- The program on an empty clause: the six gadget clauses. -/
theorem padClauseCode_eval_nil (i : ℕ) :
    padClauseCode.eval ([], i) =
      [[(oddVar.eval (i, 0), false), (oddVar.eval (i, 1), true)],
       [(oddVar.eval (i, 1), false), (oddVar.eval (i, 2), true)],
       [(oddVar.eval (i, 2), false), (oddVar.eval (i, 3), true)],
       [(oddVar.eval (i, 3), false), (oddVar.eval (i, 0), true)],
       [(oddVar.eval (i, 0), true), (oddVar.eval (i, 1), true)],
       [(oddVar.eval (i, 2), false), (oddVar.eval (i, 3), false)]] := rfl

/-- The program on a unit clause: the literal twice, with the fresh variable
at both polarities. -/
theorem padClauseCode_eval_unit (i : ℕ) (p : LitTy.denote) :
    padClauseCode.eval ([p], i) =
      [[embedLit.eval p, (oddVar.eval (i, 0), true)],
       [embedLit.eval p, (oddVar.eval (i, 0), false)]] := rfl

/-- The program on a clause of width at least two: kept, labels doubled. -/
theorem padClauseCode_eval_wide (i : ℕ) (p₁ p₂ : LitTy.denote)
    (rest : List LitTy.denote) :
    padClauseCode.eval (p₁ :: p₂ :: rest, i)
      = [(p₁ :: p₂ :: rest).map embedLit.eval] := rfl

/-- The program's output on one indexed clause is `padClause`, with the tags
realized by `padVar`. -/
theorem padClauseCode_eval_relabel (n : ℕ) (i : Fin n) (c : ClauseTy.denote) :
    (padClauseCode.eval (c, (i : ℕ))).map (List.map litOf)
      = (padClause i (c.map litOf)).relabel (padVar n) := by
  rcases c with _ | ⟨p, _ | ⟨p', rest⟩⟩
  · rw [padClauseCode_eval_nil, oddVar_eval (i : ℕ) 0, oddVar_eval (i : ℕ) 1,
      oddVar_eval (i : ℕ) 2, oddVar_eval (i : ℕ) 3]
    rfl
  · rw [padClauseCode_eval_unit, oddVar_eval (i : ℕ) 0]
    rfl
  · rw [padClauseCode_eval_wide]
    change [((p :: p' :: rest).map embedLit.eval).map litOf] = _
    rw [List.map_map]
    change _ = [(((p :: p' :: rest).map litOf).map Literal.embed).map
      (Literal.relabel (padVar n))]
    rw [List.map_map, List.map_map]
    rfl

/-- The program computes the padded formula, with the tags realized as
labels. -/
theorem padCode_eval_relabel (y : SatTy.denote) :
    decodeCNF (padCode.eval y)
      = (pad (decodeCNF y)).relabel (padVar (decodeCNF y).length) := by
  have hlen : (decodeCNF y).length = y.length := List.length_map ..
  have hleft : decodeCNF (padCode.eval y)
      = (y.zipIdx.map fun q ↦ (padClauseCode.eval q).map (List.map litOf)).flatten := by
    have h : padCode.eval y = (y.zipIdx.map fun q ↦ padClauseCode.eval q).flatten := rfl
    simp only [decodeCNF]
    rw [h, List.map_flatten, List.map_map]
    rfl
  have hright : (pad (decodeCNF y)).relabel (padVar (decodeCNF y).length)
      = ((List.finRange (decodeCNF y).length).map fun i ↦
          (padClause i ((decodeCNF y)[i.1]'i.isLt)).relabel
            (padVar (decodeCNF y).length)).flatten := by
    rw [pad, CNF.relabel, List.flatMap_def, List.map_flatten, List.map_map]
    rfl
  rw [hleft, hright]
  refine congrArg List.flatten (List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_)
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_finRange]
  have hk : k < y.length := by simpa using hk1
  have hphi : (decodeCNF y)[k]'(by omega) = y[k].map litOf :=
    List.getElem_map (List.map litOf)
  simp only [Fin.val_cast, Nat.zero_add]
  rw [hphi]
  exact padClauseCode_eval_relabel _ ⟨k, by omega⟩ y[k]

/-- Satisfiability tracks through the padding stage — junk inputs included. -/
theorem padCode_sat_iff (y : SatTy.denote) :
    (decodeCNF (padCode.eval y)).Satisfiable ↔ (decodeCNF y).Satisfiable := by
  rw [padCode_eval_relabel, CNF.satisfiable_relabel (padVar_injective _)]
  exact satisfiable_pad_iff _

/-- The padding stage lands in the width window, given 3-CNF input. -/
theorem padCode_width (y : SatTy.denote) (h : ∀ c ∈ decodeCNF y, c.length ≤ 3) :
    ∀ c ∈ decodeCNF (padCode.eval y), 2 ≤ c.length ∧ c.length ≤ 3 := by
  rw [padCode_eval_relabel]
  exact CNF.forall_length_relabel (P := fun m ↦ 2 ≤ m ∧ m ≤ 3).mpr (pad_width _ h)

/-! ## Stage 3: the relabeling stage relabels `relabelCycles` -/

/-- The naming map of the relabeling stage: the occurrence `(i, j)` becomes
`⟨i, j⟩`. Stated as the program's own `Code.natPair` so that the bridging
proofs need no rewriting under binders; it is `Nat.pair` by `natPair_eval`,
and injective, which is all that is ever used. -/
def occName (χ : CNF ℕ) (o : χ.Occ) : ℕ := Code.natPair.eval ((o.1 : ℕ), (o.2 : ℕ))

theorem occName_injective (χ : CNF ℕ) : Function.Injective (occName χ) := by
  intro o o' h
  rw [occName, occName, natPair_eval, natPair_eval] at h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨i, j⟩ := o
  obtain ⟨i', j'⟩ := o'
  simp only at h1 h2
  have hi : i = i' := Fin.ext h1
  subst hi
  exact congrArg (Sigma.mk i) (Fin.ext h2)

/-- The concrete record of an occurrence: its name components and its
literal. -/
def recOf (χ : CNF ℕ) (o : χ.Occ) : OccRecTy.denote :=
  (((o.1 : ℕ), (o.2 : ℕ)), ((χ.occLit o).var, (χ.occLit o).polarity))

/-- The occurrence records the program enumerates are exactly the occurrences
of the decoded formula. -/
theorem occRecs_eval (z : SatTy.denote) :
    occRecs.eval z = (allOccs (decodeCNF z)).map (recOf (decodeCNF z)) := by
  have hlen : (decodeCNF z).length = z.length := List.length_map ..
  have hleft : occRecs.eval z
      = (z.zipIdx.map fun q ↦ q.1.zipIdx.map fun r ↦ ((q.2, r.2), r.1)).flatten := rfl
  have hright : (allOccs (decodeCNF z)).map (recOf (decodeCNF z))
      = ((List.finRange (decodeCNF z).length).map fun i ↦
          (List.finRange (((decodeCNF z)[i.1]'i.isLt).length)).map fun j ↦
            recOf (decodeCNF z) ⟨i, j⟩).flatten := by
    rw [allOccs, sigma_eq_flatMap, List.map_flatMap, List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun i _ ↦ ?_)
    rw [List.map_map]
    rfl
  rw [hleft, hright]
  refine congrArg List.flatten (List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_)
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_finRange]
  have hk : k < z.length := by simpa using hk1
  simp only [Fin.cast_mk, Nat.zero_add]
  refine List.ext_getElem ?_ fun m hm1 hm2 ↦ ?_
  · simp only [decodeCNF, List.length_map, List.length_zipIdx, List.length_finRange,
      List.getElem_map]
  · rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_finRange]
    simp only [Fin.cast_mk, Nat.zero_add]
    unfold recOf CNF.occLit
    simp only [decodeCNF, List.getElem_map]
    rfl

/-- The variable list the program deduplicates. -/
theorem varsCode_eval (z : SatTy.denote) :
    varsCode.eval z
      = (allOccs (decodeCNF z)).map fun o ↦ ((decodeCNF z).occLit o).var := by
  have h : varsCode.eval z = (occRecs.eval z).map fun r ↦ r.2.1 := rfl
  rw [h, occRecs_eval, List.map_map]
  rfl

/-- The deduplicated variable list is `cnfVars`. -/
theorem dedupVars_eval (z : SatTy.denote) :
    (Code.dedupBy .natEq).eval (varsCode.eval z) = cnfVars (decodeCNF z) := by
  rw [varsCode_eval, dedupBy_eval (fun _ _ ↦ rfl)]
  rfl

/-- The filtered records of one variable are its occurrences. -/
theorem osuCode_eval (z : SatTy.denote) (u : ℕ) :
    osuCode.eval (occRecs.eval z, u)
      = (occsOf (decodeCNF z) u).map (recOf (decodeCNF z)) := by
  have h : osuCode.eval (occRecs.eval z, u)
      = ((occRecs.eval z).map fun r ↦
          if decide (r.2.1 = u) = true then [r] else []).flatten := rfl
  rw [h, flatten_map_ite_eq_filter, occRecs_eval, List.filter_map]
  rfl

/-- The cycle clauses of one variable, with the occurrences realized by
`occName`. -/
theorem cycleOfCode_eval_relabel (z : SatTy.denote) (u : ℕ) :
    (cycleOfCode.eval (occRecs.eval z, u)).map (List.map litOf)
      = (cycleOf (decodeCNF z) u).relabel (occName (decodeCNF z)) := by
  have h1 : cycleOfCode.eval (occRecs.eval z, u)
      = (osuCode.eval (occRecs.eval z, u)).zipIdx.map fun q ↦
          (Code.natPair.eval q.1.1, false) ::
            (Code.listNth.eval (osuCode.eval (occRecs.eval z, u),
                if decide (q.2 + 1 = (osuCode.eval (occRecs.eval z, u)).length) = true
                then 0 else q.2 + 1)).map
              fun r ↦ (Code.natPair.eval r.1, true) := rfl
  rw [h1, osuCode_eval, cycleOf_eq, CNF.relabel, List.map_map, List.zipIdx_map,
    List.map_map, List.map_map]
  refine List.map_congr_left fun q hq ↦ ?_
  simp only [Function.comp_apply]
  have hq2 : q.2 < (occsOf (decodeCNF z) u).length := (mem_zipIdx_bounds hq).2
  by_cases hend : q.2 + 1 = (occsOf (decodeCNF z) u).length
  · have hc : (decide ((Prod.map (recOf (decodeCNF z)) id q).2 + 1
        = ((occsOf (decodeCNF z) u).map (recOf (decodeCNF z))).length)) = true :=
      decide_eq_true (show q.2 + 1 = _ by rw [List.length_map]; exact hend)
    have h0 : 0 < ((occsOf (decodeCNF z) u).map (recOf (decodeCNF z))).length := by
      rw [List.length_map]; omega
    have hgd : (occsOf (decodeCNF z) u).getD 0 q.1
        = (occsOf (decodeCNF z) u)[0]'(by omega) := (List.getElem_eq_getD q.1).symm
    rw [hc, if_pos rfl, listNth_eval h0, if_pos hend, hgd, List.getElem_map]
    rfl
  · have hc : (decide ((Prod.map (recOf (decodeCNF z)) id q).2 + 1
        = ((occsOf (decodeCNF z) u).map (recOf (decodeCNF z))).length)) = false :=
      decide_eq_false (show ¬(q.2 + 1 = _) by rw [List.length_map]; exact hend)
    have hlt : (Prod.map (recOf (decodeCNF z)) id q).2 + 1
        < ((occsOf (decodeCNF z) u).map (recOf (decodeCNF z))).length := by
      change q.2 + 1 < _
      rw [List.length_map]
      omega
    have hgd : (occsOf (decodeCNF z) u).getD (q.2 + 1) q.1
        = (occsOf (decodeCNF z) u)[q.2 + 1]'(by omega) := (List.getElem_eq_getD q.1).symm
    rw [hc, if_neg Bool.false_ne_true, listNth_eval hlt, if_neg hend, hgd,
      List.getElem_map]
    rfl

/-- The home clauses, with the occurrences realized by `occName`. -/
theorem homesCode_eval_relabel (z : SatTy.denote) :
    (homesCode.eval z).map (List.map litOf)
      = (homes (decodeCNF z)).relabel (occName (decodeCNF z)) := by
  have hlen : (decodeCNF z).length = z.length := List.length_map ..
  have hleft : homesCode.eval z
      = z.zipIdx.map fun q ↦ q.1.zipIdx.map fun r ↦
          (Code.natPair.eval (q.2, r.2), r.1.2) := rfl
  rw [hleft, List.map_map, homes, CNF.relabel, List.map_ofFn]
  refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
  rw [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn]
  have hk : k < z.length := by simpa using hk1
  have hphi : (decodeCNF z)[k]'(by omega) = z[k].map litOf :=
    List.getElem_map (List.map litOf)
  simp only [Function.comp_apply, Nat.zero_add]
  rw [homeClause, List.map_ofFn]
  refine List.ext_getElem (by simp [hphi]) fun m hm1 hm2 ↦ ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn]
  have hm : m < z[k].length := by simpa using hm1
  simp only [Function.comp_apply, Nat.zero_add]
  change litOf (Code.natPair.eval (k, m), z[k][m].2) = _
  unfold litOf Literal.relabel occName CNF.occLit
  simp only [decodeCNF, List.getElem_map]
  rfl

/-- The cycle clauses, with the occurrences realized by `occName`. -/
theorem cyclesCode_eval_relabel (z : SatTy.denote) :
    (cyclesCode.eval z).map (List.map litOf)
      = (cycles (decodeCNF z)).relabel (occName (decodeCNF z)) := by
  have h : cyclesCode.eval z
      = (((Code.dedupBy .natEq).eval (varsCode.eval z)).map fun u ↦
          cycleOfCode.eval (occRecs.eval z, u)).flatten := rfl
  rw [h, dedupVars_eval, List.map_flatten, List.map_map, cycles, CNF.relabel,
    List.flatMap_def, List.map_flatten, List.map_map]
  exact congrArg List.flatten
    (List.map_congr_left fun u _ ↦ cycleOfCode_eval_relabel z u)

/-- The program computes `relabelCycles`, with the occurrences realized as
labels. -/
theorem rlcCode_eval_relabel (z : SatTy.denote) :
    decodeCNF (rlcCode.eval z)
      = (relabelCycles (decodeCNF z)).relabel (occName (decodeCNF z)) := by
  have h : rlcCode.eval z = homesCode.eval z ++ cyclesCode.eval z := rfl
  change (rlcCode.eval z).map (List.map litOf) = _
  rw [h, List.map_append, relabelCycles, CNF.relabel_append]
  exact congrArg₂ (· ++ ·) (homesCode_eval_relabel z) (cyclesCode_eval_relabel z)

/-- Satisfiability tracks through the relabeling stage — junk inputs
included. -/
theorem rlcCode_sat_iff (z : SatTy.denote) :
    (decodeCNF (rlcCode.eval z)).Satisfiable ↔ (decodeCNF z).Satisfiable := by
  rw [rlcCode_eval_relabel, CNF.satisfiable_relabel (occName_injective _)]
  exact satisfiable_relabelCycles_iff _

/-- The relabeling stage preserves the width window. -/
theorem rlcCode_width (z : SatTy.denote)
    (h : ∀ c ∈ decodeCNF z, 2 ≤ c.length ∧ c.length ≤ 3) :
    ∀ c ∈ decodeCNF (rlcCode.eval z), 2 ≤ c.length ∧ c.length ≤ 3 := by
  rw [rlcCode_eval_relabel]
  exact CNF.forall_length_relabel (P := fun m ↦ 2 ≤ m ∧ m ≤ 3).mpr
    (relabelCycles_width _ h)

/-- The relabeling stage bounds every variable's occurrences by three — on
*every* input. The program never counts: the bound is the mathematical
layer's, transported along the injective renaming. -/
theorem rlcCode_occs (z : SatTy.denote) (v : ℕ) :
    (decodeCNF (rlcCode.eval z)).varOccs v ≤ 3 := by
  rw [rlcCode_eval_relabel]
  exact CNF.varOccs_relabel_le (occName_injective _) (varOccs_relabelCycles_le _) v

end Occ3Code

/-! ## Correctness of the pipeline -/

/-- Correctness of the certificate: the pipeline is a SAT → bounded-occurrence
3SAT reduction on concrete instances. -/
theorem occ3Code_correct (x : SatTy.denote) :
    Concrete.SAT x ↔ Concrete.SAT3_OCC3 (occ3Code.eval x) := by
  have hpipe : occ3Code.eval x
      = rlcCode.eval (padCode.eval (split3Code.eval x)) := rfl
  have hw3 : ∀ c ∈ decodeCNF (padCode.eval (split3Code.eval x)),
      2 ≤ c.length ∧ c.length ≤ 3 :=
    padCode_width _ (split3Code_width x)
  have hsat : Concrete.SAT x
      ↔ (decodeCNF (rlcCode.eval (padCode.eval (split3Code.eval x)))).Satisfiable := by
    rw [Concrete.sat_iff, rlcCode_sat_iff, padCode_sat_iff, split3Code_sat_iff]
  rw [hpipe, Concrete.sat3occ3_iff]
  constructor
  · intro hx
    exact ⟨⟨(decodeSat_lengths_iff (P := fun m ↦ 2 ≤ m ∧ m ≤ 3) _).mp
        (rlcCode_width _ hw3), rlcCode_occs _⟩,
      hsat.mp hx⟩
  · intro h
    exact hsat.mpr h.2

/-- SAT → bounded-occurrence 3SAT, certified. -/
def occ3Certified : CertifiedReduction Concrete.SAT Concrete.SAT3_OCC3 where
  code := occ3Code
  correct := occ3Code_correct

example : Concrete.SAT ⟶ᵣ Concrete.SAT3_OCC3 := occ3Certified.toReduction

/-! ## 3SAT → bounded-occurrence 3SAT, by certified weakening -/

/-- The width test: no clause of width four or more. -/
def sat3Test : Code SatTy .bool :=
  .comp (.listFilter (.comp (.pair (.const .nat 4) .listLen) .natLe))
    (.comp .listLen (.comp (.pair .id (.const .nat 0)) .natEq))

/-- `sat3Test` decides the width restriction of `Concrete.SAT3`. -/
theorem sat3Test_eval_true (x : SatTy.denote) :
    sat3Test.eval x = true ↔ ∀ c ∈ decodeCNF x, c.length ≤ 3 := by
  have h : sat3Test.eval x
      = decide ((x.filter fun c ↦ decide (4 ≤ c.length)).length = 0) := rfl
  rw [h, decide_eq_true_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff,
    decodeSat_lengths_iff (P := (· ≤ 3))]
  constructor
  · intro hf c hc
    have := hf c hc
    simp only [decide_eq_true_eq] at this
    omega
  · intro hf c hc
    simp only [decide_eq_true_eq]
    have := hf c hc
    omega

/-- 3SAT weakens to SAT, certifiedly: test the width, and send offenders to
the fixed unsatisfiable no-instance `[[]]`. -/
def sat3ToSatCertified : CertifiedReduction Concrete.SAT3 Concrete.SAT :=
  CertifiedReduction.ofRestrict
    (R := fun x ↦ ∀ c ∈ (decodeSat x).φ, c.length ≤ 3)
    sat3Test sat3Test_eval_true [[]]
    (fun h ↦ CNF.not_satisfiable_of_nil_mem (List.mem_singleton_self _) h)

/-- 3SAT → bounded-occurrence 3SAT, certified: weaken to SAT, then run the
pipeline — `sat3ToSat3Occ3` at the certificate level. -/
def sat3ToOcc3Certified : CertifiedReduction Concrete.SAT3 Concrete.SAT3_OCC3 :=
  sat3ToSatCertified.comp occ3Certified

example : Concrete.SAT3 ⟶ᵣ Concrete.SAT3_OCC3 := sat3ToOcc3Certified.toReduction

end Cert
end Hardness

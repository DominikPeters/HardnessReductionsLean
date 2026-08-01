import HardnessReductions.Cert.Numbering
import HardnessReductions.Sets.SetSplitting.FromNae3Sat
import HardnessReductions.Sets.SetSplitting.FromNae3Sat.Code

/-!
# NAE3SAT → SET SPLITTING, certified

The adequacy of `splitSystemCode` (`Code.lean`) against the abstract literal
set system (`Sets/SetSplitting/FromNae3Sat.lean`). The abstract proof is
*transported*, not repeated: the gadget's ground elements are tagged
`(slot, polarity)` and the target's are list positions, and the passage between
them is the row-major layout `(Numbering.fin _).prod Numbering.boolRev` —
literal `(i, true)` at position `2 * i`, literal `(i, false)` at `2 * i + 1`,
which is the order `elemsCode` emits them in.

With the numbering in hand the whole proof is the entry's renaming-invariance
lemma (`exists_splitting_iff_of_equiv`) applied to one membership statement per
family index, and that statement splits with the family: an index in the pair
block is pure arithmetic, an index in the clause block is `num_inj` inverting
the numbering on a literal. Polynomial cost and output-size bounds are free,
from `Code.cost_size_le_polyBound`.

The catalog entry's width restriction is not the gadget's business: the
certificate composes `nae3ToNaeSatCertified` in front, exactly as the abstract
reduction composes `Reduction.ofRestrict`.
-/

namespace Hardness
namespace Cert

namespace SplitSystemCode

/-! ### The numbering of the literals -/

/-- The literal layout: slot as the high digit, polarity as the low one, the
positive literal first. -/
def litNum (x : SatTy.denote) : Numbering (Fin ((vsOf x).length + 1) × Bool) :=
  (Numbering.fin ((vsOf x).length + 1)).prod Numbering.boolRev

theorem litNum_num (x : SatTy.denote) (u : Fin ((vsOf x).length + 1) × Bool) :
    (litNum x).num u = u.1.val * 2 + (!u.2).toNat := rfl

/-! ### The shape of the program's output -/

theorem length_pairList (x : SatTy.denote) :
    (pairList x).length = (vsOf x).length + 1 := by
  rw [pairList, List.length_map, List.length_zipIdx, length_slotList]

theorem length_clauseList (x : SatTy.denote) : (clauseList x).length = x.length :=
  List.length_map _

theorem length_familyList (x : SatTy.denote) :
    (familyList x).length = ((vsOf x).length + 1) + x.length := by
  rw [familyList, List.length_append, length_pairList, length_clauseList]

/-- The emitted element list, named. -/
theorem eval_elems (x : SatTy.denote) : (splitSystemCode.eval x).1 = elemList x :=
  elemsCode_eval x

/-- The emitted family list, named. -/
theorem eval_family (x : SatTy.denote) : (splitSystemCode.eval x).2.1 = familyList x :=
  familyCode_eval x

/-- The concrete family at a position — stated through `getElem?`, since the
list equation cannot be rewritten under a `getElem`'s bound proof. -/
theorem eval_family_getElem (x : SatTy.denote) (i : ℕ)
    (hix : i < (splitSystemCode.eval x).2.1.length) (hif : i < (familyList x).length) :
    (splitSystemCode.eval x).2.1[i]'hix = (familyList x)[i]'hif := by
  have h : (splitSystemCode.eval x).2.1[i]? = (familyList x)[i]? := by
    rw [eval_family]
  rw [List.getElem?_eq_getElem hix, List.getElem?_eq_getElem hif] at h
  exact Option.some_inj.mp h

/-- The number of positions is the number of ground elements. -/
theorem litNum_size_eq (x : SatTy.denote) :
    (litNum x).size = (splitSystemCode.eval x).1.length := by
  rw [eval_elems, length_elemList, length_slotList]
  rfl

/-- The ground-set bijection: tagged literals onto the positions of the emitted
element list. -/
noncomputable def litEquiv (x : SatTy.denote) :
    Fin ((vsOf x).length + 1) × Bool ≃ Fin (splitSystemCode.eval x).1.length :=
  (litNum x).equivFin.trans (finCongr (litNum_size_eq x))

@[simp] theorem litEquiv_val (x : SatTy.denote) (u : Fin ((vsOf x).length + 1) × Bool) :
    ((litEquiv x u : Fin (splitSystemCode.eval x).1.length) : ℕ) = (litNum x).num u := rfl

/-! ### The two blocks, matched -/

theorem pairList_getElem (x : SatTy.denote) (i : ℕ) (hi : i < (pairList x).length) :
    (pairList x)[i] = [2 * i, 2 * i + 1] := by
  simp [pairList]

/-- The emitted family at an index of the pair block. -/
theorem getElem?_familyList_left (x : SatTy.denote) {i : ℕ}
    (h : i < (vsOf x).length + 1) :
    (familyList x)[i]? = some [2 * i, 2 * i + 1] := by
  have hp : i < (pairList x).length := by rw [length_pairList]; exact h
  have h1 : (familyList x)[i]? = (pairList x)[i]? := List.getElem?_append_left hp
  rw [h1, List.getElem?_eq_getElem hp, pairList_getElem]

/-- The emitted family at an index of the clause block. -/
theorem getElem?_familyList_right (x : SatTy.denote) {i : ℕ}
    (h : (vsOf x).length + 1 ≤ i) (hj : i - ((vsOf x).length + 1) < x.length) :
    (familyList x)[i]? =
      some ((x[i - ((vsOf x).length + 1)]'hj).map (litPosOf (vsOf x))) := by
  have hp : (pairList x).length ≤ i := by rw [length_pairList]; exact h
  have h1 : (familyList x)[i]? = (clauseList x)[i - (pairList x).length]? :=
    List.getElem?_append_right hp
  rw [length_pairList] at h1
  rw [h1, clauseList, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-- **The numbering realizes the gadget's naming**: the position of a concrete
literal is the number of the ground element the mathematical layer names it
by. -/
theorem litNum_splittingElt (x : SatTy.denote) (p : LitTy.denote) :
    (litNum x).num (splittingElt (vsOf x) (litOf p)) = litPosOf (vsOf x) p := by
  obtain ⟨v, b⟩ := p
  rw [litNum_num]
  cases b <;> simp [splittingElt, litOf, litPosOf] <;> omega

/-- The family lists have the same length. -/
theorem family_length_eq (x : SatTy.denote) :
    (splittingFamily (vsOf x) (decodeCNF x)).length
      = (decodeSetSystem (splitSystemCode.eval x)).family.length := by
  rw [length_splittingFamily, decodeSetSystem_family_length, length_decodeCNF]
  have h : (splitSystemCode.eval x).2.1.length = (familyList x).length := by rw [eval_family]
  rw [h, length_familyList]

/-- **The families correspond**, set by set, across the literal numbering. The
case split is on which block the index falls in: a complementary pair is
matched by arithmetic, a clause set by inverting the numbering on each of its
literals. -/
theorem mem_family_iff (x : SatTy.denote) (i : ℕ)
    (hi : i < (splittingFamily (vsOf x) (decodeCNF x)).length)
    (hi' : i < (decodeSetSystem (splitSystemCode.eval x)).family.length)
    (u : Fin ((vsOf x).length + 1) × Bool) :
    u ∈ (splittingFamily (vsOf x) (decodeCNF x))[i]'hi ↔
      litEquiv x u ∈ (decodeSetSystem (splitSystemCode.eval x)).family[i]'hi' := by
  have hix : i < (splitSystemCode.eval x).2.1.length := by
    rwa [← decodeSetSystem_family_length]
  have hif : i < (familyList x).length := by
    have h : (splitSystemCode.eval x).2.1.length = (familyList x).length := by rw [eval_family]
    rwa [h] at hix
  -- The concrete side, reduced to membership in the emitted index list. The
  -- decoder lemma is applied to the goal, never restated: a `have` naming the
  -- decoded membership re-elaborates it with the program's output in place of
  -- the instance, and that unfolding is what does not terminate in time.
  rw [mem_decodeSetSystem_family (splitSystemCode.eval x) i hi' hix (litEquiv x u),
    litEquiv_val, eval_family_getElem x i hix hif]
  rcases Nat.lt_or_ge i ((vsOf x).length + 1) with hlt | hge
  · -- The pair block.
    have hA : (splittingFamily (vsOf x) (decodeCNF x))[i]'hi
        = splittingPair (⟨i, hlt⟩ : Fin ((vsOf x).length + 1)) := by
      have h := getElem?_splittingFamily_left (vsOf x) (decodeCNF x) hlt
      rw [List.getElem?_eq_getElem hi] at h
      exact Option.some_inj.mp h
    have hB : (familyList x)[i]'hif = [2 * i, 2 * i + 1] := by
      have h := getElem?_familyList_left x hlt
      rw [List.getElem?_eq_getElem hif] at h
      exact Option.some_inj.mp h
    rw [hA, hB, mem_splittingPair, litNum_num, Fin.ext_iff]
    obtain ⟨j, b⟩ := u
    cases b <;> simp <;> omega
  · -- The clause block.
    have hjx : i - ((vsOf x).length + 1) < x.length := by
      rw [length_splittingFamily, length_decodeCNF] at hi; omega
    have hA : (splittingFamily (vsOf x) (decodeCNF x))[i]'hi
        = splittingClause (vsOf x)
            ((decodeCNF x)[i - ((vsOf x).length + 1)]'(by rwa [length_decodeCNF])) := by
      have h := getElem?_splittingFamily_right (vsOf x) (decodeCNF x) hge
        (by rwa [length_decodeCNF])
      rw [List.getElem?_eq_getElem hi] at h
      exact Option.some_inj.mp h
    have hB : (familyList x)[i]'hif
        = (x[i - ((vsOf x).length + 1)]'hjx).map (litPosOf (vsOf x)) := by
      have h := getElem?_familyList_right x hge hjx
      rw [List.getElem?_eq_getElem hif] at h
      exact Option.some_inj.mp h
    rw [hA, hB, mem_splittingClause, getElem_decodeCNF]
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      exact List.mem_map.mpr ⟨p, hp, (litNum_splittingElt x p).symm⟩
    · rintro hmem
      obtain ⟨p, hp, hnum⟩ := List.mem_map.mp hmem
      refine ⟨litOf p, List.mem_map_of_mem hp, ?_⟩
      exact (litNum x).num_inj ((litNum_splittingElt x p).trans hnum)

end SplitSystemCode

open SplitSystemCode

/-- **The bridged reduction**: `splitSystemCode` is a correct NAE-SAT → SET
SPLITTING reduction on concrete instances. -/
def naeSatToSetSplittingCertified :
    CertifiedReduction Concrete.NAE_SAT Concrete.SET_SPLITTING where
  code := splitSystemCode
  correct x := by
    have hL : Concrete.NAE_SAT x ↔ (decodeCNF x).NaeSatisfiable := Iff.rfl
    have h1 := naeSatisfiable_iff_exists_splitting (decodeCNF x) (vsOf x) (mem_vsOf x)
    have h2 : (∃ f : Fin ((vsOf x).length + 1) × Bool → Bool,
          ∀ A ∈ splittingFamily (vsOf x) (decodeCNF x),
            (∃ u ∈ A, f u = true) ∧ ∃ u ∈ A, f u = false) ↔
        (∃ f : Fin ((vsOf x).length + 1) × Bool → Bool,
          ∀ i : Fin (splittingFamily (vsOf x) (decodeCNF x)).length,
            (∃ u ∈ (splittingFamily (vsOf x) (decodeCNF x))[i.1]'i.isLt, f u = true) ∧
              ∃ u ∈ (splittingFamily (vsOf x) (decodeCNF x))[i.1]'i.isLt, f u = false) :=
      exists_congr fun _ ↦ (forall_getElem_iff_forall_mem _ _).symm
    have h3 := exists_splitting_iff_of_equiv (litEquiv x) (family_length_eq x)
      (fun i hi u ↦ mem_family_iff x i hi _ u)
    exact hL.trans (h1.trans (h2.trans
      (h3.trans (Concrete.setSplitting_iff (splitSystemCode.eval x)).symm)))

/-- **The catalog entry's certificate**: NAE3SAT → SET SPLITTING, the width
test in front of the literal set system. -/
def nae3SatToSetSplittingCertified :
    CertifiedReduction Concrete.NAE_SAT3 Concrete.SET_SPLITTING :=
  nae3ToNaeSatCertified.comp naeSatToSetSplittingCertified

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.NAE_SAT3 ⟶ᵣ Concrete.SET_SPLITTING :=
  nae3SatToSetSplittingCertified.toReduction

end Cert
end Hardness

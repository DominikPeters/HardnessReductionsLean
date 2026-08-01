import HardnessReductions.Cert.Numbering
import HardnessReductions.Counting
import HardnessReductions.Ordering.Betweenness.FromNae3Sat
import HardnessReductions.Ordering.Betweenness.FromNae3Sat.Code

/-!
# NAE3SAT → BETWEENNESS, certified

The adequacy of `btwSystemCode` (`Code.lean`) against Opatrný's gadget
(`Ordering/Betweenness/FromNae3Sat.lean`). The abstract proof is *transported*,
not repeated: the gadget's elements are tagged — the centre, a variable slot
with a polarity, a clause with an occurrence slot, a clause — and the target's
are list positions, and the passage between them is the block layout
`Numbering.option ((fin _).prod boolRev |>.sum ((fin _).prod (fin 3) |>.sum (fin _)))`,
whose blocks are the order the program emits its elements in.

With the numbering in hand the triples match as a **list equality**, block by
block: each block of the program's output is the corresponding block of the
gadget, mapped through the numbering. Membership then transfers in one step
from injectivity, and the entry's renaming-invariance lemma
(`exists_btw_iff_of_equiv`) does the rest. Polynomial cost and output-size
bounds are free, from `Code.cost_size_le_polyBound`.

The catalog entry's width restriction is not weakened away in front, as it is
for a width-blind gadget: this one reads exactly three occurrence slots per
clause, so it *reflects* the restriction through the degenerate triples of the
fourth block, and the certificate is a single program with no branch.
-/

namespace Hardness
namespace Cert

namespace BtwSystemCode

/-! ### Two list identities

Both say that iterating positions and iterating the enumerated list agree.
They are stated here rather than in `Counting.lean` only because nothing else
has needed them yet. -/

/-- A map that reads only the position may iterate the enumerated list. -/
theorem map_finRange_eq_zipIdx {α β : Type*} (l : List α) (n : ℕ) (h : n = l.length)
    (f : ℕ → β) : (List.finRange n).map (fun i ↦ f i.1) = l.zipIdx.map fun q ↦ f q.2 := by
  subst h
  rw [zipIdx_eq_finRange l, List.map_map]
  rfl

/-- A block map that reads the entry and its position may iterate the
enumerated list. -/
theorem flatMap_finRange_eq_zipIdx {α β : Type*} (l : List α) (n : ℕ) (h : n = l.length)
    (F : α → ℕ → List β) :
    (List.finRange n).flatMap (fun i ↦ F (l[i.1]'(h ▸ i.isLt)) i.1)
      = (l.zipIdx.map fun q ↦ F q.1 q.2).flatten := by
  subst h
  rw [zipIdx_eq_finRange l, List.map_map]
  rfl

/-! ### The numbering of the elements -/

/-- The element layout: the centre, then the two literals of each variable
slot, then the three occurrences of each clause, then the clauses' fresh
elements. -/
def btwNum (x : SatTy.denote) :
    Numbering (BtwElt ((vsOf x).length + 1) (decodeCNF x).length) :=
  Numbering.option
    (((Numbering.fin ((vsOf x).length + 1)).prod Numbering.boolRev).sum
      (((Numbering.fin (decodeCNF x).length).prod (Numbering.fin 3)).sum
        (Numbering.fin (decodeCNF x).length)))

@[simp] theorem btwNum_centre (x : SatTy.denote) : (btwNum x).num btwCentre = 0 := rfl

@[simp] theorem btwNum_lit (x : SatTy.denote) (p : Fin ((vsOf x).length + 1) × Bool) :
    (btwNum x).num (btwLit p) = p.1.1 * 2 + (!p.2).toNat + 1 := rfl

@[simp] theorem btwNum_occ (x : SatTy.denote) (i : Fin (decodeCNF x).length) (j : Fin 3) :
    (btwNum x).num (btwOcc i j) = ((vsOf x).length + 1) * 2 + (i.1 * 3 + j.1) + 1 := rfl

@[simp] theorem btwNum_aux (x : SatTy.denote) (i : Fin (decodeCNF x).length) :
    (btwNum x).num (btwAux i)
      = ((vsOf x).length + 1) * 2 + ((decodeCNF x).length * 3 + i.1) + 1 := rfl

theorem btwNum_size (x : SatTy.denote) :
    (btwNum x).size
      = ((vsOf x).length + 1) * 2 + ((decodeCNF x).length * 3 + (decodeCNF x).length) + 1 := rfl

/-- The number of positions is the number of emitted elements. -/
theorem btwNum_size_eq (x : SatTy.denote) :
    (btwNum x).size = (btwSystemCode.eval x).1.length := by
  have h : (btwSystemCode.eval x).1 = elemList x := elemsCode_eval x
  rw [h, length_elemList, btwNum_size, length_slotList, length_decodeCNF]
  omega

/-- The element bijection: tagged elements onto the positions of the emitted
element list. -/
noncomputable def btwEquiv (x : SatTy.denote) :
    BtwElt ((vsOf x).length + 1) (decodeCNF x).length
      ≃ Fin (btwSystemCode.eval x).1.length :=
  (btwNum x).equivFin.trans (finCongr (btwNum_size_eq x))

@[simp] theorem btwEquiv_val (x : SatTy.denote)
    (u : BtwElt ((vsOf x).length + 1) (decodeCNF x).length) :
    ((btwEquiv x u : Fin (btwSystemCode.eval x).1.length) : ℕ) = (btwNum x).num u := rfl

/-- A triple of tagged elements, numbered. -/
def btwNumTriple (x : SatTy.denote)
    (t : BtwTriple ((vsOf x).length + 1) (decodeCNF x).length) : OrderedTripleTy.denote :=
  ((btwNum x).num t.1, ((btwNum x).num t.2.1, (btwNum x).num t.2.2))

theorem btwNumTriple_injective (x : SatTy.denote) :
    Function.Injective (btwNumTriple x) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [btwNumTriple, Prod.mk.injEq] at h
  exact Prod.ext ((btwNum x).num_inj h.1)
    (Prod.ext ((btwNum x).num_inj h.2.1) ((btwNum x).num_inj h.2.2))

/-! ### The four blocks, matched

Each block of the program's output is its block of the gadget, mapped through
the numbering. -/

theorem pairList_eq (x : SatTy.denote) :
    pairList x =
      (pairTriples ((vsOf x).length + 1) (decodeCNF x).length).map (btwNumTriple x) := by
  have h : (pairTriples ((vsOf x).length + 1) (decodeCNF x).length).map (btwNumTriple x)
      = (List.finRange ((vsOf x).length + 1)).map
          fun i ↦ ((2 * i.1 + 1 : ℕ), ((0 : ℕ), (2 * i.1 + 2 : ℕ))) := by
    rw [pairTriples, List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    have e1 : (btwNum x).num (btwLit (i, true)) = 2 * i.1 + 1 := by
      have h0 : (btwNum x).num (btwLit (i, true)) = i.1 * 2 + 0 + 1 := rfl
      omega
    have e2 : (btwNum x).num (btwLit (i, false)) = 2 * i.1 + 2 := by
      have h0 : (btwNum x).num (btwLit (i, false)) = i.1 * 2 + 1 + 1 := rfl
      omega
    simp only [Function.comp_apply, btwNumTriple, btwNum_centre, e1, e2]
  rw [h, pairList]
  exact (map_finRange_eq_zipIdx (slotList x) _ (length_slotList x).symm
    (fun i ↦ (2 * i + 1, (0, 2 * i + 2)))).symm

/-- The slot–polarity pair the program reads is the one the gadget reads. -/
theorem readSp_eq (vs : List ℕ) (c : ClauseTy.denote) (j : Fin 3) :
    readSp vs c j.1 =
      ((occSlot vs (c.map litOf) j).1.1, (occSlot vs (c.map litOf) j).2) := by
  rw [readSp, occSlot, spOf, List.getElem?_map, List.getElem?_map]
  cases hc : c[j.1]?
  · rfl
  · rfl

/-- The polarity bit, as the program's conditional summand. -/
theorem ite_polarity (b : Bool) : (if b = true then 1 else 0) = b.toNat := by
  cases b <;> rfl

theorem linkList_eq (x : SatTy.denote) :
    linkList x = (linkTriples (vsOf x) (decodeCNF x)).map (btwNumTriple x) := by
  have hlen : (decodeCNF x).length = x.length := length_decodeCNF x
  have hentry : ∀ (i : Fin (decodeCNF x).length) (j : Fin 3),
      btwNumTriple x (btwOcc i j, btwCentre,
          btwLit ((occSlot (vsOf x) ((decodeCNF x)[i.1]'i.isLt) j).1,
            !(occSlot (vsOf x) ((decodeCNF x)[i.1]'i.isLt) j).2))
        = linkTripleOf (occNum (vsOf x) i.1 j.1)
            (readSp (vsOf x) (x[i.1]'(hlen ▸ i.isLt)) j.1) := by
    intro i j
    have hc : (decodeCNF x)[i.1]'i.isLt = (x[i.1]'(hlen ▸ i.isLt)).map litOf :=
      getElem_decodeCNF x i.1 i.isLt
    rw [hc, readSp_eq]
    set p := occSlot (vsOf x) ((x[i.1]'(hlen ▸ i.isLt)).map litOf) j with hpdef
    have e1 : (btwNum x).num (btwOcc i j) = occNum (vsOf x) i.1 j.1 := by
      have h0 : (btwNum x).num (btwOcc i j)
          = ((vsOf x).length + 1) * 2 + (i.1 * 3 + j.1) + 1 := rfl
      rw [occNum, occBase]
      omega
    have e2 : (btwNum x).num (btwLit (p.1, !p.2)) = 1 + 2 * p.1.1 + p.2.toNat := by
      have h0 : (btwNum x).num (btwLit (p.1, !p.2)) = p.1.1 * 2 + (!!p.2).toNat + 1 := rfl
      rw [Bool.not_not] at h0
      have h2 : p.2.toNat ≤ 1 := by cases p.2 <;> decide
      omega
    simp only [btwNumTriple, linkTripleOf, btwNum_centre, e1, e2, ite_polarity]
  have hblock : ∀ (i : Fin (decodeCNF x).length),
      (((List.finRange 3).map fun j ↦
          (btwOcc i j, btwCentre,
            btwLit ((occSlot (vsOf x) ((decodeCNF x)[i.1]'i.isLt) j).1,
              !(occSlot (vsOf x) ((decodeCNF x)[i.1]'i.isLt) j).2))).map (btwNumTriple x))
        = [linkTripleOf (occNum (vsOf x) i.1 0) (readSp (vsOf x) (x[i.1]'(hlen ▸ i.isLt)) 0),
            linkTripleOf (occNum (vsOf x) i.1 1) (readSp (vsOf x) (x[i.1]'(hlen ▸ i.isLt)) 1),
            linkTripleOf (occNum (vsOf x) i.1 2)
              (readSp (vsOf x) (x[i.1]'(hlen ▸ i.isLt)) 2)] := by
    intro i
    have h3 : (List.finRange 3) = [0, 1, 2] := by decide
    rw [List.map_map, h3]
    simp only [List.map_cons, List.map_nil, Function.comp_apply, List.cons.injEq, and_true]
    exact ⟨hentry i 0, hentry i 1, hentry i 2⟩
  rw [linkTriples, List.map_flatMap, List.flatMap_congr fun i _ ↦ hblock i]
  exact (flatMap_finRange_eq_zipIdx x (decodeCNF x).length hlen
    (fun c k ↦
      [linkTripleOf (occNum (vsOf x) k 0) (readSp (vsOf x) c 0),
        linkTripleOf (occNum (vsOf x) k 1) (readSp (vsOf x) c 1),
        linkTripleOf (occNum (vsOf x) k 2) (readSp (vsOf x) c 2)])).symm

theorem clauseList_eq (x : SatTy.denote) :
    clauseList x =
      (clauseTriples ((vsOf x).length + 1) (decodeCNF x).length).map (btwNumTriple x) := by
  have hlen : (decodeCNF x).length = x.length := length_decodeCNF x
  have hocc : ∀ (i : Fin (decodeCNF x).length) (j : Fin 3),
      (btwNum x).num (btwOcc i j) = occNum (vsOf x) i.1 j.1 := by
    intro i j
    have h0 : (btwNum x).num (btwOcc i j)
        = ((vsOf x).length + 1) * 2 + (i.1 * 3 + j.1) + 1 := rfl
    rw [occNum, occBase]
    omega
  have haux : ∀ i : Fin (decodeCNF x).length,
      (btwNum x).num (btwAux i) = auxNum (vsOf x) x.length i.1 := by
    intro i
    have h0 : (btwNum x).num (btwAux i)
        = ((vsOf x).length + 1) * 2 + ((decodeCNF x).length * 3 + i.1) + 1 := rfl
    rw [auxNum, occBase, ← hlen]
    omega
  have hblock : ∀ i : Fin (decodeCNF x).length,
      ([(btwOcc i 0, btwCentre, btwAux i), (btwOcc i 1, btwAux i, btwOcc i 2)].map
        (btwNumTriple x))
        = [(occNum (vsOf x) i.1 0, ((0 : ℕ), auxNum (vsOf x) x.length i.1)),
            (occNum (vsOf x) i.1 1,
              (auxNum (vsOf x) x.length i.1, occNum (vsOf x) i.1 2))] := by
    intro i
    simp only [List.map_cons, List.map_nil, btwNumTriple, btwNum_centre,
      hocc i 0, hocc i 1, hocc i 2, haux i]
    rfl
  rw [clauseTriples, List.map_flatMap, List.flatMap_congr fun i _ ↦ hblock i]
  exact (flatMap_finRange_eq_zipIdx x (decodeCNF x).length hlen
    (fun _ k ↦
      [(occNum (vsOf x) k 0, ((0 : ℕ), auxNum (vsOf x) x.length k)),
        (occNum (vsOf x) k 1, (auxNum (vsOf x) x.length k, occNum (vsOf x) k 2))])).symm

/-- A block map that ignores the position may drop the enumeration. -/
theorem map_zipIdx_fst {α β : Type*} (l : List α) (f : α → β) :
    l.zipIdx.map (fun q ↦ f q.1) = l.map f := by
  rw [zipIdx_eq_finRange l, List.map_map, ← map_finRange_getElem l f]
  rfl

theorem widthList_eq (x : SatTy.denote) :
    widthList x = (widthTriples (vsOf x) (decodeCNF x)).map (btwNumTriple x) := by
  have hlen : (decodeCNF x).length = x.length := length_decodeCNF x
  have hblock : ∀ i : Fin (decodeCNF x).length,
      ((if ((decodeCNF x)[i.1]'i.isLt).length = 3 then []
          else [((btwCentre, btwCentre, btwCentre) :
            BtwTriple ((vsOf x).length + 1) (decodeCNF x).length)]).map (btwNumTriple x))
        = (if (x[i.1]'(hlen ▸ i.isLt)).length = 3 then []
            else [((0 : ℕ), ((0 : ℕ), (0 : ℕ)))]) := by
    intro i
    have hc : ((decodeCNF x)[i.1]'i.isLt).length = (x[i.1]'(hlen ▸ i.isLt)).length := by
      rw [getElem_decodeCNF x i.1 i.isLt, List.length_map]
    rw [hc]
    by_cases h3 : (x[i.1]'(hlen ▸ i.isLt)).length = 3
    · rw [if_pos h3, if_pos h3, List.map_nil]
    · rw [if_neg h3, if_neg h3, List.map_cons, List.map_nil]
      rfl
  rw [widthTriples, List.map_flatMap, List.flatMap_congr fun i _ ↦ hblock i, widthList,
    ← map_zipIdx_fst x (fun c ↦ if c.length = 3 then [] else [((0 : ℕ), ((0 : ℕ), (0 : ℕ)))])]
  exact (flatMap_finRange_eq_zipIdx x (decodeCNF x).length hlen
    (fun c _ ↦ if c.length = 3 then [] else [((0 : ℕ), ((0 : ℕ), (0 : ℕ)))])).symm

/-- **The program's triples are the gadget's, numbered.** -/
theorem tripleList_eq (x : SatTy.denote) :
    tripleList x = (btwTriples (vsOf x) (decodeCNF x)).map (btwNumTriple x) := by
  rw [btwTriples, List.map_append, List.map_append, List.map_append, tripleList,
    pairList_eq, linkList_eq, clauseList_eq, widthList_eq]

/-- **The triples correspond**, one for one, across the element numbering. -/
theorem mem_triples_iff (x : SatTy.denote)
    (t : BtwTriple ((vsOf x).length + 1) (decodeCNF x).length) :
    t ∈ btwTriples (vsOf x) (decodeCNF x) ↔
      (btwEquiv x t.1, btwEquiv x t.2.1, btwEquiv x t.2.2)
        ∈ (decodeTripleSystem (btwSystemCode.eval x)).triples := by
  rw [mem_decodeTripleSystem_triples]
  have heval : (btwSystemCode.eval x).2 = tripleList x := triplesCode_eval x
  rw [heval, tripleList_eq]
  exact (List.mem_map_of_injective (btwNumTriple_injective x) (a := t)).symm

end BtwSystemCode

open BtwSystemCode

/-- **The bridged reduction**: `btwSystemCode` is a correct NAE3SAT →
BETWEENNESS reduction on concrete instances. -/
def nae3SatToBetweennessCertified :
    CertifiedReduction Concrete.NAE_SAT3 Concrete.BETWEENNESS where
  code := btwSystemCode
  correct x := by
    have hL : Concrete.NAE_SAT3 x ↔
        (∀ c ∈ decodeCNF x, c.length = 3) ∧ (decodeCNF x).NaeSatisfiable := Iff.rfl
    have h1 := exists_btw_iff_naeSatisfiable (vsOf x) (decodeCNF x) (mem_vsOf x)
    have h2 := exists_btw_iff_of_equiv (btwEquiv x) (mem_triples_iff x)
    exact hL.trans (h1.symm.trans h2)

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.NAE_SAT3 ⟶ᵣ Concrete.BETWEENNESS :=
  nae3SatToBetweennessCertified.toReduction

end Cert
end Hardness

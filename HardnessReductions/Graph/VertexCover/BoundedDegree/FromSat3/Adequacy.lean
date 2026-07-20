import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.VertexCover.BoundedDegree.FromSat3
import HardnessReductions.Graph.VertexCover.BoundedDegree.FromSat3.Code

/-!
# 3SAT → degree-bounded VERTEX COVER, certified

The bridged correctness of `sat3ToVcDeg3Code`. Cost and output-size bounds are
free (`Code.cost_size_le_polyBound`); what is proved here is that the program's
output decodes to a graph of maximum degree three having a cover within its
threshold exactly when the input formula is a yes-instance of 3SAT.

## The shape of the argument

The mathematical layer builds its graph on *tagged* vertex names — two circuit
vertices and one clause vertex per slot — and proves it correct there. A
concrete instance names vertices by *positions* of a vertex list. `vcIdx`
relates the two views and is exhibited here as a bijection onto those positions;
both the cover condition and the degree bound are invariant under such renamings
(`exists_vertexCover_iff_of_equiv`, `forall_degree_le_iff_of_equiv`), and that
is the whole bridge.

Slots are a rectangle, so the numbering is mixed-radix arithmetic and every
injectivity case is one `omega` — no sigma bijection, unlike the occurrence-
indexed gadgets.

## Family by family, as a `map`

The edge list is not matched entry by entry against the mathematical layer's:
each of the four families is shown to be *the image of its mathematical family
under the numbering* (`edgesCode_eval`), and membership then transfers in one
step because the numbering is injective. What makes this available is that both
layers iterate the same lists — the slot table is `allSlots` entry by entry
(`slotData_eval 3`), and the group keys are read off that table on both sides,
so `groupKeys_eval` is `slotKeys` verbatim rather than a fact about `cnfVars`.
-/

namespace Hardness
namespace Cert

open VcCode

namespace VcCode

/-! ## The vertex numbering

Three contiguous blocks: the `6p` circuit vertices, two per slot, then the `3p`
clause vertices. -/

/-- The slot number of a slot: `3i + t`. -/
def slotNum {φ : CNF ℕ} (s : Slot φ 3) : ℕ := 3 * s.1.1 + s.2.1

/-- The position of a gadget vertex. -/
def vcIdx (φ : CNF ℕ) : VcVtx φ → ℕ
  | Sum.inl (s, b) => 2 * slotNum s + (if b then 1 else 0)
  | Sum.inr s => 6 * φ.length + slotNum s

@[simp] theorem vcIdx_circVtx {φ : CNF ℕ} (s : Slot φ 3) (b : Bool) :
    vcIdx φ (circVtx φ s b) = 2 * slotNum s + (if b then 1 else 0) := rfl

@[simp] theorem vcIdx_clauseVtx {φ : CNF ℕ} (s : Slot φ 3) :
    vcIdx φ (clauseVtx φ s) = 6 * φ.length + slotNum s := rfl

theorem slotNum_lt {φ : CNF ℕ} (s : Slot φ 3) : slotNum s < 3 * φ.length := by
  have h1 := s.1.isLt
  have h2 := s.2.isLt
  unfold slotNum
  omega

theorem slotNum_inj {φ : CNF ℕ} {s s' : Slot φ 3} (h : slotNum s = slotNum s') : s = s' := by
  have h1 := s.2.isLt
  have h2 := s'.2.isLt
  unfold slotNum at h
  exact Prod.ext_iff.mpr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem vcIdx_lt {φ : CNF ℕ} (v : VcVtx φ) : vcIdx φ v < 9 * φ.length := by
  rcases vcVtx_cases v with ⟨s, b, rfl⟩ | ⟨s, rfl⟩
  · have := slotNum_lt s
    rw [vcIdx_circVtx]
    cases b <;> simp <;> omega
  · have := slotNum_lt s
    rw [vcIdx_clauseVtx]
    omega

/-- A number and a bit are recovered from `2n + bit`. -/
private theorem two_add_bit_inj {n n' : ℕ} {b b' : Bool}
    (h : 2 * n + (if b then 1 else 0) = 2 * n' + (if b' then 1 else 0)) : n = n' ∧ b = b' := by
  cases b <;> cases b' <;> simp at h ⊢ <;> omega

theorem vcIdx_inj {φ : CNF ℕ} : Function.Injective (vcIdx φ) := by
  intro v w h
  rcases vcVtx_cases v with ⟨s, b, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases vcVtx_cases w with ⟨s', b', rfl⟩ | ⟨s', rfl⟩ <;>
      simp only [vcIdx_circVtx, vcIdx_clauseVtx] at h
  · obtain ⟨hn, hb⟩ := two_add_bit_inj h
    rw [slotNum_inj hn, hb]
  · have h1 := slotNum_lt s
    exact absurd h (by cases b <;> simp <;> omega)
  · have h1 := slotNum_lt s'
    exact absurd h (by cases b' <;> simp <;> omega)
  · obtain rfl : s = s' := slotNum_inj (by omega)
    rfl

/-- The numbering, applied to both ends of an edge. -/
def idxPair (φ : CNF ℕ) (p : VcVtx φ × VcVtx φ) : ℕ × ℕ :=
  (vcIdx φ p.1, vcIdx φ p.2)

theorem mem_map_idxPair {φ : CNF ℕ} {L : List (VcVtx φ × VcVtx φ)} {u w : VcVtx φ} :
    (vcIdx φ u, vcIdx φ w) ∈ L.map (idxPair φ) ↔ (u, w) ∈ L := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hp, he⟩
    simp only [idxPair, Prod.mk.injEq] at he
    obtain rfl : a = u := vcIdx_inj he.1
    obtain rfl : b = w := vcIdx_inj he.2
    exact hp
  · exact fun h ↦ ⟨(u, w), h, rfl⟩

/-- The slot table's entry number is the slot number. -/
@[simp] theorem eNum_entryOf (x : SatTy.denote) (s : Slot (decodeCNF x) 3) :
    (eNum 3).eval (entryOf x s) = slotNum s := rfl

/-! ## The slot-local families -/

theorem vBase_eval (x : SatTy.denote) : vBase.eval x = 6 * (decodeCNF x).length := by
  have h : vBase.eval x = 2 * (3 * x.length) := rfl
  have h2 : (decodeCNF x).length = x.length := length_decodeCNF x
  rw [h, h2, ← Nat.mul_assoc]

theorem slotPass_eval (f : Code SlotEnvTy (.pair .nat .nat)) (x : SatTy.denote) :
    (slotPass f).eval x =
      (allSlots (decodeCNF x) 3).map fun s ↦ f.eval (6 * (decodeCNF x).length, entryOf x s) := by
  have h : (slotPass f).eval x = ((slotData 3).eval x).map fun e ↦ f.eval (vBase.eval x, e) := rfl
  rw [h, vBase_eval, slotData_eval 3, List.map_map]
  rfl

theorem slotEdges_eval (x : SatTy.denote) :
    (slotPass slotPairOf).eval x =
      ((allSlots (decodeCNF x) 3).map fun s ↦
        (circVtx (decodeCNF x) s true, circVtx (decodeCNF x) s false)).map
          (idxPair (decodeCNF x)) := by
  rw [slotPass_eval, List.map_map]
  rfl

theorem triangleEdges_eval (x : SatTy.denote) :
    (slotPass trianglePairOf).eval x =
      ((allSlots (decodeCNF x) 3).map fun s ↦
        (clauseVtx (decodeCNF x) s,
          clauseVtx (decodeCNF x) (s.1, finRotate 3 s.2))).map (idxPair (decodeCNF x)) := by
  rw [slotPass_eval, List.map_map]
  refine List.map_congr_left fun s _ ↦ ?_
  simp only [Function.comp_apply]
  have hL : trianglePairOf.eval (6 * (decodeCNF x).length, entryOf x s) =
      (6 * (decodeCNF x).length + slotNum s,
        6 * (decodeCNF x).length + 3 * s.1.1 +
          if s.2.1 + 1 = 3 then 0 else s.2.1 + 1) := by
    have h : trianglePairOf.eval (6 * (decodeCNF x).length, entryOf x s) =
        (6 * (decodeCNF x).length + (eNum 3).eval (entryOf x s),
          6 * (decodeCNF x).length + 3 * s.1.1 +
            if decide (s.2.1 + 1 = 3) = true then 0 else s.2.1 + 1) := rfl
    rw [h, eNum_entryOf]
    by_cases hc : s.2.1 + 1 = 3
    · rw [if_pos (decide_eq_true hc), if_pos hc]
    · rw [if_neg (by simp [hc]), if_neg hc]
  rw [hL]
  have hR : idxPair (decodeCNF x)
      (clauseVtx (decodeCNF x) s, clauseVtx (decodeCNF x) (s.1, finRotate 3 s.2)) =
      (6 * (decodeCNF x).length + slotNum s,
        6 * (decodeCNF x).length + (3 * s.1.1 + (finRotate 3 s.2).1)) := rfl
  rw [hR, val_finRotate]
  refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
  simp only []
  omega

theorem connEdges_eval (x : SatTy.denote) :
    (slotPass connPairOf).eval x =
      ((allSlots (decodeCNF x) 3).map fun s ↦
        (circVtx (decodeCNF x) s (slotPol (decodeCNF x) s),
          clauseVtx (decodeCNF x) s)).map (idxPair (decodeCNF x)) := by
  rw [slotPass_eval, List.map_map]
  refine List.map_congr_left fun s _ ↦ ?_
  simp only [Function.comp_apply]
  have hL : connPairOf.eval (6 * (decodeCNF x).length, entryOf x s) =
      (2 * slotNum s + (if slotPol (decodeCNF x) s then 1 else 0),
        6 * (decodeCNF x).length + slotNum s) := rfl
  rw [hL]
  rfl

/-! ## The circuits -/

theorem groupKeep_eval (x : SatTy.denote) (u : ℕ) (s : Slot (decodeCNF x) 3) :
    groupKeep.eval (u, entryOf x s) = decide (slotVar? (decodeCNF x) s = some u) := by
  have h : groupKeep.eval (u, entryOf x s) =
      ((slotLit? (decodeCNF x) s).isSome &&
        decide ((((slotLit? (decodeCNF x) s).map Literal.var).getD 0) = u)) := rfl
  rw [h, slotVar?]
  cases hc : slotLit? (decodeCNF x) s <;> simp

theorem groupNums_eval (x : SatTy.denote) (u : ℕ) :
    groupNums.eval ((slotData 3).eval x, u) = (slotsOf (decodeCNF x) 3 u).map slotNum := by
  have h : groupNums.eval ((slotData 3).eval x, u) =
      (((slotData 3).eval x).filter fun e ↦ groupKeep.eval (u, e)).map
        (fun e ↦ (eNum 3).eval e) := by
    have h1 : groupNums.eval ((slotData 3).eval x, u) =
        ((Code.filterEnv groupKeep).eval (u, (slotData 3).eval x)).map
          (fun e ↦ (eNum 3).eval e) := rfl
    rw [h1, filterEnv_eval]
  rw [h, slotData_eval 3, List.filter_map, List.map_map, slotsOf]
  refine congrArg (List.map _) (List.filter_congr fun s _ ↦ ?_)
  rw [Function.comp_apply, groupKeep_eval]

/-- Splitting a `filterMap` into a filter and a map: what the program does, the
optional value's `isSome` deciding the filter and its `getD` doing the map. -/
theorem filterMap_eq_map_filter {α β : Type*} (g : α → Option β) (d : β) (l : List α) :
    l.filterMap g = (l.filter fun a ↦ (g a).isSome).map fun a ↦ (g a).getD d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases hg : g a with
    | none => simp [ih]
    | some b => simp [hg, ih]

theorem groupKeys_eval (x : SatTy.denote) : groupKeys.eval x = slotKeys (decodeCNF x) 3 := by
  have h : groupKeys.eval x =
      (Code.dedupBy .natEq).eval
        ((((slotData 3).eval x).filter fun e ↦ eFound.eval e).map fun e ↦ eVar.eval e) := rfl
  rw [h, dedupBy_eval (fun a b ↦ rfl), slotData_eval 3, List.filter_map, List.map_map, slotKeys,
    filterMap_eq_map_filter (slotVar? (decodeCNF x)) 0]
  refine congrArg List.dedup ?_
  have hpred : ((fun e ↦ eFound.eval e) ∘ entryOf x)
      = fun s : Slot (decodeCNF x) 3 ↦ (slotVar? (decodeCNF x) s).isSome := by
    funext s
    have h1 : ((fun e ↦ eFound.eval e) ∘ entryOf x) s = (slotLit? (decodeCNF x) s).isSome := rfl
    rw [h1, slotVar?]
    cases slotLit? (decodeCNF x) s <;> rfl
  rw [hpred]
  rfl

/-! ## The circuits, chained -/

/-- Reading a list at equal indices. -/
private theorem getElem_congr {α : Type*} {l : List α} {a b : ℕ} (h : a = b)
    {ha : a < l.length} {hb : b < l.length} : l[a]'ha = l[b]'hb := by
  subst h
  rfl

/-- **The chaining pass**, on any list: the `k`-th link joins twice the `k`-th
member to twice its cyclic successor plus one, the successor index being the one
`val_finRotate` computes. -/
theorem linkPass_eval {α : Type} (os : List α) (f : α → ℕ) :
    (os.map f).zipIdx.map (fun q ↦ linkPairOf.eval (os.map f, q))
      = List.ofFn fun i : Fin os.length ↦
          (2 * f (os[i.1]'i.isLt),
            2 * f (os[(finRotate os.length i).1]'(finRotate os.length i).isLt) + 1) := by
  have hml : (os.map f).length = os.length := List.length_map ..
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
  have hk : k < os.length := by simpa using hk2
  have hkm : k < (os.map f).length := by omega
  have hsucc : (if 0 + k + 1 = (os.map f).length then 0 else 0 + k + 1) < (os.map f).length := by
    rw [hml]
    split <;> omega
  rw [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn]
  have hLk : linkPairOf.eval (os.map f, ((os.map f)[k]'hkm, 0 + k))
      = (2 * (os.map f)[k]'hkm,
          2 * linkNext.eval (os.map f, ((os.map f)[k]'hkm, 0 + k)) + 1) := rfl
  have hnext : linkNext.eval (os.map f, ((os.map f)[k]'hkm, 0 + k))
      = (os.map f)[if 0 + k + 1 = (os.map f).length then 0 else 0 + k + 1]'hsucc := by
    have h : linkNext.eval (os.map f, ((os.map f)[k]'hkm, 0 + k))
        = (Code.listNth.eval (os.map f,
            if decide (0 + k + 1 = (os.map f).length) = true then 0 else 0 + k + 1)).sum := rfl
    rw [h]
    by_cases hc : k + 1 = os.length
    · have hc' : 0 + k + 1 = (os.map f).length := by omega
      rw [if_pos (decide_eq_true hc'), listNth_eval (show 0 < (os.map f).length by omega)]
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      exact getElem_congr (if_pos hc').symm
    · have hc' : ¬(0 + k + 1 = (os.map f).length) := by omega
      rw [if_neg (by simp only [decide_eq_true_eq]; exact hc'),
        listNth_eval (show 0 + k + 1 < (os.map f).length by omega)]
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      exact getElem_congr (if_neg hc').symm
  have hrot : (finRotate os.length ⟨k, hk⟩).1
      = if 0 + k + 1 = (os.map f).length then 0 else 0 + k + 1 := by
    rw [val_finRotate, hml]
    simp only [Nat.zero_add]
  rw [hLk, hnext, List.getElem_map, List.getElem_map]
  refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
  simp only []
  exact congrArg (fun m ↦ 2 * f m + 1) (getElem_congr hrot.symm)

theorem groupBlock_eval (x : SatTy.denote) (u : ℕ) :
    groupBlock.eval ((slotData 3).eval x, u)
      = (linkBlock (decodeCNF x) u).map (idxPair (decodeCNF x)) := by
  have hL : groupBlock.eval ((slotData 3).eval x, u)
      = ((slotsOf (decodeCNF x) 3 u).map slotNum).zipIdx.map
          (fun q ↦ linkPairOf.eval ((slotsOf (decodeCNF x) 3 u).map slotNum, q)) := by
    have h : groupBlock.eval ((slotData 3).eval x, u) =
        (groupNums.eval ((slotData 3).eval x, u)).zipIdx.map
          (fun q ↦ linkPairOf.eval (groupNums.eval ((slotData 3).eval x, u), q)) := rfl
    rw [h, groupNums_eval]
  rw [hL, linkPass_eval, linkBlock, List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  rfl

theorem linkEdges_eval (x : SatTy.denote) :
    linkEdges.eval x
      = ((slotKeys (decodeCNF x) 3).flatMap (linkBlock (decodeCNF x))).map
          (idxPair (decodeCNF x)) := by
  have h : linkEdges.eval x =
      ((groupKeys.eval x).map fun u ↦ groupBlock.eval ((slotData 3).eval x, u)).flatten := rfl
  rw [h, groupKeys_eval, List.flatMap_def, List.map_flatten, List.map_map]
  exact congrArg List.flatten (List.map_congr_left fun u _ ↦ groupBlock_eval x u)

/-! ## The edge list is the edge list, numbered -/

/-- **Every family is the image of its mathematical family under the
numbering.** Membership then transfers in one step, the numbering being
injective. -/
theorem edgesCode_eval (x : SatTy.denote) :
    edgesCode.eval x = (vcEdges (decodeCNF x)).map (idxPair (decodeCNF x)) := by
  have h : edgesCode.eval x = (slotPass slotPairOf).eval x ++ (linkEdges.eval x ++
      ((slotPass trianglePairOf).eval x ++ (slotPass connPairOf).eval x)) := rfl
  rw [h, slotEdges_eval, linkEdges_eval, triangleEdges_eval, connEdges_eval, vcEdges,
    List.map_append, List.map_append, List.map_append]

/-! ## The vertex list and the threshold -/

theorem length_slotUnits (x : SatTy.denote) : (slotUnits.eval x).length = 3 * x.length := by
  have key : ∀ l : SatTy.denote,
      ((l.map fun _ ↦ ([0, 0, 0] : List ℕ)).flatten).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  exact key x

/-- The vertex list has exactly as many positions as the gadget has vertices —
the count that upgrades the numbering to a bijection. -/
theorem length_vertsCode (x : SatTy.denote) :
    (vertsCode.eval x).length = 9 * (decodeCNF x).length := by
  have h : vertsCode.eval x = (slotUnits.eval x ++ slotUnits.eval x) ++ slotUnits.eval x := rfl
  have hs := length_slotUnits x
  rw [h, List.length_append, List.length_append, hs, length_decodeCNF]
  omega

theorem thresholdCode_eval (x : SatTy.denote) :
    thresholdCode.eval x = vcThreshold (decodeCNF x) := by
  have h : thresholdCode.eval x =
      if (widthsOkTest 3).eval x = true then 5 * x.length else 5 * x.length - 1 := rfl
  by_cases hw : WidthsOk (decodeCNF x) 3
  · rw [h, if_pos ((widthsOkTest_eval 3 x).mpr hw), vcThreshold, if_pos hw, length_decodeCNF]
  · rw [h, if_neg (fun hc ↦ hw ((widthsOkTest_eval 3 x).mp hc)), vcThreshold, if_neg hw,
      length_decodeCNF]

/-! ## The coordinate bijection -/

/-- The numbering, as a bijection onto the positions of the vertex list.
Noncomputable only because `Equiv.ofBijective` is: proof-layer apparatus, not
part of the certified program. -/
noncomputable def vcEquivFin (φ : CNF ℕ) : VcVtx φ ≃ Fin (9 * φ.length) :=
  Equiv.ofBijective (fun u ↦ (⟨vcIdx φ u, vcIdx_lt u⟩ : Fin (9 * φ.length)))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ vcIdx_inj (congrArg Fin.val h), by rw [card_vcVtx, Fintype.card_fin]⟩)

theorem vcEquivFin_val (φ : CNF ℕ) (u : VcVtx φ) :
    ((vcEquivFin φ u : Fin (9 * φ.length)) : ℕ) = vcIdx φ u := rfl

/-- The gadget graph and the decoded output graph have the same adjacencies,
along any bijection realizing the numbering. Both are list-presented, so this is
the master edge lemma plus the injectivity of the numbering. -/
theorem vcGraph_adj_iff_decode (x : SatTy.denote)
    (E : VcVtx (decodeCNF x) ≃ Fin (sat3ToVcDeg3Code.eval x).1.length)
    (hval : ∀ u, ((E u : Fin (sat3ToVcDeg3Code.eval x).1.length) : ℕ) = vcIdx (decodeCNF x) u)
    (u w : VcVtx (decodeCNF x)) :
    (vcGraph (decodeCNF x)).Adj u w ↔
      (decodeGraph (sat3ToVcDeg3Code.eval x)).G.Adj (E u) (E w) := by
  have hedges : (sat3ToVcDeg3Code.eval x).2.1 = edgesCode.eval x := rfl
  rw [vcGraph, ofEdgeList_adj, decodeGraph_adj, hedges, edgesCode_eval]
  constructor
  · rintro ⟨hne, hor⟩
    refine ⟨fun hc ↦ hne (E.injective hc), ?_⟩
    rw [hval, hval]
    rcases hor with hm | hm
    · exact Or.inl (mem_map_idxPair.mpr hm)
    · exact Or.inr (mem_map_idxPair.mpr hm)
  · rintro ⟨hne, hor⟩
    rw [hval, hval] at hor
    refine ⟨fun hc ↦ hne (by rw [hc]), ?_⟩
    rcases hor with hm | hm
    · exact Or.inl (mem_map_idxPair.mp hm)
    · exact Or.inr (mem_map_idxPair.mp hm)

end VcCode

open VcCode in
/-- **3SAT reduces to degree-bounded VERTEX COVER, certifiedly.** The program's
output decodes to a graph of maximum degree three that has a cover within its
threshold exactly when the input formula is a yes-instance of 3SAT.

The degree bound is not part of the equivalence: it holds of every output,
junk included, and is transported across the numbering once. -/
def sat3ToVcDeg3Certified :
    CertifiedReduction Concrete.SAT3 Concrete.VERTEX_COVER_DEG3 where
  code := sat3ToVcDeg3Code
  correct x := by
    have hN : 9 * (decodeCNF x).length = (sat3ToVcDeg3Code.eval x).1.length :=
      (length_vertsCode x).symm
    set E : VcVtx (decodeCNF x) ≃ Fin (sat3ToVcDeg3Code.eval x).1.length :=
      (vcEquivFin (decodeCNF x)).trans (finCongr hN) with hE
    have hadj := vcGraph_adj_iff_decode x E (fun _ ↦ rfl)
    have hk : (decodeGraph (sat3ToVcDeg3Code.eval x)).k = vcThreshold (decodeCNF x) :=
      thresholdCode_eval x
    have hdeg : ∀ v : (decodeGraph (sat3ToVcDeg3Code.eval x)).V,
        (decodeGraph (sat3ToVcDeg3Code.eval x)).G.degree v ≤ 3 :=
      (forall_degree_le_iff_of_equiv E hadj 3).mp (degree_vcGraph_le _)
    have hcover := exists_vertexCover_iff_of_equiv E hadj (vcThreshold (decodeCNF x))
    rw [Concrete.vertexCoverDeg3_iff, hk]
    constructor
    · intro h
      exact ⟨hdeg, hcover.mp ((exists_vertexCover_vcGraph_iff _).mpr h)⟩
    · intro h
      exact (exists_vertexCover_vcGraph_iff _).mp (hcover.mpr h.2)

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.SAT3 ⟶ᵣ Concrete.VERTEX_COVER_DEG3 := sat3ToVcDeg3Certified.toReduction

end Cert
end Hardness

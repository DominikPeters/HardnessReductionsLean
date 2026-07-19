import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Colorability3.FromSat
import HardnessReductions.Graph.Colorability3.FromSat.Code

/-!
# SAT → 3-colorability, certified

The bridged correctness of `satToColorCode`. Cost and output-size bounds are
free (`Code.cost_size_le_polyBound`); what is proved here is that the program's
output decodes to a 3-colourable graph exactly when the input formula is
satisfiable.

## The shape of the argument

The mathematical layer builds its graph on *tagged* vertex names — `ColVtx`,
a sum of the palette, the variable slots and the OR components — and proves it
correct there (`satisfiable_iff_colorable`, parametric in the variable list, so
the certificate may supply the list its own deduplication produces). A concrete
instance names vertices by *positions* of a vertex list. `colIdx` relates the
two views, and is exhibited here as a **bijection** onto those positions;
colourability is invariant under such renamings (`colorable_iff_of_equiv`), and
that is the whole bridge.

Two blocks of the numbering are laid out by plain arithmetic. The third is
indexed by literal occurrences, which form a *sigma* of `Fin`s rather than a
rectangle — clauses have different widths — so the mixed-radix trick of
`Sets/Matching3D` does not apply. mathlib's `finSigmaFinEquiv` is exactly the
bijection wanted, and `occPosList_getElem?_finSigma` (in
`Logic/Sat/Encoding.lean`) says the program's occurrence list agrees with it.
-/

namespace Hardness
namespace Cert

open SatColorCode

namespace SatColorCode

/-! ## The vertex numbering

Positions in three contiguous blocks: palette, variable slots, OR components.
Contiguity is what makes the numbering injective by arithmetic alone — each
block's bounds separate it from the others. -/

/-- The number of literal occurrences of a formula, in the `Finset.sum` shape
`finSigmaFinEquiv`'s target carries. -/
def occCount (φ : CNF ℕ) : ℕ := ∑ i : Fin φ.length, (φ[i.1]'i.isLt).length

theorem occCount_eq (φ : CNF ℕ) :
    occCount φ = ∑ i : Fin φ.length, (φ[i.1]'i.isLt).length := rfl

/-- The number of vertices: four palette vertices, two per variable slot, three
per occurrence. -/
def vertCount (φ : CNF ℕ) (vs : List ℕ) : ℕ :=
  4 + 2 * (vs.length + 1) + 3 * occCount φ

/-- The occurrence number of `o`: its position in the flattened occurrence
list, which is what mathlib's canonical bijection out of a sigma of `Fin`s
computes. -/
def occNum {φ : CNF ℕ} (o : φ.Occ) : ℕ := (finSigmaFinEquiv o : ℕ)

theorem occNum_lt {φ : CNF ℕ} (o : φ.Occ) : occNum o < occCount φ :=
  (finSigmaFinEquiv o).isLt

theorem occNum_inj {φ : CNF ℕ} : Function.Injective (occNum (φ := φ)) :=
  fun _ _ h ↦ finSigmaFinEquiv.injective (Fin.ext h)

/-- Within a clause the occurrence numbering steps by one — occurrences are
laid out clause by clause, position by position. This is what lets the chain
edge name the previous occurrence as the previous *number*, with no prefix-sum
scan. -/
theorem occNum_succ {φ : CNF ℕ} (i : Fin φ.length) (j : ℕ)
    (hj : j + 1 < (φ[i.1]'i.isLt).length) :
    occNum (⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ : φ.Occ) + 1
      = occNum (⟨i, ⟨j + 1, hj⟩⟩ : φ.Occ) := by
  simp only [occNum, finSigmaFinEquiv_apply]
  omega

/-- The position of a vertex of the gadget. -/
def colIdx {φ : CNF ℕ} {vs : List ℕ} : ColVtx φ vs → ℕ
  | Sum.inl i => i.val
  | Sum.inr (Sum.inl (k, b)) => varN k.val b
  | Sum.inr (Sum.inr (o, r)) => gadN vs.length (occNum o) r.val

@[simp] theorem colIdx_palVtx {φ : CNF ℕ} {vs : List ℕ} (i : Fin 4) :
    colIdx (palVtx φ vs i) = i.val := rfl

@[simp] theorem colIdx_varVtx {φ : CNF ℕ} {vs : List ℕ} (k : Fin (vs.length + 1)) (b : Bool) :
    colIdx (varVtx φ vs k b) = varN k.val b := rfl

@[simp] theorem colIdx_gadVtx {φ : CNF ℕ} {vs : List ℕ} (o : φ.Occ) (r : Fin 3) :
    colIdx (gadVtx φ vs o r) = gadN vs.length (occNum o) r.val := rfl

/-! ### Block bounds

The three blocks occupy `[0, 4)`, `[4, 4 + 2(nv+1))` and the rest. Every
injectivity case below is one `omega` away from these. -/

@[simp] theorem varN_true (k : ℕ) : varN k true = 4 + 2 * k + 1 := rfl

@[simp] theorem varN_false (k : ℕ) : varN k false = 4 + 2 * k := rfl

theorem gadN_eq (nv g r : ℕ) : gadN nv g r = 4 + 2 * (nv + 1) + 3 * g + r := rfl

theorem varN_bounds (k : ℕ) (b : Bool) :
    4 + 2 * k ≤ varN k b ∧ varN k b < 4 + 2 * k + 2 := by
  cases b <;> simp

theorem varN_ge (k : ℕ) (b : Bool) : 4 ≤ varN k b := by
  have := (varN_bounds k b).1; omega

theorem varN_lt {k n : ℕ} (h : k < n) (b : Bool) : varN k b < 4 + 2 * n := by
  have := (varN_bounds k b).2; omega

theorem varN_inj {k₁ k₂ : ℕ} {b₁ b₂ : Bool} (h : varN k₁ b₁ = varN k₂ b₂) :
    k₁ = k₂ ∧ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega

theorem gadN_ge (nv g r : ℕ) : 4 + 2 * (nv + 1) ≤ gadN nv g r := by
  rw [gadN_eq]; omega

theorem gadN_lt (nv : ℕ) {g r ne : ℕ} (hg : g < ne) (hr : r < 3) :
    gadN nv g r < 4 + 2 * (nv + 1) + 3 * ne := by
  rw [gadN_eq]; omega

theorem gadN_inj {nv g₁ g₂ r₁ r₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (h : gadN nv g₁ r₁ = gadN nv g₂ r₂) : g₁ = g₂ ∧ r₁ = r₂ := by
  rw [gadN_eq, gadN_eq] at h
  omega

/-- Every vertex numbers below the vertex count. -/
theorem colIdx_lt {φ : CNF ℕ} {vs : List ℕ} (u : ColVtx φ vs) :
    colIdx u < vertCount φ vs := by
  have hv : vertCount φ vs = 4 + 2 * (vs.length + 1) + 3 * occCount φ := rfl
  rcases u with i | ⟨k, b⟩ | ⟨o, r⟩
  · have h : colIdx (Sum.inl i : ColVtx φ vs) = i.val := rfl
    have := i.isLt
    omega
  · have h : colIdx (Sum.inr (Sum.inl (k, b)) : ColVtx φ vs) = varN k.val b := rfl
    have hlt := varN_lt k.isLt b
    omega
  · have h : colIdx (Sum.inr (Sum.inr (o, r)) : ColVtx φ vs)
        = gadN vs.length (occNum o) r.val := rfl
    have hlt := gadN_lt vs.length (occNum_lt o) r.isLt
    omega

/-- **The numbering is injective.** Distinct blocks are separated by the block
bounds; within a block the arithmetic has a bounded last digit. -/
theorem colIdx_inj {φ : CNF ℕ} {vs : List ℕ} :
    Function.Injective (colIdx (φ := φ) (vs := vs)) := by
  rintro (i₁ | ⟨k₁, b₁⟩ | ⟨o₁, r₁⟩) (i₂ | ⟨k₂, b₂⟩ | ⟨o₂, r₂⟩) h <;>
    simp only [colIdx] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · exact absurd h (by have := i₁.isLt; have := varN_ge k₂.val b₂; omega)
  · exact absurd h (by have := i₁.isLt; have := gadN_ge vs.length (occNum o₂) r₂.val; omega)
  · exact absurd h (by have := i₂.isLt; have := varN_ge k₁.val b₁; omega)
  · obtain ⟨hk, hb⟩ := varN_inj h
    subst hb
    exact congrArg (fun k ↦ Sum.inr (Sum.inl (k, b₁))) (Fin.ext hk)
  · exact absurd h
      (by have := varN_lt k₁.isLt b₁; have := gadN_ge vs.length (occNum o₂) r₂.val; omega)
  · exact absurd h (by have := i₂.isLt; have := gadN_ge vs.length (occNum o₁) r₁.val; omega)
  · exact absurd h
      (by have := varN_lt k₂.isLt b₂; have := gadN_ge vs.length (occNum o₁) r₁.val; omega)
  · obtain ⟨hg, hr⟩ := gadN_inj r₁.isLt r₂.isLt h
    rw [occNum_inj hg]
    exact congrArg (fun r ↦ Sum.inr (Sum.inr (o₂, r))) (Fin.ext hr)


/-! ## What the program computes

One `_eval` lemma per list the program builds, turning each into plain list
operations, and one membership characterization per edge family. -/

/-- Membership in a flattened map, the shape every family below has. -/
private theorem mem_map_flatten {α β : Type*} (L : List α) (f : α → List β) (p : β) :
    p ∈ (L.map f).flatten ↔ ∃ a ∈ L, p ∈ f a := by simp

theorem slotUnits_eval (x : SatTy.denote) : slotUnits.eval x = vsOf x ++ [0] := by
  have h : slotUnits.eval x = varsCode.eval x ++ [0] := rfl
  rw [h, varsCode_eval]

theorem length_slotUnits (x : SatTy.denote) :
    (slotUnits.eval x).length = (vsOf x).length + 1 := by
  rw [slotUnits_eval, List.length_append, List.length_singleton]

theorem occUnits_eval (x : SatTy.denote) :
    occUnits.eval x = (occPosList x).map fun _ ↦ 0 := rfl

theorem length_occUnits (x : SatTy.denote) :
    (occUnits.eval x).length = occCount (decodeCNF x) := by
  rw [occUnits_eval, List.length_map, length_occPosList_eq_sum, ← occCount_eq]

/-- The vertex list has exactly as many positions as the gadget has vertices —
the count that upgrades the numbering to a bijection. -/
theorem length_vertsCode (x : SatTy.denote) :
    (vertsCode.eval x).length = vertCount (decodeCNF x) (vsOf x) := by
  have h : vertsCode.eval x =
      [0, 0, 0, 0] ++ ((slotUnits.eval x ++ slotUnits.eval x) ++
        (occUnits.eval x ++ (occUnits.eval x ++ occUnits.eval x))) := rfl
  have hv : vertCount (decodeCNF x) (vsOf x)
      = 4 + 2 * ((vsOf x).length + 1) + 3 * occCount (decodeCNF x) := rfl
  have hs := length_slotUnits x
  have ho := length_occUnits x
  rw [h, hv]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-! ### The occurrence pass, entry by entry -/

theorem gadAt_eval (r : ℕ) (vs : List ℕ) (q : EOccPosTy.denote) :
    (gadAt r).eval (vs, q) = gadN vs.length q.2 r := rfl

theorem litPos_eval (vs : List ℕ) (q : EOccPosTy.denote) :
    litPos.eval (vs, q) = varN (varSlot vs q.1.2.2.1).1 q.1.2.2.2 := by
  have h : litPos.eval (vs, q)
      = 4 + 2 * slotOfCode.eval (vs, q.1.2.2.1) + (if q.1.2.2.2 = true then 1 else 0) := rfl
  rw [h, slotOfCode_eval]
  cases q.1.2.2.2 <;> simp

theorem chainSrc_eval (vs : List ℕ) (q : EOccPosTy.denote) :
    chainSrc.eval (vs, q) = if q.1.1.2 = 0 then 3 else gadN vs.length (q.2 - 1) 2 := by
  have h : chainSrc.eval (vs, q)
      = if decide (q.1.1.2 = 0) = true then 3 else gadN vs.length (q.2 - 1) 2 := rfl
  rw [h]
  by_cases hj : q.1.1.2 = 0
  · rw [if_pos (decide_eq_true hj), if_pos hj]
  · rw [if_neg (by simp [hj]), if_neg hj]

theorem isLastTest_eval_true (vs : List ℕ) (q : EOccPosTy.denote) :
    isLastTest.eval (vs, q) = true ↔ q.1.1.2 + 1 = q.1.2.1 := by
  have h : isLastTest.eval (vs, q) = decide (q.1.1.2 + 1 = q.1.2.1) := rfl
  rw [h, decide_eq_true_iff]

theorem occEdgeBlock_eval (vs : List ℕ) (q : EOccPosTy.denote) :
    occEdgeBlock.eval (vs, q) =
      [(gadN vs.length q.2 0, gadN vs.length q.2 1),
        (gadN vs.length q.2 0, gadN vs.length q.2 2),
        (gadN vs.length q.2 1, gadN vs.length q.2 2),
        (gadN vs.length q.2 2, 2),
        (varN (varSlot vs q.1.2.2.1).1 q.1.2.2.2, gadN vs.length q.2 1),
        (if q.1.1.2 = 0 then 3 else gadN vs.length (q.2 - 1) 2, gadN vs.length q.2 0)] := by
  have h : occEdgeBlock.eval (vs, q) =
      [((gadAt 0).eval (vs, q), (gadAt 1).eval (vs, q)),
        ((gadAt 0).eval (vs, q), (gadAt 2).eval (vs, q)),
        ((gadAt 1).eval (vs, q), (gadAt 2).eval (vs, q)),
        ((gadAt 2).eval (vs, q), 2),
        (litPos.eval (vs, q), (gadAt 1).eval (vs, q)),
        (chainSrc.eval (vs, q), (gadAt 0).eval (vs, q))] := rfl
  rw [h, litPos_eval, chainSrc_eval]
  rfl

/-! ### The occurrence list is the occurrence set, numbered -/

/-- The entry the program's occurrence list holds for `o`. -/
def occEntry (x : SatTy.denote) (o : (decodeCNF x).Occ) : EOccPosTy.denote :=
  (((o.1.val, o.2.val),
      (((decodeCNF x)[o.1.1]'o.1.isLt).length,
        (((decodeCNF x).occLit o).var, ((decodeCNF x).occLit o).polarity))),
    occNum o)

/-- Every number below the count is some occurrence's. -/
theorem occNum_surj {φ : CNF ℕ} {g : ℕ} (hg : g < occCount φ) :
    ∃ o : φ.Occ, occNum o = g := by
  refine ⟨finSigmaFinEquiv.symm ⟨g, hg⟩, ?_⟩
  rw [occNum, Equiv.apply_symm_apply]

/-- **The occurrence list is faithful**: its enumerated entries are exactly the
occurrences of the decoded formula, each carrying its own data. -/
theorem mem_occPosList_zipIdx (x : SatTy.denote) (q : EOccPosTy.denote) :
    q ∈ (occPosList x).zipIdx ↔ ∃ o : (decodeCNF x).Occ, q = occEntry x o := by
  constructor
  · intro hq
    rw [List.mem_zipIdx_iff_getElem?] at hq
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hq
    have hlt' : q.2 < occCount (decodeCNF x) := by
      rw [occCount_eq, ← length_occPosList_eq_sum]; exact hlt
    obtain ⟨o, ho⟩ := occNum_surj hlt'
    refine ⟨o, ?_⟩
    have hkey := occPosList_getElem?_finSigma x o
    rw [show ((finSigmaFinEquiv o : Fin _) : ℕ) = q.2 from ho] at hkey
    exact Prod.ext (Option.some_injective _ (hq.symm.trans hkey)) ho.symm
  · rintro ⟨o, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    exact occPosList_getElem?_finSigma x o

/-! ### The five edge families -/

theorem mem_palEdges_eval (x : SatTy.denote) (p : ℕ × ℕ) :
    p ∈ palEdges.eval x ↔ p ∈ [((0 : ℕ), (1 : ℕ)), (0, 2), (1, 2), (3, 0), (3, 2)] :=
  Iff.rfl

theorem mem_slotEdges_eval (x : SatTy.denote) (p : ℕ × ℕ) :
    p ∈ slotEdges.eval x ↔ ∃ k < (vsOf x).length + 1,
      p = (varN k true, varN k false) ∨ p = (varN k true, 2) ∨ p = (varN k false, 2) := by
  have h : slotEdges.eval x =
      ((Code.indices.eval (slotUnits.eval x)).map fun k ↦ slotEdgeBlock.eval k).flatten := rfl
  rw [h, indices_eval, length_slotUnits, mem_map_flatten]
  have hblock : ∀ k : ℕ, slotEdgeBlock.eval k =
      [(varN k true, varN k false), (varN k true, 2), (varN k false, 2)] := fun _ ↦ rfl
  simp only [hblock, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]

theorem mem_occEdges_eval (x : SatTy.denote) (p : ℕ × ℕ) :
    p ∈ occEdges.eval x ↔
      ∃ o : (decodeCNF x).Occ, p ∈ occEdgeBlock.eval (vsOf x, occEntry x o) := by
  have h : occEdges.eval x =
      (((occPosList x).zipIdx).map fun q ↦ occEdgeBlock.eval (vsOf x, q)).flatten := by
    have h0 : occEdges.eval x =
        (((occPos.eval x).zipIdx).map fun q ↦
          occEdgeBlock.eval (varsCode.eval x, q)).flatten := rfl
    rw [h0, varsCode_eval, occPos_eval]
  rw [h, mem_map_flatten]
  constructor
  · rintro ⟨q, hq, hp⟩
    obtain ⟨o, rfl⟩ := (mem_occPosList_zipIdx x q).mp hq
    exact ⟨o, hp⟩
  · rintro ⟨o, hp⟩
    exact ⟨occEntry x o, (mem_occPosList_zipIdx x _).mpr ⟨o, rfl⟩, hp⟩

theorem mem_lastEdges_eval (x : SatTy.denote) (p : ℕ × ℕ) :
    p ∈ lastEdges.eval x ↔ ∃ o : (decodeCNF x).Occ,
      o.2.val + 1 = ((decodeCNF x)[o.1.1]'o.1.isLt).length ∧
        p = (gadN (vsOf x).length (occNum o) 2, 1) := by
  have h : lastEdges.eval x =
      (Code.filterMapEnv isLastTest (.pair (gadAt 2) (.const .nat 1))).eval
        (vsOf x, (occPosList x).zipIdx) := by
    have h0 : lastEdges.eval x =
        (Code.filterMapEnv isLastTest (.pair (gadAt 2) (.const .nat 1))).eval
          (varsCode.eval x, (occPos.eval x).zipIdx) := rfl
    rw [h0, varsCode_eval, occPos_eval]
  rw [h, mem_filterMapEnv_eval]
  constructor
  · rintro ⟨q, hq, htest, hval⟩
    obtain ⟨o, rfl⟩ := (mem_occPosList_zipIdx x q).mp hq
    exact ⟨o, (isLastTest_eval_true _ _).mp htest, hval.symm⟩
  · rintro ⟨o, hlast, rfl⟩
    exact ⟨occEntry x o, (mem_occPosList_zipIdx x _).mpr ⟨o, rfl⟩,
      (isLastTest_eval_true _ _).mpr hlast, rfl⟩

theorem mem_emptyEdges_eval (x : SatTy.denote) (p : ℕ × ℕ) :
    p ∈ emptyEdges.eval x ↔ (∃ c ∈ x, c.length = 0) ∧ p = (3, 1) := by
  have h : emptyEdges.eval x =
      (x.filter fun c ↦ decide (c.length = 0)).map fun _ ↦ ((3, 1) : ℕ × ℕ) := rfl
  rw [h, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc, hlen⟩ := List.mem_filter.mp hc
    exact ⟨⟨c, hc, of_decide_eq_true hlen⟩, rfl⟩
  · rintro ⟨⟨c, hc, hlen⟩, rfl⟩
    exact ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hlen⟩, rfl⟩

/-! ## Reading a position back as a vertex

Every family below is matched by the same move: the numbering is injective, so
an equation between positions *is* an equation between vertices. These are the
inversions, one per block, plus the two chain vertices whose position takes an
argument to compute. -/

@[simp] theorem colIdx_pal0 {φ : CNF ℕ} {vs : List ℕ} : colIdx (palVtx φ vs 0) = 0 := rfl
@[simp] theorem colIdx_pal1 {φ : CNF ℕ} {vs : List ℕ} : colIdx (palVtx φ vs 1) = 1 := rfl
@[simp] theorem colIdx_pal2 {φ : CNF ℕ} {vs : List ℕ} : colIdx (palVtx φ vs 2) = 2 := rfl
@[simp] theorem colIdx_pal3 {φ : CNF ℕ} {vs : List ℕ} : colIdx (palVtx φ vs 3) = 3 := rfl

@[simp] theorem colIdx_gad0 {φ : CNF ℕ} {vs : List ℕ} (o : φ.Occ) :
    colIdx (gadVtx φ vs o 0) = gadN vs.length (occNum o) 0 := rfl
@[simp] theorem colIdx_gad1 {φ : CNF ℕ} {vs : List ℕ} (o : φ.Occ) :
    colIdx (gadVtx φ vs o 1) = gadN vs.length (occNum o) 1 := rfl
@[simp] theorem colIdx_gad2 {φ : CNF ℕ} {vs : List ℕ} (o : φ.Occ) :
    colIdx (gadVtx φ vs o 2) = gadN vs.length (occNum o) 2 := rfl

@[simp] theorem colIdx_litVtx {φ : CNF ℕ} {vs : List ℕ} (l : Literal ℕ) :
    colIdx (litVtx φ vs l) = varN (varSlot vs l.var).1 l.polarity := rfl

/-- Positions determine vertices. -/
theorem eq_of_colIdx_eq {φ : CNF ℕ} {vs : List ℕ} {u v : ColVtx φ vs}
    (h : colIdx u = colIdx v) : u = v := colIdx_inj h

/-- The chain input of an occurrence, numbered. The seed when the occurrence
opens its clause, the previous occurrence's output otherwise — and the previous
occurrence's *number* is the previous number, which is what makes the program's
single `branch` right. -/
theorem colIdx_chainAt {φ : CNF ℕ} {vs : List ℕ} (o : φ.Occ) :
    colIdx (chainAt φ vs o.1 o.2.1)
      = if o.2.val = 0 then 3 else gadN vs.length (occNum o - 1) 2 := by
  obtain ⟨i, ⟨j, hj⟩⟩ := o
  match j, hj with
  | 0, _ => rfl
  | (m + 1), hj =>
    have hm : m < (φ[i.1]'i.isLt).length := Nat.lt_of_succ_lt hj
    have hchain : chainAt φ vs i (m + 1) = gadVtx φ vs ⟨i, ⟨m, hm⟩⟩ 2 := by
      simp [chainAt, hm]
    have hsucc := occNum_succ i m hj
    change colIdx (chainAt φ vs i (m + 1))
      = if m + 1 = 0 then 3 else gadN vs.length (occNum (⟨i, ⟨m + 1, hj⟩⟩ : φ.Occ) - 1) 2
    rw [if_neg (Nat.succ_ne_zero m), hchain, colIdx_gad2, gadN_eq, gadN_eq]
    omega

/-- The chain vertex after `m + 1` literals is the `m`-th OR component's
output. -/
theorem chainAt_succ {φ : CNF ℕ} {vs : List ℕ} (i : Fin φ.length) (m : ℕ)
    (hm : m < (φ[i.1]'i.isLt).length) :
    chainAt φ vs i (m + 1) = gadVtx φ vs ⟨i, ⟨m, hm⟩⟩ 2 := by
  simp [chainAt, hm]

/-- A clause's chain ends at the output of its last occurrence. Stated and
proved in term mode: `chainAt`'s index is a plain `ℕ`, but the `Occ` on the
right mentions a bound on it, so a `rw` of the clause width fails the motive
check — `congrArg` does not care. -/
theorem lastOut_of_last {φ : CNF ℕ} {vs : List ℕ} (o : φ.Occ)
    (h : o.2.val + 1 = (φ[o.1.1]'o.1.isLt).length) :
    lastOut φ vs o.1 = gadVtx φ vs o 2 := by
  obtain ⟨i, ⟨m, hm⟩⟩ := o
  have h' : (φ[i.1]'i.isLt).length = m + 1 := h.symm
  have hl : lastOut φ vs i = chainAt φ vs i ((φ[i.1]'i.isLt).length) := rfl
  exact hl.trans ((congrArg (chainAt φ vs i) h').trans (chainAt_succ i m hm))

/-- An *empty* clause's chain never leaves the seed. -/
theorem lastOut_of_empty {φ : CNF ℕ} {vs : List ℕ} (i : Fin φ.length)
    (h : (φ[i.1]'i.isLt).length = 0) : lastOut φ vs i = palVtx φ vs 3 := by
  have hl : lastOut φ vs i = chainAt φ vs i ((φ[i.1]'i.isLt).length) := rfl
  exact hl.trans (congrArg (chainAt φ vs i) h)

/-- Every clause is a last occurrence or empty — the split the program makes
between `lastEdges` and `emptyEdges`. -/
theorem lastOut_cases {φ : CNF ℕ} (i : Fin φ.length) :
    (φ[i.1]'i.isLt).length = 0 ∨
      ∃ o : φ.Occ, o.1 = i ∧ o.2.val + 1 = (φ[o.1.1]'o.1.isLt).length := by
  rcases Nat.eq_zero_or_pos ((φ[i.1]'i.isLt).length) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨⟨i, ⟨(φ[i.1]'i.isLt).length - 1, by omega⟩⟩, rfl, by simp; omega⟩

/-- An empty clause of the decoded formula is an empty clause of the concrete
input, and conversely. -/
theorem exists_empty_clause_iff (x : SatTy.denote) :
    (∃ c ∈ x, c.length = 0) ↔
      ∃ i : Fin (decodeCNF x).length, ((decodeCNF x)[i.1]'i.isLt).length = 0 := by
  constructor
  · rintro ⟨c, hc, hlen⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hk' : k < (decodeCNF x).length := by rw [length_decodeCNF]; exact hk
    refine ⟨⟨k, hk'⟩, ?_⟩
    rw [getElem_decodeCNF x k hk', List.length_map]
    exact hlen
  · rintro ⟨i, hi⟩
    have hix : i.val < x.length := by rw [← length_decodeCNF]; exact i.isLt
    refine ⟨x[i.val]'hix, List.getElem_mem hix, ?_⟩
    rw [getElem_decodeCNF x i.val i.isLt, List.length_map] at hi
    exact hi

/-! ## The edge list is the edge set, numbered

The one theorem the bridge needs: a pair of gadget vertices is joined in the
mathematical layer exactly when their positions are joined in the program's
output. Every family is matched by the same move — the numbering is injective,
so an equation between positions is an equation between vertices — and the
families are emitted in the order `colorEdges` lists them, so they line up one
by one. -/

theorem mem_occEdgeBlock_occEntry (x : SatTy.denote) (o : (decodeCNF x).Occ) (p : ℕ × ℕ) :
    p ∈ occEdgeBlock.eval (vsOf x, occEntry x o) ↔
      p = (colIdx (gadVtx (decodeCNF x) (vsOf x) o 0),
            colIdx (gadVtx (decodeCNF x) (vsOf x) o 1)) ∨
      p = (colIdx (gadVtx (decodeCNF x) (vsOf x) o 0),
            colIdx (gadVtx (decodeCNF x) (vsOf x) o 2)) ∨
      p = (colIdx (gadVtx (decodeCNF x) (vsOf x) o 1),
            colIdx (gadVtx (decodeCNF x) (vsOf x) o 2)) ∨
      p = (colIdx (gadVtx (decodeCNF x) (vsOf x) o 2),
            colIdx (palVtx (decodeCNF x) (vsOf x) 2)) ∨
      p = (colIdx (litVtx (decodeCNF x) (vsOf x) ((decodeCNF x).occLit o)),
            colIdx (gadVtx (decodeCNF x) (vsOf x) o 1)) ∨
      p = (colIdx (chainAt (decodeCNF x) (vsOf x) o.1 o.2.1),
            colIdx (gadVtx (decodeCNF x) (vsOf x) o 0)) := by
  rw [occEdgeBlock_eval, colIdx_chainAt]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rfl

theorem mem_edgesCode_eval (x : SatTy.denote) (u w : ColVtx (decodeCNF x) (vsOf x)) :
    (colIdx u, colIdx w) ∈ edgesCode.eval x ↔
      (u, w) ∈ colorEdges (decodeCNF x) (vsOf x) := by
  have hsplit : edgesCode.eval x = palEdges.eval x ++ (slotEdges.eval x ++
      (occEdges.eval x ++ (lastEdges.eval x ++ emptyEdges.eval x))) := rfl
  rw [hsplit]
  constructor
  · intro h
    rcases List.mem_append.mp h with hpal | h
    · rw [mem_palEdges_eval] at hpal
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpal
      rw [mem_colorEdges]
      rcases hpal with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨eq_of_colIdx_eq (by simpa using h1),
          eq_of_colIdx_eq (by simpa using h2)⟩
      · exact Or.inr <| Or.inl ⟨eq_of_colIdx_eq (by simpa using h1),
          eq_of_colIdx_eq (by simpa using h2)⟩
      · exact Or.inr <| Or.inr <| Or.inl ⟨eq_of_colIdx_eq (by simpa using h1),
          eq_of_colIdx_eq (by simpa using h2)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨eq_of_colIdx_eq (by simpa using h1),
          eq_of_colIdx_eq (by simpa using h2)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨eq_of_colIdx_eq (by simpa using h1), eq_of_colIdx_eq (by simpa using h2)⟩
    rcases List.mem_append.mp h with hslot | h
    · rw [mem_slotEdges_eval] at hslot
      obtain ⟨k, hk, hcase⟩ := hslot
      rw [mem_colorEdges]
      rcases hcase with hc | hc | hc <;> rw [Prod.mk.injEq] at hc
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨⟨k, hk⟩, eq_of_colIdx_eq (by simpa using hc.1),
            eq_of_colIdx_eq (by simpa using hc.2)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨⟨k, hk⟩, eq_of_colIdx_eq (by simpa using hc.1),
            eq_of_colIdx_eq (by simpa using hc.2)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨⟨k, hk⟩, eq_of_colIdx_eq (by simpa using hc.1),
            eq_of_colIdx_eq (by simpa using hc.2)⟩
    rcases List.mem_append.mp h with hocc | h
    · rw [mem_occEdges_eval] at hocc
      obtain ⟨o, hb⟩ := hocc
      rw [mem_occEdgeBlock_occEntry, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb
      rw [mem_colorEdges]
      rcases hb with hc | hc | hc | hc | hc | hc
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨o, eq_of_colIdx_eq hc.1, eq_of_colIdx_eq hc.2⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inl ⟨o, eq_of_colIdx_eq hc.1, eq_of_colIdx_eq hc.2⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inl ⟨o, eq_of_colIdx_eq hc.1, eq_of_colIdx_eq hc.2⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨o, eq_of_colIdx_eq hc.1, eq_of_colIdx_eq hc.2⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨o, eq_of_colIdx_eq hc.1, eq_of_colIdx_eq hc.2⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨o, eq_of_colIdx_eq hc.1, eq_of_colIdx_eq hc.2⟩
    rcases List.mem_append.mp h with hlast | hempty
    · rw [mem_lastEdges_eval] at hlast
      obtain ⟨o, hlt, hp⟩ := hlast
      rw [Prod.mk.injEq] at hp
      rw [mem_colorEdges]
      refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨o.1, ?_, ?_⟩
      · rw [lastOut_of_last o hlt]
        exact eq_of_colIdx_eq (by simpa using hp.1)
      · exact eq_of_colIdx_eq (by simpa using hp.2)
    · rw [mem_emptyEdges_eval] at hempty
      obtain ⟨hc, hp⟩ := hempty
      obtain ⟨i, hi⟩ := (exists_empty_clause_iff x).mp hc
      rw [Prod.mk.injEq] at hp
      rw [mem_colorEdges]
      refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨i, ?_, ?_⟩
      · rw [lastOut_of_empty i hi]
        exact eq_of_colIdx_eq (by simpa using hp.1)
      · exact eq_of_colIdx_eq (by simpa using hp.2)
  · intro h
    rw [mem_colorEdges] at h
    rcases h with ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ |
      ⟨k, hu, hw⟩ | ⟨k, hu, hw⟩ | ⟨k, hu, hw⟩ |
      ⟨o, hu, hw⟩ | ⟨o, hu, hw⟩ | ⟨o, hu, hw⟩ | ⟨o, hu, hw⟩ | ⟨o, hu, hw⟩ | ⟨o, hu, hw⟩ |
      ⟨i, hu, hw⟩ <;> subst hu <;> subst hw
    -- the palette family
    · exact List.mem_append_left _ ((mem_palEdges_eval x _).mpr (by simp))
    · exact List.mem_append_left _ ((mem_palEdges_eval x _).mpr (by simp))
    · exact List.mem_append_left _ ((mem_palEdges_eval x _).mpr (by simp))
    · exact List.mem_append_left _ ((mem_palEdges_eval x _).mpr (by simp))
    · exact List.mem_append_left _ ((mem_palEdges_eval x _).mpr (by simp))
    -- the variable-slot family
    · exact List.mem_append_right _ (List.mem_append_left _
        ((mem_slotEdges_eval x _).mpr ⟨k.val, k.isLt, Or.inl rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_left _
        ((mem_slotEdges_eval x _).mpr ⟨k.val, k.isLt, Or.inr (Or.inl rfl)⟩))
    · exact List.mem_append_right _ (List.mem_append_left _
        ((mem_slotEdges_eval x _).mpr ⟨k.val, k.isLt, Or.inr (Or.inr rfl)⟩))
    -- the occurrence family
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        ((mem_occEdges_eval x _).mpr ⟨o, (mem_occEdgeBlock_occEntry x o _).mpr (Or.inl rfl)⟩)))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        ((mem_occEdges_eval x _).mpr
          ⟨o, (mem_occEdgeBlock_occEntry x o _).mpr (Or.inr (Or.inl rfl))⟩)))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        ((mem_occEdges_eval x _).mpr
          ⟨o, (mem_occEdgeBlock_occEntry x o _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        ((mem_occEdges_eval x _).mpr
          ⟨o, (mem_occEdgeBlock_occEntry x o _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        ((mem_occEdges_eval x _).mpr
          ⟨o, (mem_occEdgeBlock_occEntry x o _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        ((mem_occEdges_eval x _).mpr
          ⟨o, (mem_occEdgeBlock_occEntry x o _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)))
    -- the chain-closing family, split by whether the clause is empty
    · rcases lastOut_cases i with hemp | ⟨o, hoi, hlast⟩
      · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ ((mem_emptyEdges_eval x _).mpr
            ⟨(exists_empty_clause_iff x).mpr ⟨i, hemp⟩, ?_⟩))))
        rw [lastOut_of_empty i hemp]
        rfl
      · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ ((mem_lastEdges_eval x _).mpr ⟨o, hlast, ?_⟩))))
        rw [← hoi, lastOut_of_last o hlast]
        rfl

/-! ## The coordinate bijection -/

theorem card_colVtx (φ : CNF ℕ) (vs : List ℕ) :
    Fintype.card (ColVtx φ vs) = vertCount φ vs := by
  have hocc : Fintype.card φ.Occ = occCount φ := by
    rw [Fintype.card_congr finSigmaFinEquiv, Fintype.card_fin]
    rfl
  have hv : vertCount φ vs = 4 + 2 * (vs.length + 1) + 3 * occCount φ := rfl
  rw [hv, ← hocc]
  simp only [ColVtx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- The numbering, as a bijection onto the positions of the vertex list.
Noncomputable only because `Equiv.ofBijective` is: proof-layer apparatus, not
part of the certified program. -/
noncomputable def colEquivFin (φ : CNF ℕ) (vs : List ℕ) :
    ColVtx φ vs ≃ Fin (vertCount φ vs) :=
  Equiv.ofBijective (fun u ↦ (⟨colIdx u, colIdx_lt u⟩ : Fin (vertCount φ vs)))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ colIdx_inj (congrArg Fin.val h), by rw [card_colVtx, Fintype.card_fin]⟩)

theorem colEquivFin_val (φ : CNF ℕ) (vs : List ℕ) (u : ColVtx φ vs) :
    ((colEquivFin φ vs u : Fin (vertCount φ vs)) : ℕ) = colIdx u := rfl


/-! ## Correctness -/

/-- The gadget graph and the decoded output graph have the same adjacencies,
along any bijection realizing the numbering. Both are `fromRel`s, so this is
the master edge lemma plus the injectivity of the numbering. -/
theorem satColorGraph_adj_iff_decode (x : SatTy.denote)
    (E : ColVtx (decodeCNF x) (vsOf x) ≃ Fin (satToColorCode.eval x).1.length)
    (hval : ∀ u, ((E u : Fin (satToColorCode.eval x).1.length) : ℕ) = colIdx u)
    (u w : ColVtx (decodeCNF x) (vsOf x)) :
    (satColorGraph (decodeCNF x) (vsOf x)).Adj u w ↔
      (decodeGraph (satToColorCode.eval x)).G.Adj (E u) (E w) := by
  rw [satColorGraph_adj, decodeGraph_adj]
  constructor
  · rintro ⟨hne, hor⟩
    refine ⟨fun hc ↦ hne (E.injective hc), ?_⟩
    rw [hval, hval]
    rcases hor with hm | hm
    · exact Or.inl ((mem_edgesCode_eval x u w).mpr hm)
    · exact Or.inr ((mem_edgesCode_eval x w u).mpr hm)
  · rintro ⟨hne, hor⟩
    rw [hval, hval] at hor
    refine ⟨fun hc ↦ hne (by rw [hc]), ?_⟩
    rcases hor with hm | hm
    · exact Or.inl ((mem_edgesCode_eval x u w).mp hm)
    · exact Or.inr ((mem_edgesCode_eval x w u).mp hm)

end SatColorCode

open SatColorCode in
/-- **SAT reduces to 3-COLORABILITY, certifiedly.** The program's output
decodes to a 3-colourable graph exactly when the input formula is satisfiable.

The chain is the usual four links: decode the input, cross to the mathematical
layer, transport along the numbering, and read the decoded output. -/
def satToColorCertified :
    CertifiedReduction Concrete.SAT Concrete.GRAPH_3_COLORABILITY where
  code := satToColorCode
  correct x := by
    have hN : vertCount (decodeCNF x) (vsOf x) = (satToColorCode.eval x).1.length :=
      (length_vertsCode x).symm
    have hgoal : Concrete.GRAPH_3_COLORABILITY (satToColorCode.eval x)
        ↔ (decodeGraph (satToColorCode.eval x)).G.Colorable 3 := by
      rw [Concrete.graph3Colorability_iff, show (satToColorCode.eval x).2.2 = 3 from rfl]
      exact and_iff_right rfl
    rw [Concrete.sat_iff, hgoal]
    refine (satisfiable_iff_colorable (decodeCNF x) (vsOf x) (mem_vsOf x)).trans ?_
    exact colorable_iff_of_equiv ((colEquivFin _ _).trans (finCongr hN))
      (satColorGraph_adj_iff_decode x _ fun _ ↦ rfl) 3

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.SAT ⟶ᵣ Concrete.GRAPH_3_COLORABILITY := satToColorCertified.toReduction

/-- 3SAT reduces to 3-COLORABILITY, certifiedly — through the certified
weakening of the width restriction, since the gadget handles clauses of any
width and so reduces from unrestricted SAT. -/
def sat3ToColorCertified :
    CertifiedReduction Concrete.SAT3 Concrete.GRAPH_3_COLORABILITY :=
  sat3ToSatCertified.comp satToColorCertified

example : Concrete.SAT3 ⟶ᵣ Concrete.GRAPH_3_COLORABILITY := sat3ToColorCertified.toReduction

/-- SAT reduces to K-COLORABILITY, certifiedly, through the palette
weakening — the gadget always asks for three colours. -/
def satToColorabilityCertified :
    CertifiedReduction Concrete.SAT Concrete.GRAPH_COLORABILITY :=
  satToColorCertified.comp threeColorToColorabilityCertified

example : Concrete.SAT ⟶ᵣ Concrete.GRAPH_COLORABILITY :=
  satToColorabilityCertified.toReduction

end Cert
end Hardness

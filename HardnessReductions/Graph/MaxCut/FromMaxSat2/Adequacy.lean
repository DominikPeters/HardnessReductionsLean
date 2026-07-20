import HardnessReductions.Graph.MaxCut.FromMaxSat2.Code
import HardnessReductions.Graph.MaxCut.FromMaxSat2

/-!
# Adequacy of the MAX 2SAT → SIMPLE MAX CUT certificate

`maxSat2ToCutCode` computes `maxSat2ToCutMap` up to the vertex numbering: the
decoded output graph is the framework graph of `MaxCut/Framework.lean`, read
through the bijection `cutEquiv` that the six contiguous blocks of
`Code.lean` induce.

## What has to be proved, and what does not

The decoded graph is `SimpleGraph.fromRel` on an index pair list, so only
*membership* in the edge list matters — the order and the multiplicity of
`edgesCode`'s output are irrelevant, and no entry-for-entry list equality is
required anywhere. That is why `cutThreshold`'s guard branch was put in closed
form: measuring the constructed list would have forced exactly the list
equality the rest of the proof avoids.

What is left is the numbering. `cutNum` is injective by block-range
disjointness plus one mixed-radix argument (`mul_add_inj`), and the source and
target have the same cardinality, so `Equiv.ofBijective` closes it. The rest is
three edge-family correspondences, a vertex count, and a threshold.
-/

namespace Hardness
namespace Cert

open MaxCutCode

/-! ## Arithmetic of the numbering -/

/-- Mixed-radix uniqueness: within a block, a `(quotient, remainder)` pair is
determined by the number it names. -/
theorem mul_add_inj {R w j w' j' : ℕ} (hj : j < R) (hj' : j' < R)
    (h : w * R + j = w' * R + j') : w = w' ∧ j = j' := by
  rcases lt_trichotomy w w' with hlt | heq | hgt
  · have hle : (w + 1) * R ≤ w' * R := Nat.mul_le_mul_right R hlt
    rw [Nat.succ_mul] at hle
    omega
  · subst heq; omega
  · have hle : (w' + 1) * R ≤ w * R := Nat.mul_le_mul_right R hgt
    rw [Nat.succ_mul] at hle
    omega

/-- `w < m` gives `wR + R ≤ mR`: the one product fact the block arithmetic
needs and `omega` cannot find for itself. -/
theorem mul_succ_le_mul {w m : ℕ} (hw : w < m) (R : ℕ) : w * R + R ≤ m * R := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right R hw

theorem railN_lt {R : ℕ} (b : Bool) {j : ℕ} (hj : j < R) (m : ℕ) :
    railN R b j < nodeCount m R := by
  cases b <;> simp [railN, nodeCount] <;> omega

theorem ladN_lt {m R : ℕ} (b : Bool) {w j : ℕ} (hw : w < m) (hj : j < R) :
    ladN m R b w j < nodeCount m R := by
  have := mul_succ_le_mul hw R
  cases b <;> simp [ladN, nodeCount] <;> omega

theorem litN_lt {m R : ℕ} (b : Bool) {w : ℕ} (hw : w < m) :
    litN m R b w < nodeCount m R := by
  cases b <;> simp [litN, nodeCount] <;> omega

/-! ## The numbering -/

variable {m q : ℕ}

/-- The vertex numbering: six contiguous blocks, in the order `Code.lean` lays
them out. -/
def cutNum (m q : ℕ) : CutNode m q → ℕ
  | .inl (b, j) => railN (3 * q + 1) b j.1
  | .inr (.inl (b, w, j)) => ladN m (3 * q + 1) b w.1 j.1
  | .inr (.inr (b, w)) => litN m (3 * q + 1) b w.1

/-- The numbering on an edge. -/
def cutNum2 (m q : ℕ) (e : CutNode m q × CutNode m q) : ℕ × ℕ :=
  (cutNum m q e.1, cutNum m q e.2)

@[simp] theorem cutNum_railNode (b : Bool) (j : Fin (3 * q + 1)) :
    cutNum m q (railNode b j) = railN (3 * q + 1) b j.1 := rfl

@[simp] theorem cutNum_ladNode (b : Bool) (w : Fin m) (j : Fin (3 * q + 1)) :
    cutNum m q (ladNode b w j) = ladN m (3 * q + 1) b w.1 j.1 := rfl

@[simp] theorem cutNum_litNode (b : Bool) (w : Fin m) :
    cutNum m q (litNode b w) = litN m (3 * q + 1) b w.1 := rfl

theorem cutNum_lt (v : CutNode m q) : cutNum m q v < nodeCount m (3 * q + 1) := by
  obtain (⟨b, j⟩ | ⟨b, w, j⟩ | ⟨b, w⟩) := v
  · exact railN_lt b j.isLt m
  · exact ladN_lt b w.isLt j.isLt
  · exact litN_lt b w.isLt

/-- **The numbering is injective.** Distinct blocks occupy disjoint ranges —
which is why every bound above was stated against `nodeCount` — and within the
two rectangular blocks the mixed-radix argument separates the rows. -/
theorem cutNum_inj : Function.Injective (cutNum m q) := by
  intro u v huv
  obtain (⟨b, j⟩ | ⟨b, w, j⟩ | ⟨b, w⟩) := u <;>
    obtain (⟨b', j'⟩ | ⟨b', w', j'⟩ | ⟨b', w'⟩) := v <;>
    simp only [cutNum, railN, ladN, litN] at huv
  · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
    have := j.isLt; have := j'.isLt
    cases b <;> cases b' <;> simp_all <;> omega
  · have := j.isLt
    cases b <;> cases b' <;> simp_all <;> omega
  · have := j.isLt
    cases b <;> cases b' <;> simp_all <;> omega
  · have := j'.isLt
    cases b <;> cases b' <;> simp_all <;> omega
  · have h1 := mul_succ_le_mul w.isLt (3 * q + 1)
    have h2 := mul_succ_le_mul w'.isLt (3 * q + 1)
    have hj := j.isLt; have hj' := j'.isLt
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, reduceIte, true_and] at huv ⊢
    · exact mul_add_inj hj hj' (by omega)
    · omega
    · omega
    · exact mul_add_inj hj hj' (by omega)
  · have h1 := mul_succ_le_mul w.isLt (3 * q + 1)
    have := j.isLt; have := w'.isLt
    cases b <;> cases b' <;> simp_all <;> omega
  · have := j'.isLt
    cases b <;> cases b' <;> simp_all <;> omega
  · have h2 := mul_succ_le_mul w'.isLt (3 * q + 1)
    have := j'.isLt; have := w.isLt
    cases b <;> cases b' <;> simp_all <;> omega
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
    have := w.isLt; have := w'.isLt
    cases b <;> cases b' <;> simp_all <;> omega

theorem cutNum2_inj : Function.Injective (cutNum2 m q) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  exact Prod.ext (cutNum_inj (congrArg Prod.fst h)) (cutNum_inj (congrArg Prod.snd h))

theorem card_cutNode (m q : ℕ) :
    Fintype.card (CutNode m q) = nodeCount m (3 * q + 1) := by
  simp [nodeCount]
  ring

/-- **The numbering is a bijection** onto the vertex positions of the concrete
output — the equivalence `cutSize_eq_of_equiv` transports the cut along. -/
noncomputable def cutEquiv (m q : ℕ) : CutNode m q ≃ Fin (nodeCount m (3 * q + 1)) :=
  Equiv.ofBijective (fun v ↦ ⟨cutNum m q v, cutNum_lt v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ cutNum_inj (congrArg Fin.val h), by rw [card_cutNode, Fintype.card_fin]⟩)

@[simp] theorem cutEquiv_apply (v : CutNode m q) : (cutEquiv m q v).1 = cutNum m q v := rfl

/-! ## The shape parameters of a concrete instance -/

variable (x : MaxSatTy.denote)

/-- `q`, the number of literal pairs the framework runs on — *definitionally*
the index the abstract construction carries, so that `CutNode (cutM x) (cutQ x)`
and the vertex type of `maxSat2ToCutMap` are the same type and no dependent
rewriting is ever needed. The arithmetic face is `cutQ_eq`. -/
def cutQ : ℕ := (cutPairs (decodeCNF x.1)).length

/-- `m`, the framework's variable index, again definitionally the abstract one. -/
def cutM : ℕ := cutIndex (decodeCNF x.1)

/-- `R = 3q + 1`, the amplification factor. -/
def cutR : ℕ := 3 * cutQ x + 1

theorem cutQ_eq : cutQ x = 2 * x.1.length := by
  rw [cutQ, length_cutPairs, length_decodeCNF]

theorem cutM_eq : cutM x = (vsOf x.1).length + x.1.length + 1 := by
  rw [cutM, cutIndex_eq, cnfVars_decodeCNF, length_decodeCNF]

theorem cutR_eq : cutR x = 6 * x.1.length + 1 := by rw [cutR, cutQ_eq]; ring

/-! ## What the program's lists are -/

theorem parOf_eval : parOf.eval x = (vsOf x.1, x.1) := by
  have h : parOf.eval x = (varsCode.eval x.1, x.1) := rfl
  rw [h, varsCode_eval]

theorem length_rList : (rList.eval (parOf.eval x)).length = cutR x := by
  rw [parOf_eval]
  have h : rList.eval (vsOf x.1, x.1)
      = ((Code.cross (σ := ClauseTy) (τ := .nat)).eval (x.1, [0, 0, 0, 0, 0, 0])).map
          (fun _ ↦ (0 : ℕ)) ++ [0] := rfl
  rw [h, List.length_append, List.length_map, length_cross_eval, cutR_eq]
  simp
  ring

theorem length_mList : (mList.eval (parOf.eval x)).length = cutM x := by
  rw [parOf_eval]
  have h : mList.eval (vsOf x.1, x.1)
      = vsOf x.1 ++ (x.1.map (fun _ ↦ (0 : ℕ)) ++ [0]) := rfl
  rw [h, List.length_append, List.length_append, List.length_map, cutM_eq]
  simp
  omega

theorem pR_eval : pR.eval (parOf.eval x) = cutR x := length_rList x

theorem pM_eval : pM.eval (parOf.eval x) = cutM x := length_mList x

theorem rangeR_eval : rangeR.eval (parOf.eval x) = List.range (cutR x) := by
  have h : rangeR.eval (parOf.eval x)
      = (Code.indices (τ := .nat)).eval (rList.eval (parOf.eval x)) := rfl
  rw [h, indices_eval, length_rList]

theorem rangeM_eval : rangeM.eval (parOf.eval x) = List.range (cutM x) := by
  have h : rangeM.eval (parOf.eval x)
      = (Code.indices (τ := .nat)).eval (mList.eval (parOf.eval x)) := rfl
  rw [h, indices_eval, length_mList]

theorem length_vertsCode :
    (vertsCode.eval (parOf.eval x)).length = nodeCount (cutM x) (cutR x) := by
  have h : (vertsCode.eval (parOf.eval x)).length
      = (rList.eval (parOf.eval x)).length + (rList.eval (parOf.eval x)).length +
        (((Code.cross.eval (mList.eval (parOf.eval x), rList.eval (parOf.eval x))).length +
          (Code.cross.eval
            (mList.eval (parOf.eval x), rList.eval (parOf.eval x))).length) +
          ((mList.eval (parOf.eval x)).length + (mList.eval (parOf.eval x)).length)) := by
    simp [vertsCode, crossMR, Code.append, Code.eval]
    omega
  rw [h, length_cross_eval, length_rList, length_mList, nodeCount]
  ring

/-! ## The edge families

Each family is matched as a *list*, which is more than the decoded graph needs
(membership would do) but is the cheapest thing to prove: the program's list
and the mathematical layer's are both a flatten over the same index ranges, so
they agree entry by entry once `Code.cross` is put in `flatMap` form. -/

theorem flatten_flatMap {α β : Type*} (l : List α) (g : α → List (List β)) :
    (l.flatMap g).flatten = l.flatMap fun i ↦ (g i).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, List.flatten_append, ih, List.flatMap_cons]

/-- The cross product of two index ranges, mapped, in `flatMap` form. The one
bridge between what a program builds (`Code.cross` over `Code.indices`) and
what a gadget is defined by (a `flatMap` over `List.finRange`). Stated on the
pair rather than on two arguments, so that a client's `fun z ↦ …` matches
without higher-order unification. -/
theorem cross_range_map {α : Type*} (a b : ℕ) (f : ℕ × ℕ → α) :
    ((Code.cross (σ := .nat) (τ := .nat)).eval (List.range a, List.range b)).map f
      = (List.finRange a).flatMap fun i ↦ (List.finRange b).map fun j ↦ f (i.1, j.1) := by
  have hra : List.range a = (List.finRange a).map Fin.val :=
    List.map_coe_finRange_eq_range.symm
  have hrb : List.range b = (List.finRange b).map Fin.val :=
    List.map_coe_finRange_eq_range.symm
  have h : (Code.cross (σ := .nat) (τ := .nat)).eval (List.range a, List.range b)
      = ((List.range a).map fun u ↦ (List.range b).map fun v ↦ (u, v)).flatten := rfl
  rw [h, hra, hrb, List.map_flatten, List.map_map, List.map_map, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun i _ ↦ ?_)
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- The same, for a family emitting a whole block per index pair. -/
theorem cross_range_flatMap {α : Type*} (a b : ℕ) (f : ℕ × ℕ → List α) :
    (((Code.cross (σ := .nat) (τ := .nat)).eval (List.range a, List.range b)).map f).flatten
      = (List.finRange a).flatMap fun i ↦ (List.finRange b).flatMap fun j ↦ f (i.1, j.1) := by
  rw [cross_range_map, flatten_flatMap]
  exact List.flatMap_congr fun i _ ↦ (List.flatMap_def ..).symm

theorem cutR_def : cutR x = 3 * cutQ x + 1 := rfl

/-- **The rail biclique matches.** -/
theorem railEdgesCode_eval :
    railEdgesCode.eval (parOf.eval x)
      = (railEdges (cutM x) (cutQ x)).map (cutNum2 (cutM x) (cutQ x)) := by
  have hL : railEdgesCode.eval (parOf.eval x)
      = ((Code.cross (σ := .nat) (τ := .nat)).eval
          (rangeR.eval (parOf.eval x), rangeR.eval (parOf.eval x))).map
          (fun z ↦ (z.1, pR.eval (parOf.eval x) + z.2)) := rfl
  have hR : (railEdges (cutM x) (cutQ x)).map (cutNum2 (cutM x) (cutQ x))
      = (List.finRange (3 * cutQ x + 1)).flatMap fun k ↦
          (List.finRange (3 * cutQ x + 1)).map fun j ↦
            (k.1, 3 * cutQ x + 1 + j.1) := by
    rw [railEdges, List.map_flatMap]
    refine List.flatMap_congr fun k _ ↦ ?_
    rw [railColumn, List.map_map]
    rfl
  rw [hL, rangeR_eval, pR_eval, cross_range_map]
  exact hR.symm

/-- **The ladders match.** -/
theorem ladderEdgesCode_eval :
    ladderEdgesCode.eval (parOf.eval x)
      = (ladderEdges (cutM x) (cutQ x)).map (cutNum2 (cutM x) (cutQ x)) := by
  have hL : ladderEdgesCode.eval (parOf.eval x)
      = (((Code.cross (σ := .nat) (τ := .nat)).eval
          (rangeM.eval (parOf.eval x), rangeR.eval (parOf.eval x))).map
          (fun z ↦ Lad.block.eval
            ((pM.eval (parOf.eval x), pR.eval (parOf.eval x)), z))).flatten := rfl
  have hR : (ladderEdges (cutM x) (cutQ x)).map (cutNum2 (cutM x) (cutQ x))
      = (List.finRange (cutM x)).flatMap fun w ↦
          (List.finRange (3 * cutQ x + 1)).flatMap fun j ↦
            Lad.block.eval ((cutM x, 3 * cutQ x + 1), (w.1, j.1)) := by
    rw [ladderEdges, List.map_flatMap]
    refine List.flatMap_congr fun w _ ↦ ?_
    rw [ladderBlock, List.map_flatMap]
    refine List.flatMap_congr fun j _ ↦ ?_
    rfl
  rw [hL, rangeM_eval, rangeR_eval, pM_eval, pR_eval, cross_range_flatMap]
  exact hR.symm

/-! ## The clause blocks

The program iterates *source* clauses, emitting the blocks of both split pairs
in one pass; the framework indexes by *split pair*. The regrouping was settled
abstractly (`clauseEdges_cutPairs`); what is left is the per-source-clause
computation — a literal's node number is `litN` of its polarity and its slot,
both branches of `splitLit` at once. -/

/-- A literal node's number, from the variable list and the shape parameters. -/
theorem lNode_eval (vs : List ℕ) (mR RR : ℕ) (label : ℕ) (pol : Bool) :
    Cls.lNode.eval ((vs, (mR, RR)), (label, pol))
      = litN mR RR pol (varSlot vs label).1 := by
  have hw : Cls.lW.eval ((vs, (mR, RR)), (label, pol)) = (varSlot vs label).1 :=
    slotOfCode_eval vs label
  have h : Cls.lNode.eval ((vs, (mR, RR)), (label, pol))
      = 2 * RR + 2 * (mR * RR) + (if pol then 0 else mR)
        + Cls.lW.eval ((vs, (mR, RR)), (label, pol)) := by
    cases pol <;> rfl
  rw [h, hw, litN]

/-- The fresh literal's node number. -/
theorem freshNode_eval (c : ClauseTy.denote) (k : ℕ) (b : Bool) :
    (Cls.freshNode b).eval (parOf.eval x, (c, k))
      = litN (cutM x) (cutR x) b ((vsOf x.1).length + k) := by
  have hR : Cls.cR.eval (parOf.eval x, (c, k)) = cutR x := pR_eval x
  have hM : Cls.cM.eval (parOf.eval x, (c, k)) = cutM x := pM_eval x
  have hN0 : Cls.cN0.eval (parOf.eval x, (c, k)) = (vsOf x.1).length := by
    have h : Cls.cN0.eval (parOf.eval x, (c, k)) = (parOf.eval x).1.length := rfl
    rw [h, parOf_eval]
  have hFresh : Cls.cFresh.eval (parOf.eval x, (c, k)) = (vsOf x.1).length + k := by
    have h : Cls.cFresh.eval (parOf.eval x, (c, k))
        = Cls.cN0.eval (parOf.eval x, (c, k)) + k := rfl
    rw [h, hN0]
  have h : (Cls.freshNode b).eval (parOf.eval x, (c, k))
      = 2 * Cls.cR.eval (parOf.eval x, (c, k))
        + 2 * (Cls.cM.eval (parOf.eval x, (c, k)) * Cls.cR.eval (parOf.eval x, (c, k)))
        + (if b then 0 else Cls.cM.eval (parOf.eval x, (c, k)))
        + Cls.cFresh.eval (parOf.eval x, (c, k)) := by
    cases b <;> rfl
  rw [h, hR, hM, hFresh, litN]

/-- The fresh literal's node, on the framework side — the target `freshNode`
must hit. -/
theorem cutNum_fresh (i : Fin (decodeCNF x.1).length) (b : Bool) :
    cutNum (cutM x) (cutQ x)
        (litNodeOf ((freshLit (decodeCNF x.1) i b).relabel (cutRelab (decodeCNF x.1))))
      = litN (cutM x) (cutR x) b ((vsOf x.1).length + i.1) := by
  have hv : (cutRelab (decodeCNF x.1) (Sum.inr i)).1 = (vsOf x.1).length + i.1 := by
    rw [cutRelab_inr_val, cnfVars_decodeCNF]
  change litN (cutM x) (cutR x) b (cutRelab (decodeCNF x.1) (Sum.inr i)).1 = _
  rw [hv]

/-- Reading position zero of a list built to be nonempty: the program's `getD`
idiom, `Code.listNth` at zero then `Code.listSum`. Total — on the empty list it
returns zero — so no nonemptiness proof rides along. -/
theorem firstNat_eval {σ : Ty} (l : Code σ (.list .nat)) (env : σ.denote) :
    (Cls.firstNat l).eval env = (l.eval env).headI := by
  have h : (Cls.firstNat l).eval env = (Code.listNth.eval (l.eval env, 0)).sum := rfl
  rw [h]
  cases hL : l.eval env with
  | nil => rfl
  | cons a t =>
    rw [listNth_eval (by simp)]
    simp

/-- The framework node of split pair `t` of source clause `k`. -/
def splitLitNode (k : ℕ) (hk' : k < (decodeCNF x.1).length) (t : Fin 2) :
    CutNode (cutM x) (cutQ x) :=
  litNodeOf (cutPair (decodeCNF x.1) ⟨k, hk'⟩ t).1

/-- The split literal's node, both branches of `splitLit` at once: when the
clause is long enough it is the source literal's node, resolved against the
variable list; when it is not — the empty clause — it is the fresh literal's,
matching the program's `Code.listNth`-then-fallback. -/
theorem splitNode_eval (k : ℕ) (hk : k < x.1.length) (t : Fin 2)
    (hk' : k < (decodeCNF x.1).length) :
    (Cls.splitNode t.1).eval (parOf.eval x, (x.1[k]'hk, k))
      = cutNum (cutM x) (cutQ x) (splitLitNode x k hk' t) := by
  have hposS : (readPos t.1).eval (x.1[k]'hk, k)
      = slotPos (decodeCNF x.1) ((⟨k, hk'⟩, ⟨t.1, t.isLt⟩) : Slot (decodeCNF x.1) 2) :=
    readPos_eval x.1 hk' t.isLt hk
  set pos := (readPos t.1).eval (x.1[k]'hk, k) with hpos
  have hV : (parOf.eval x).1 = vsOf x.1 := by rw [parOf_eval]
  have hE : (Cls.srcNodes t.1).eval (parOf.eval x, (x.1[k]'hk, k))
      = (Code.listNth.eval (x.1[k]'hk, pos)).map
          (fun a ↦ Cls.lNode.eval ((vsOf x.1, (cutM x, cutR x)), a)) := by
    have h : (Cls.srcNodes t.1).eval (parOf.eval x, (x.1[k]'hk, k))
        = (Code.listNth.eval (x.1[k]'hk, pos)).map
            (fun a ↦ Cls.lNode.eval
              (((parOf.eval x).1, (pM.eval (parOf.eval x), pR.eval (parOf.eval x))), a)) := rfl
    rw [h, hV, pM_eval, pR_eval]
  have hsplit : (Cls.splitNode t.1).eval (parOf.eval x, (x.1[k]'hk, k))
      = ((Cls.srcNodes t.1).eval (parOf.eval x, (x.1[k]'hk, k))
          ++ [(Cls.freshNode (t.1 == 0)).eval (parOf.eval x, (x.1[k]'hk, k))]).headI := by
    rw [Cls.splitNode, firstNat_eval]; rfl
  have hslotget : slotLit? (decodeCNF x.1) ((⟨k, hk'⟩, ⟨t.1, t.isLt⟩) : Slot (decodeCNF x.1) 2)
      = ((x.1[k]'hk)[pos]?).map litOf := by
    rw [slotLit?_eq_getElem? x.1 hk' t.isLt hk, ← hposS]
  rw [splitLitNode]
  by_cases hlt : pos < (x.1[k]'hk).length
  · -- the clause is long enough: the source literal's node
    have hL : Code.listNth.eval (x.1[k]'hk, pos) = [(x.1[k]'hk)[pos]'hlt] := listNth_eval hlt
    rw [hsplit, hE, hL]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.headI]
    rw [lNode_eval]
    have hsome : slotLit? (decodeCNF x.1) ((⟨k, hk'⟩, ⟨t.1, t.isLt⟩) : Slot (decodeCNF x.1) 2)
        = some (litOf ((x.1[k]'hk)[pos]'hlt)) := by
      rw [hslotget, List.getElem?_eq_getElem hlt]; rfl
    have hmemVar : ((x.1[k]'hk)[pos]'hlt).1 ∈ cnfVars (decodeCNF x.1) :=
      mem_cnfVars (List.getElem_mem hk') (l := litOf ((x.1[k]'hk)[pos]'hlt))
        (by rw [getElem_decodeCNF]; exact List.mem_map_of_mem (List.getElem_mem hlt))
    rw [cutPair, splitLit_some hsome]
    change litN (cutM x) (cutR x) ((x.1[k]'hk)[pos]'hlt).2
          (varSlot (vsOf x.1) ((x.1[k]'hk)[pos]'hlt).1).1
        = litN (cutM x) (cutR x) ((x.1[k]'hk)[pos]'hlt).2
          (cutRelab (decodeCNF x.1) (Sum.inl ((x.1[k]'hk)[pos]'hlt).1)).1
    rw [cutRelab_inl_val hmemVar, cnfVars_decodeCNF]
  · -- the empty clause: the fresh literal's node
    have hL : Code.listNth.eval (x.1[k]'hk, pos) = [] := listNth_eval_of_le (Nat.le_of_not_lt hlt)
    rw [hsplit, hE, hL, freshNode_eval]
    simp only [List.map_nil, List.nil_append, List.headI]
    have hnone : slotLit? (decodeCNF x.1) ((⟨k, hk'⟩, ⟨t.1, t.isLt⟩) : Slot (decodeCNF x.1) 2)
        = none := by
      rw [hslotget, List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.map_none]
    have htt : (t == (0 : Fin 2)) = (t.1 == 0) := by
      rcases Fin.exists_fin_two.mp ⟨t, rfl⟩ with h | h <;> subst h <;> rfl
    rw [cutPair, splitLit_none hnone]
    change litN (cutM x) (cutR x) (t.1 == 0) ((vsOf x.1).length + k)
        = litN (cutM x) (cutR x) (t == (0 : Fin 2)) (cutRelab (decodeCNF x.1) (Sum.inr ⟨k, hk'⟩)).1
    rw [cutRelab_inr_val, cnfVars_decodeCNF, htt]

/-- A rail attachment's node number: `F_v` sits at `R + v`. -/
theorem cutNum_railF (v : Fin (3 * cutQ x + 1)) :
    cutNum (cutM x) (cutQ x) (railNode false v) = cutR x + v.1 := rfl

/-- The rail index a clause block attaches to: source clause `k`, offset `o`. -/
theorem railF_eval (c : ClauseTy.denote) (k o : ℕ) :
    (Cls.railF o).eval (parOf.eval x, (c, k)) = cutR x + (4 * k + o) := by
  have hcR : Cls.cR.eval (parOf.eval x, (c, k)) = cutR x := pR_eval x
  have h : (Cls.railF o).eval (parOf.eval x, (c, k))
      = Cls.cR.eval (parOf.eval x, (c, k)) + (4 * k + o) := rfl
  rw [h, hcR]

/-- **One split pair's block.** The guard `aᵢ ≠ bᵢ` is a numeric test on the
program, and fires exactly when the framework's does — the numbering being
injective — and the two rail attachments land where arithmetic says. -/
theorem pairBlock_eval (k o : ℕ) (hk : k < x.1.length)
    (p : Literal (Fin (cutM x)) × Literal (Fin (cutM x))) (j : Fin (cutQ x))
    (A B : Code (.pair ParTy (.pair ClauseTy .nat)) .nat)
    (hA : A.eval (parOf.eval x, (x.1[k]'hk, k)) = cutNum (cutM x) (cutQ x) (litNodeOf p.1))
    (hB : B.eval (parOf.eval x, (x.1[k]'hk, k)) = cutNum (cutM x) (cutQ x) (litNodeOf p.2))
    (hj1 : 4 * k + o = 2 * j.1 + 1) (hj2 : 4 * k + (o + 1) = 2 * j.1 + 2) :
    (Cls.pairBlock A B o).eval (parOf.eval x, (x.1[k]'hk, k))
      = (clauseBlock p j).map (cutNum2 (cutM x) (cutQ x)) := by
  set env := (parOf.eval x, (x.1[k]'hk, k)) with henv
  have hrA : (Cls.railF o).eval env = cutNum (cutM x) (cutQ x)
      (railNode false ⟨2 * j.1 + 1, by have := j.isLt; omega⟩) := by
    rw [cutNum_railF, railF_eval, hj1]
  have hrB : (Cls.railF (o + 1)).eval env = cutNum (cutM x) (cutQ x)
      (railNode false ⟨2 * j.1 + 2, by have := j.isLt; omega⟩) := by
    rw [cutNum_railF, railF_eval, hj2]
  have hpb : (Cls.pairBlock A B o).eval env
      = (if Code.natNe.eval (A.eval env, B.eval env) = true then [(A.eval env, B.eval env)] else [])
        ++ [(A.eval env, (Cls.railF o).eval env), (B.eval env, (Cls.railF (o + 1)).eval env)] := rfl
  have hbool : Code.natNe.eval (cutNum (cutM x) (cutQ x) (litNodeOf p.1),
        cutNum (cutM x) (cutQ x) (litNodeOf p.2))
      = !decide ((litNodeOf p.1 : CutNode (cutM x) (cutQ x)) = litNodeOf p.2) := by
    have h : Code.natNe.eval (cutNum (cutM x) (cutQ x) (litNodeOf p.1),
          cutNum (cutM x) (cutQ x) (litNodeOf p.2))
        = !decide (cutNum (cutM x) (cutQ x) (litNodeOf p.1)
            = cutNum (cutM x) (cutQ x) (litNodeOf p.2)) := rfl
    rw [h]; simp only [cutNum_inj.eq_iff]
  rw [hpb, clauseBlock, List.map_append, hA, hB, hrA, hrB, hbool]
  by_cases heq : (litNodeOf p.1 : CutNode (cutM x) (cutQ x)) = litNodeOf p.2
  · rw [if_pos heq, if_neg (by simp [heq])]
    simp [cutNum2]
  · rw [if_neg heq, if_pos (by simp [heq])]
    simp [cutNum2]

/-- **A source clause's contribution.** Its two split pairs' blocks, in the
program's single pass, are the framework's blocks for split pairs `2k` and
`2k + 1`. -/
theorem block_eval (k : ℕ) (hk : k < x.1.length) (hk' : k < (decodeCNF x.1).length) :
    Cls.block.eval (parOf.eval x, (x.1[k]'hk, k))
      = (cutClauseGroup (decodeCNF x.1) ⟨k, hk'⟩).map (cutNum2 (cutM x) (cutQ x)) := by
  have hq0 : 2 * k < cutQ x := by rw [cutQ_eq]; omega
  have hq1 : 2 * k + 1 < cutQ x := by rw [cutQ_eq]; omega
  have hbl : Cls.block.eval (parOf.eval x, (x.1[k]'hk, k))
      = (Cls.pairBlock (Cls.splitNode 0) (Cls.freshNode true) 1).eval (parOf.eval x, (x.1[k]'hk, k))
        ++ (Cls.pairBlock (Cls.splitNode 1) (Cls.freshNode false) 3).eval
            (parOf.eval x, (x.1[k]'hk, k)) := rfl
  have hcg : (cutClauseGroup (decodeCNF x.1) ⟨k, hk'⟩).map (cutNum2 (cutM x) (cutQ x))
      = (clauseBlock (cutPair (decodeCNF x.1) ⟨k, hk'⟩ 0)
            (⟨2 * k, hq0⟩ : Fin (cutQ x))).map (cutNum2 (cutM x) (cutQ x))
        ++ (clauseBlock (cutPair (decodeCNF x.1) ⟨k, hk'⟩ 1)
            (⟨2 * k + 1, hq1⟩ : Fin (cutQ x))).map (cutNum2 (cutM x) (cutQ x)) := by
    rw [cutClauseGroup]; exact List.map_append
  rw [hbl, hcg]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · exact pairBlock_eval x k 1 hk (cutPair (decodeCNF x.1) ⟨k, hk'⟩ 0) ⟨2 * k, hq0⟩
      (Cls.splitNode 0) (Cls.freshNode true)
      (splitNode_eval x k hk 0 hk')
      ((freshNode_eval x (x.1[k]'hk) k true).trans (cutNum_fresh x ⟨k, hk'⟩ true).symm)
      (by simp; omega) (by simp; omega)
  · exact pairBlock_eval x k 3 hk (cutPair (decodeCNF x.1) ⟨k, hk'⟩ 1) ⟨2 * k + 1, hq1⟩
      (Cls.splitNode 1) (Cls.freshNode false)
      (splitNode_eval x k hk 1 hk')
      ((freshNode_eval x (x.1[k]'hk) k false).trans (cutNum_fresh x ⟨k, hk'⟩ false).symm)
      (by simp; omega) (by simp; omega)

/-- **The clause edges match.** The program's single pass over the concrete
clauses is the framework's per-split-pair clause edges, regrouped. -/
theorem clauseEdgesCode_eval :
    clauseEdgesCode.eval (parOf.eval x)
      = (clauseEdges (cutPairs (decodeCNF x.1))).map (cutNum2 (cutM x) (cutQ x)) := by
  have hpar2 : (parOf.eval x).2 = x.1 := by rw [parOf_eval]
  have hz : clauseEdgesCode.eval (parOf.eval x)
      = (x.1.zipIdx.map (fun z ↦ Cls.block.eval (parOf.eval x, z))).flatten := by
    have h : clauseEdgesCode.eval (parOf.eval x)
        = ((parOf.eval x).2.zipIdx.map
            (fun z ↦ Cls.block.eval (parOf.eval x, z))).flatten := rfl
    rw [h, hpar2]
  have hprog : clauseEdgesCode.eval (parOf.eval x)
      = (List.finRange x.1.length).flatMap
          (fun i : Fin x.1.length ↦ Cls.block.eval (parOf.eval x, (x.1[i.1]'i.isLt, i.1))) := by
    rw [hz, zipIdx_eq_finRange, List.map_map, ← List.flatMap_def]
    rfl
  have hrhs : (clauseEdges (cutPairs (decodeCNF x.1))).map (cutNum2 (cutM x) (cutQ x))
      = (List.finRange x.1.length).flatMap
          (fun i : Fin x.1.length ↦ (cutClauseGroup (decodeCNF x.1)
            ⟨i.1, by rw [length_decodeCNF]; exact i.isLt⟩).map (cutNum2 (cutM x) (cutQ x))) := by
    rw [clauseEdges_cutPairs, finRange_flatMap_cast (length_decodeCNF x.1)]
    exact List.map_flatMap
  rw [hprog, hrhs]
  exact List.flatMap_congr fun i _ ↦
    block_eval x i.1 i.isLt (by rw [length_decodeCNF]; exact i.isLt)

/-- **The whole edge list matches**, family by family, through the numbering. -/
theorem edgesCode_eval :
    edgesCode.eval (parOf.eval x)
      = (cutEdges (cutM x) (cutPairs (decodeCNF x.1))).map (cutNum2 (cutM x) (cutQ x)) := by
  have h : edgesCode.eval (parOf.eval x)
      = railEdgesCode.eval (parOf.eval x)
        ++ (ladderEdgesCode.eval (parOf.eval x) ++ clauseEdgesCode.eval (parOf.eval x)) := rfl
  rw [h, railEdgesCode_eval, ladderEdgesCode_eval, clauseEdgesCode_eval]
  have hR : (cutEdges (cutM x) (cutPairs (decodeCNF x.1))).map (cutNum2 (cutM x) (cutQ x))
      = (railEdges (cutM x) (cutQ x)).map (cutNum2 (cutM x) (cutQ x))
        ++ ((ladderEdges (cutM x) (cutQ x)).map (cutNum2 (cutM x) (cutQ x))
          ++ (clauseEdges (cutPairs (decodeCNF x.1))).map (cutNum2 (cutM x) (cutQ x))) := by
    rw [cutEdges]
    rw [List.append_assoc]
    exact List.map_append.trans (congrArg _ List.map_append)
  rw [hR]

/-! ## The threshold -/

/-- The frame count in closed form: `R² + 3mR`. -/
theorem frameCode_eval : frameCode.eval (parOf.eval x) = frameCount (cutM x) (cutQ x) := by
  have h : frameCode.eval (parOf.eval x)
      = pR.eval (parOf.eval x) * pR.eval (parOf.eval x)
        + pM.eval (parOf.eval x) * (pR.eval (parOf.eval x) * 3) := rfl
  rw [h, pR_eval, pM_eval, frameCount]
  rfl

/-- The width guard decides "every clause has at most two literals". -/
theorem widths2Test_eval (cls : SatTy.denote) :
    widths2Test.eval cls = true ↔ ∀ c ∈ cls, c.length ≤ 2 := by
  have h : widths2Test.eval cls
      = decide ((cls.filter (fun c ↦ Code.natLt.eval (2, c.length))).length ≤ 0) := rfl
  rw [h, decide_eq_true_iff, Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro hf c hc
    have hcf := hf c hc
    rw [natLt_eval] at hcf
    simpa using hcf
  · intro hf c hc
    rw [natLt_eval]
    simpa using hf c hc

/-- **The threshold matches.** The aligned target on a genuine MAX 2SAT
instance, and `frameCount + 3q + 1` on a wide-clause one — `frameCode` computes
the frame arithmetically, and the guard is the same predicate as the
restriction's, read on the concrete clause list. -/
theorem thresholdCode_eval : thresholdCode.eval x = cutThreshold (decodeMaxSat x) := by
  have hprog : thresholdCode.eval x
      = if widths2Test.eval x.1 = true
        then frameCode.eval (parOf.eval x) + 2 * (x.1.length + x.2)
        else frameCode.eval (parOf.eval x) + 6 * x.1.length + 1 := rfl
  rw [hprog, frameCode_eval, cutThreshold]
  change (if widths2Test.eval x.1 = true
          then frameCount (cutM x) (cutQ x) + 2 * (x.1.length + x.2)
          else frameCount (cutM x) (cutQ x) + 6 * x.1.length + 1)
      = (if ∀ c ∈ decodeCNF x.1, c.length ≤ 2
          then frameCount (cutM x) (cutQ x) + 2 * ((decodeCNF x.1).length + x.2)
          else frameCount (cutM x) (cutQ x) + 3 * (cutPairs (decodeCNF x.1)).length + 1)
  by_cases hw : ∀ c ∈ x.1, c.length ≤ 2
  · rw [if_pos ((widths2Test_eval x.1).mpr hw), if_pos ((decodeSat_width_iff x.1).mpr hw),
      length_decodeCNF]
  · rw [if_neg (fun hc ↦ hw ((widths2Test_eval x.1).mp hc)),
      if_neg (fun hc ↦ hw ((decodeSat_width_iff x.1).mp hc)),
      show (cutPairs (decodeCNF x.1)).length = cutQ x from rfl, cutQ_eq]
    ring

/-! ## Adequacy

The decoded output graph is the framework graph, read through the numbering
`cutEquiv`. Everything above feeds this: the vertex count gives the bijection,
the edge-list equation gives the adjacency correspondence, and the threshold
matches. `exists_cut_iff_of_equiv` — the same counting-invariance lemma the
representation pair uses — transports the cut, and the abstract reduction's
own correctness closes the chain. -/

/-- The output vertex bijection: the numbering, read as positions of the output
vertex list. -/
noncomputable def cutVEquiv (x : MaxSatTy.denote) :
    CutNode (cutM x) (cutQ x) ≃ Fin (maxSat2ToCutCode.eval x).1.length :=
  (cutEquiv (cutM x) (cutQ x)).trans (finCongr (length_vertsCode x).symm)

@[simp] theorem cutVEquiv_val (x : MaxSatTy.denote) (v : CutNode (cutM x) (cutQ x)) :
    ((cutVEquiv x v : Fin (maxSat2ToCutCode.eval x).1.length) : ℕ)
      = cutNum (cutM x) (cutQ x) v := rfl

/-- **The round trip**: adjacency of the framework graph is adjacency of the
decoded output, across `cutVEquiv`. The edge-list equation supplies both
directions, the numbering being injective. -/
theorem cutGraph_adj_decode (x : MaxSatTy.denote) (u v : CutNode (cutM x) (cutQ x)) :
    (cutGraph (cutM x) (cutPairs (decodeCNF x.1))).Adj u v
      ↔ (decodeGraph (maxSat2ToCutCode.eval x)).G.Adj (cutVEquiv x u) (cutVEquiv x v) := by
  have hedges : (maxSat2ToCutCode.eval x).2.1
      = (cutEdges (cutM x) (cutPairs (decodeCNF x.1))).map (cutNum2 (cutM x) (cutQ x)) :=
    edgesCode_eval x
  have hmem : ∀ a b : CutNode (cutM x) (cutQ x),
      (cutNum (cutM x) (cutQ x) a, cutNum (cutM x) (cutQ x) b)
          ∈ (cutEdges (cutM x) (cutPairs (decodeCNF x.1))).map (cutNum2 (cutM x) (cutQ x))
        ↔ (a, b) ∈ cutEdges (cutM x) (cutPairs (decodeCNF x.1)) := fun a b ↦ by
    rw [show (cutNum (cutM x) (cutQ x) a, cutNum (cutM x) (cutQ x) b)
        = cutNum2 (cutM x) (cutQ x) (a, b) from rfl]
    exact List.mem_map_of_injective cutNum2_inj
  rw [decodeGraph_adj, cutVEquiv_val, cutVEquiv_val, hedges, hmem, hmem,
    show cutGraph (cutM x) (cutPairs (decodeCNF x.1))
      = ofEdgeList (cutEdges (cutM x) (cutPairs (decodeCNF x.1))) from rfl, ofEdgeList_adj]
  refine and_congr
    ⟨fun h hc ↦ h ((cutVEquiv x).injective hc), fun h hc ↦ h (congrArg (cutVEquiv x) hc)⟩ Iff.rfl

/-- **MAX 2SAT → SIMPLE MAX CUT, certified.** The decoded output graph is the
framework graph up to the numbering; `exists_cut_iff_of_equiv` transports the
cut and the abstract reduction closes the chain. -/
def maxSat2ToSimpleMaxCutCertified :
    CertifiedReduction Concrete.MAX_2SAT Concrete.SIMPLE_MAX_CUT where
  code := maxSat2ToCutCode
  correct x := by
    have hk : (decodeGraph (maxSat2ToCutCode.eval x)).k = cutThreshold (decodeMaxSat x) :=
      thresholdCode_eval x
    change MAX_2SAT (decodeMaxSat x) ↔ SIMPLE_MAX_CUT (decodeGraph (maxSat2ToCutCode.eval x))
    rw [← simpleMaxCut_maxSat2ToCutMap_iff (decodeMaxSat x)]
    change (∃ χ : CutNode (cutM x) (cutQ x) → Bool,
        cutThreshold (decodeMaxSat x)
          ≤ cutSize (cutGraph (cutM x) (cutPairs (decodeCNF x.1))) χ)
      ↔ (∃ χ : (decodeGraph (maxSat2ToCutCode.eval x)).V → Bool,
        (decodeGraph (maxSat2ToCutCode.eval x)).k
          ≤ cutSize (decodeGraph (maxSat2ToCutCode.eval x)).G χ)
    rw [hk]
    exact exists_cut_iff_of_equiv (cutVEquiv x) (cutGraph_adj_decode x)
      (cutThreshold (decodeMaxSat x))

end Cert
end Hardness

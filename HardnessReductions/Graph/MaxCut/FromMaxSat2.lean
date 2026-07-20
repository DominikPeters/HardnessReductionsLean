import HardnessReductions.Graph.MaxCut
import HardnessReductions.Logic.MaxSat
import HardnessReductions.Logic.Slots

/-!
# MAX 2SAT → SIMPLE MAX CUT

Garey–Johnson–Stockmeyer's Theorem 1.2. This file is the first half: the
*split*, which puts the source formula into the normal form the graph
construction reads.

## Why a split at all

The graph's clause edge joins the two literal nodes of a clause, and an edge of
a `SimpleGraph` is a set. Two clauses naming the same pair of literals would
therefore contribute one edge where the counting argument needs two, and the
reduction would be wrong — not by a constant, but by however many duplicate
clauses the input happens to contain. This is what GJS's "we may assume that no
two clauses are identical" is really assuming away, and
`Graph/MaxCut.lean`'s duplicate-edge example is the same fact from the other
side.

Their repair, done here: replace each clause `(u ∨ v)` by `(u ∨ cᵢ)` and
`(v ∨ ¬cᵢ)` over a variable `cᵢ` fresh to clause `i`, and raise the threshold by
the clause count. Every split clause then contains a variable no other clause
mentions, so the blocks cannot collide, and within a block the two clauses carry
`cᵢ` at opposite polarities, so they cannot collide either.

The fresh name is a *tagged tuple of the input*, per the house rule: `cᵢ` is the
clause index, injected on the right of `CutVar φ = V ⊕ Fin φ.length`.

## The empty clause, and why the `aᵢ ≠ bᵢ` guard survives

GJS write the split for clauses "of exactly two literals", and the slot
apparatus (`Logic/Slots.lean`, at width two) discharges that positionally for
clauses of width one — a slot past the clause's width rereads its first literal,
and `[l, cᵢ]`, `[l, ¬cᵢ]` is the right block.

The clause of width *zero* is a genuinely different matter, and it is the reason
this reduction cannot borrow MAX 2SAT's own guarding trick. A construction from
3SAT may reject an empty clause outright, because a formula containing one is
unsatisfiable and so a no-instance anyway (`widthsOk_of_satisfiable`). Here the
source problem *counts*: a formula with an empty clause is a perfectly good
yes-instance as long as enough of its other clauses can be satisfied. So the
empty clause has to be represented, not excluded.

`splitLit` represents it by reading `cᵢ` itself — the block becomes `[cᵢ, cᵢ]`,
`[¬cᵢ, ¬cᵢ]`, which is satisfied exactly once however `cᵢ` falls, matching the
empty clause's contribution of zero with the block's base of one. The price is
that a block's two literals coincide, so its clause edge would be a *loop*; and
that is exactly what GJS's `aᵢ ≠ bᵢ` side condition on `A₂` is for. The guard is
vacuous for every nonempty clause and fires only here.

## What the split is worth

`numSat_splitCNF_le` — the upper bound — needs no hypothesis at all: a block
contributes at most one more than its source clause, whatever the widths, so a
junk-width input cannot cheat. `exists_numSat_splitCNF` is where the width bound
is spent, through `exists_slotHolds_of_sat` at width two.
-/

namespace Hardness

variable {V : Type*} {φ : CNF V}

/-! ## The split -/

/-- The variables of the split formula: the source's, plus one fresh variable
per source clause. -/
abbrev CutVar (φ : CNF V) : Type _ := V ⊕ Fin φ.length

/-- The fresh literal of clause `i`, at polarity `b`. -/
def freshLit (φ : CNF V) (i : Fin φ.length) (b : Bool) : Literal (CutVar φ) :=
  ⟨Sum.inr i, b⟩

/-- The literal the split reads at slot `t` of clause `i`: the slot's literal
embedded, or — at a slot reading nothing, which happens exactly for an empty
clause — the clause's own fresh variable, positively at slot `0` and negatively
at slot `1`. That choice makes the empty clause's block satisfied exactly once,
which is what its source contribution of zero calls for. -/
def splitLit (φ : CNF V) (i : Fin φ.length) (t : Fin 2) : Literal (CutVar φ) :=
  match slotLit? φ ((i, t) : Slot φ 2) with
  | some l => ⟨Sum.inl l.var, l.polarity⟩
  | none => ⟨Sum.inr i, t == 0⟩

/-- The two clauses replacing source clause `i`. -/
def splitBlock (φ : CNF V) (i : Fin φ.length) : CNF (CutVar φ) :=
  [[splitLit φ i 0, freshLit φ i true], [splitLit φ i 1, freshLit φ i false]]

/-- The split formula: two clauses per source clause. -/
def splitCNF (φ : CNF V) : CNF (CutVar φ) :=
  (List.finRange φ.length).flatMap (splitBlock φ)

theorem length_splitCNF (φ : CNF V) : (splitCNF φ).length = 2 * φ.length := by
  rw [splitCNF, List.length_flatMap,
    sum_map_const (g := fun a ↦ (splitBlock φ a).length) (m := 2) (fun _ _ ↦ rfl),
    List.length_finRange]
  omega

/-! ## Reading the split back -/

/-- A split literal that holds, at a slot whose fresh polarity the assignment
contradicts, comes from the source clause and satisfies it.

The hypothesis is what excludes the empty clause: there `splitLit` *is* the
fresh literal, and the assignment cannot both contradict it and make it
hold. -/
theorem sat_of_holds_splitLit {τ : CutVar φ → Bool} {i : Fin φ.length} {t : Fin 2}
    (hc : τ (Sum.inr i) ≠ (t == 0)) (hh : (splitLit φ i t).Holds τ) :
    Clause.Sat (fun v ↦ τ (Sum.inl v)) (φ[i.1]'i.isLt) := by
  unfold splitLit at hh
  match hl : slotLit? φ ((i, t) : Slot φ 2) with
  | some l =>
    rw [hl] at hh
    exact ⟨l, slotLit?_mem hl, hh⟩
  | none =>
    rw [hl] at hh
    exact absurd hh hc

/-- A block is satisfied at most once more than its source clause — with no
hypothesis on the widths, so the bound holds on junk input too. -/
theorem numSat_splitBlock_le (φ : CNF V) (i : Fin φ.length) (τ : CutVar φ → Bool) :
    (splitBlock φ i).numSat τ
      ≤ 1 + (if Clause.Sat (fun v ↦ τ (Sum.inl v)) (φ[i.1]'i.isLt) then 1 else 0) := by
  have hsplit : ∀ b : Bool, (splitLit φ i (if b then 1 else 0)).Holds τ →
      τ (Sum.inr i) = b →
      Clause.Sat (fun v ↦ τ (Sum.inl v)) (φ[i.1]'i.isLt) := by
    intro b hh hb
    refine sat_of_holds_splitLit ?_ hh
    rw [hb]
    cases b <;> simp
  rw [CNF.numSat, splitBlock, List.countP_cons, List.countP_cons, List.countP_nil]
  have h1 : Clause.Sat τ [splitLit φ i 0, freshLit φ i true]
      ↔ (splitLit φ i 0).Holds τ ∨ τ (Sum.inr i) = true := Clause.sat_pair_iff
  have h2 : Clause.Sat τ [splitLit φ i 1, freshLit φ i false]
      ↔ (splitLit φ i 1).Holds τ ∨ τ (Sum.inr i) = false := Clause.sat_pair_iff
  cases hb : τ (Sum.inr i)
  · -- the fresh variable is false: block 2 is free, block 1 costs the source
    have hs2 : Clause.Sat τ [splitLit φ i 1, freshLit φ i false] := h2.mpr (Or.inr hb)
    by_cases hs1 : Clause.Sat τ [splitLit φ i 0, freshLit φ i true]
    · have : Clause.Sat (fun v ↦ τ (Sum.inl v)) (φ[i.1]'i.isLt) := by
        rcases h1.mp hs1 with hh | hh
        · exact hsplit false (by simpa using hh) hb
        · exact absurd (hb ▸ hh) (by simp)
      simp [hs1, hs2, this]
    · simp [hs1, hs2]
  · -- the fresh variable is true: block 1 is free, block 2 costs the source
    have hs1 : Clause.Sat τ [splitLit φ i 0, freshLit φ i true] := h1.mpr (Or.inr hb)
    by_cases hs2 : Clause.Sat τ [splitLit φ i 1, freshLit φ i false]
    · have : Clause.Sat (fun v ↦ τ (Sum.inl v)) (φ[i.1]'i.isLt) := by
        rcases h2.mp hs2 with hh | hh
        · exact hsplit true (by simpa using hh) hb
        · exact absurd (hb ▸ hh) (by simp)
      simp [hs1, hs2, this]
    · simp [hs1, hs2]

/-- **The upper bound**: the split formula is satisfied at most `p` more times
than the source. Hypothesis-free, so it bounds junk input as well. -/
theorem numSat_splitCNF_le (φ : CNF V) (τ : CutVar φ → Bool) :
    (splitCNF φ).numSat τ ≤ φ.length + φ.numSat (fun v ↦ τ (Sum.inl v)) := by
  classical
  have key : φ.numSat (fun v ↦ τ (Sum.inl v))
      = ((List.finRange φ.length).map fun i ↦
          if Clause.Sat (fun v ↦ τ (Sum.inl v)) (φ[i.1]'i.isLt) then 1 else 0).sum := by
    rw [CNF.numSat, countP_eq_sum_map, ← map_finRange_getElem φ fun c ↦
      if decide (Clause.Sat (fun v ↦ τ (Sum.inl v)) c) = true then 1 else 0]
    simp
  rw [splitCNF, CNF.numSat, countP_flatMap]
  refine le_trans (sum_map_le_sum_map fun i _ ↦ numSat_splitBlock_le φ i τ) (le_of_eq ?_)
  rw [sum_map_add, key]
  congr 1
  rw [sum_map_const (g := fun _ : Fin φ.length ↦ 1) (m := 1) (fun _ _ ↦ rfl),
    List.length_finRange]
  omega

/-! ## Attaining the bound

The other direction, and the only place the width bound is spent. The fresh
variable is *pointed at* the literal slot one reads: if that literal already
holds, `cᵢ` is set true and the block's second clause is satisfied by the source;
otherwise `cᵢ` is false, the second clause is satisfied by `¬cᵢ`, and a satisfied
source clause must then be holding at slot zero — which is exactly what
`exists_slotHolds_of_sat` delivers at width two. -/

/-- The value the construction gives clause `i`'s fresh variable. -/
def splitFresh (φ : CNF V) (σ : V → Bool) (i : Fin φ.length) : Bool :=
  match slotLit? φ ((i, 1) : Slot φ 2) with
  | some l => decide (l.Holds σ)
  | none => false

/-- The assignment the construction gives the split formula. -/
def splitAssign (φ : CNF V) (σ : V → Bool) : CutVar φ → Bool :=
  Sum.elim σ (splitFresh φ σ)

@[simp] theorem splitAssign_inl (φ : CNF V) (σ : V → Bool) (v : V) :
    splitAssign φ σ (Sum.inl v) = σ v := rfl

/-- At a slot that reads a literal, the split literal holds exactly when that
literal does. -/
theorem holds_splitLit_iff {σ : V → Bool} {i : Fin φ.length} {t : Fin 2} {l : Literal V}
    (hl : slotLit? φ ((i, t) : Slot φ 2) = some l) :
    (splitLit φ i t).Holds (splitAssign φ σ) ↔ l.Holds σ := by
  unfold splitLit
  rw [hl]
  exact Iff.rfl

/-- **The block attains its bound** under the pointed assignment. -/
theorem le_numSat_splitBlock (hw : ∀ c ∈ φ, c.length ≤ 2) (σ : V → Bool) (i : Fin φ.length) :
    1 + (if Clause.Sat σ (φ[i.1]'i.isLt) then 1 else 0)
      ≤ (splitBlock φ i).numSat (splitAssign φ σ) := by
  set τ := splitAssign φ σ with hτ
  have hfresh : τ (Sum.inr i) = splitFresh φ σ i := rfl
  have h1 : Clause.Sat τ [splitLit φ i 0, freshLit φ i true]
      ↔ (splitLit φ i 0).Holds τ ∨ τ (Sum.inr i) = true := Clause.sat_pair_iff
  have h2 : Clause.Sat τ [splitLit φ i 1, freshLit φ i false]
      ↔ (splitLit φ i 1).Holds τ ∨ τ (Sum.inr i) = false := Clause.sat_pair_iff
  have hcount : (splitBlock φ i).numSat τ
      = (if Clause.Sat τ [splitLit φ i 0, freshLit φ i true] then 1 else 0)
        + (if Clause.Sat τ [splitLit φ i 1, freshLit φ i false] then 1 else 0) := by
    rw [CNF.numSat, splitBlock, List.countP_cons, List.countP_cons, List.countP_nil]
    by_cases ha : Clause.Sat τ [splitLit φ i 0, freshLit φ i true] <;>
      by_cases hb : Clause.Sat τ [splitLit φ i 1, freshLit φ i false] <;>
      simp [ha, hb]
  rw [hcount]
  -- one clause of the block is always satisfied, by the fresh literal
  have hbase : Clause.Sat τ [splitLit φ i 0, freshLit φ i true]
      ∨ Clause.Sat τ [splitLit φ i 1, freshLit φ i false] := by
    cases hf : τ (Sum.inr i)
    · exact Or.inr (h2.mpr (Or.inr hf))
    · exact Or.inl (h1.mpr (Or.inr hf))
  by_cases hsat : Clause.Sat σ (φ[i.1]'i.isLt)
  · -- a satisfied source clause satisfies *both* clauses of the block
    have hboth : Clause.Sat τ [splitLit φ i 0, freshLit φ i true]
        ∧ Clause.Sat τ [splitLit φ i 1, freshLit φ i false] := by
      -- the clause is nonempty, so both slots read literals
      have hne : 0 < (φ[i.1]'i.isLt).length := by
        obtain ⟨l, hl, -⟩ := hsat
        exact List.length_pos_of_mem hl
      obtain ⟨l1, hl1, -⟩ := exists_slotLit? (s := ((i, 1) : Slot φ 2)) hne
      have hfr : splitFresh φ σ i = decide (l1.Holds σ) := by
        unfold splitFresh
        rw [hl1]
      cases hd : decide (l1.Holds σ)
      · -- slot one fails, so a satisfied clause must hold at slot zero
        have hnot : ¬l1.Holds σ := by simpa using hd
        have hf : τ (Sum.inr i) = false := by rw [hfresh, hfr, hd]
        obtain ⟨t, ht⟩ := exists_slotHolds_of_sat (w := 2)
          (hw _ (List.getElem_mem i.isLt)) hsat
        have ht01 : t = 0 ∨ t = 1 := by
          have hlt := t.isLt
          have h : t.val = 0 ∨ t.val = 1 := by omega
          exact h.imp Fin.ext Fin.ext
        rcases ht01 with rfl | rfl
        · obtain ⟨l0, hl0⟩ := exists_slotLit?_of_slotHolds ht
          exact ⟨h1.mpr (Or.inl ((holds_splitLit_iff hl0).mpr ((slotHolds_iff hl0).mp ht))),
            h2.mpr (Or.inr hf)⟩
        · exact absurd ((slotHolds_iff hl1).mp ht) hnot
      · -- slot one holds, so the source satisfies the block's second clause
        have hholds : l1.Holds σ := by simpa using hd
        have hf : τ (Sum.inr i) = true := by rw [hfresh, hfr, hd]
        exact ⟨h1.mpr (Or.inr hf), h2.mpr (Or.inl ((holds_splitLit_iff hl1).mpr hholds))⟩
    rw [if_pos hsat, if_pos hboth.1, if_pos hboth.2]
  · rw [if_neg hsat]
    rcases hbase with hb | hb
    · rw [if_pos hb]
      omega
    · rw [if_pos hb]
      omega

/-- **The split is worth exactly `p`**: the pointed assignment satisfies `p`
more clauses of the split formula than `σ` does of the source. -/
theorem le_numSat_splitCNF (hw : ∀ c ∈ φ, c.length ≤ 2) (σ : V → Bool) :
    φ.length + φ.numSat σ ≤ (splitCNF φ).numSat (splitAssign φ σ) := by
  have key : φ.numSat σ
      = ((List.finRange φ.length).map fun i ↦
          if Clause.Sat σ (φ[i.1]'i.isLt) then 1 else 0).sum := by
    rw [CNF.numSat, countP_eq_sum_map, ← map_finRange_getElem φ fun c ↦
      if decide (Clause.Sat σ c) = true then 1 else 0]
    simp
  have hR : (splitCNF φ).numSat (splitAssign φ σ)
      = ((List.finRange φ.length).map fun i ↦
          (splitBlock φ i).numSat (splitAssign φ σ)).sum := by
    simp only [splitCNF, CNF.numSat]
    exact countP_flatMap _ _ _
  rw [hR, key]
  refine le_trans (le_of_eq ?_) (sum_map_le_sum_map fun i _ ↦ le_numSat_splitBlock hw σ i)
  rw [sum_map_add (List.finRange φ.length) (fun _ ↦ 1)]
  congr 1
  rw [sum_map_const (g := fun _ : Fin φ.length ↦ 1) (m := 1) (fun _ _ ↦ rfl),
    List.length_finRange]
  omega

/-! ## The equivalence

The two bounds together. Note the asymmetry: the upper bound is hypothesis-free,
so a formula of junk width can never *exceed* the split's budget, while attaining
it needs the width bound. That is the right shape for a reduction whose source
carries the width restriction as a promise-free `Problem.restrict`. -/

/-- **The split step**: the split formula reaches `p + k` exactly when the source
reaches `k`. -/
theorem maxSatAtLeast_splitCNF (hw : ∀ c ∈ φ, c.length ≤ 2) (k : ℕ) :
    (splitCNF φ).MaxSatAtLeast (φ.length + k) ↔ φ.MaxSatAtLeast k := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v ↦ τ (Sum.inl v), ?_⟩
    have := numSat_splitCNF_le φ τ
    omega
  · rintro ⟨σ, hσ⟩
    exact ⟨splitAssign φ σ, le_trans (by omega) (le_numSat_splitCNF hw σ)⟩

end Hardness

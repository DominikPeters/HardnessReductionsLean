import HardnessReductions.Graph.MaxCut
import HardnessReductions.Graph.MaxCut.Framework
import HardnessReductions.Logic.MaxSat
import HardnessReductions.Logic.Slots

/-!
# MAX 2SAT → SIMPLE MAX CUT

Garey–Johnson–Stockmeyer's Theorem 1.2, in three moves: the *split*, which
puts the source formula into the normal form the graph construction reads —
distinct clauses of exactly two literals; a *positional relabeling* of the
split formula's variables along `varSlot`, which is where injectivity is spent
(once, through `CNF.maxSatAtLeast_relabel_of_injOn`) so the graph never
reasons about variable identity; and the *framework*
(`Graph/MaxCut/Framework.lean`), instantiated at the relabeled pairs. This
file holds the split and the composition; the graph lives with the framework.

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
junk-width input cannot cheat. `le_numSat_splitCNF` is where the width bound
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

/-- `splitLit` at a slot that reads a literal: the source literal, tagged into
the left summand. The clean face for a certificate, which decides the branch by
reading the concrete clause. -/
theorem splitLit_some {i : Fin φ.length} {t : Fin 2} {l : Literal V}
    (h : slotLit? φ ((i, t) : Slot φ 2) = some l) :
    splitLit φ i t = ⟨Sum.inl l.var, l.polarity⟩ := by
  unfold splitLit; rw [h]

/-- `splitLit` at a slot that reads nothing — the empty clause: the fresh
literal, positive on side `0`. -/
theorem splitLit_none {i : Fin φ.length} {t : Fin 2}
    (h : slotLit? φ ((i, t) : Slot φ 2) = none) :
    splitLit φ i t = ⟨Sum.inr i, t == 0⟩ := by
  unfold splitLit; rw [h]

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

/-! ## The pair view of the split

The framework consumes a list of literal *pairs*, so "exactly two literals"
is carried by a type. The split's clauses are literally two-literal lists, so
the pair view is the primary object and `splitCNF` its CNF reading — the two
agree definitionally, and every `numSat` lemma above applies unchanged. -/

/-- Read a list of literal pairs as a CNF of two-literal clauses. -/
def cnfOfPairs {W : Type*} (ps : List (Literal W × Literal W)) : CNF W :=
  ps.map fun p ↦ [p.1, p.2]

/-- Counting satisfied pairs is counting satisfied clauses of the pair CNF. -/
theorem numSatPairs_eq_numSat {W : Type*} (σ : W → Bool)
    (ps : List (Literal W × Literal W)) :
    numSatPairs σ ps = (cnfOfPairs ps).numSat σ := by
  rw [numSatPairs, cnfOfPairs, CNF.numSat, List.countP_map]
  refine List.countP_congr fun p _ ↦ ?_
  simp only [Function.comp_apply, decide_eq_true_eq, PairSat]
  exact (Clause.sat_pair_iff).symm

/-- The split, pair by pair. -/
def splitPairs (φ : CNF V) : List (Literal (CutVar φ) × Literal (CutVar φ)) :=
  (List.finRange φ.length).flatMap fun i ↦
    [(splitLit φ i 0, freshLit φ i true), (splitLit φ i 1, freshLit φ i false)]

/-- The split formula *is* the pair CNF of the split pairs. -/
theorem splitCNF_eq_cnfOfPairs (φ : CNF V) : splitCNF φ = cnfOfPairs (splitPairs φ) := by
  rw [splitCNF, splitPairs, cnfOfPairs, List.map_flatMap]
  rfl

/-- Two pairs per source clause. -/
theorem length_splitPairs (φ : CNF V) : (splitPairs φ).length = 2 * φ.length := by
  have h := length_splitCNF φ
  rwa [splitCNF_eq_cnfOfPairs, cnfOfPairs, List.length_map] at h

/-- `splitLit` never carries another block's fresh variable: its variable is a
source variable or its own block's index. -/
theorem splitLit_var_ne_inr {i i' : Fin φ.length} {t : Fin 2} (hne : i ≠ i') :
    (splitLit φ i t).var ≠ Sum.inr i' := by
  unfold splitLit
  match hl : slotLit? φ ((i, t) : Slot φ 2) with
  | some l => simp
  | none => simpa using hne

/-- Nor is it its own fresh literal at the opposite polarity — a slot that
reads nothing carries the fresh polarity `t == 0`, never its negation. -/
theorem splitLit_ne_fresh_neg (i : Fin φ.length) (t : Fin 2) :
    splitLit φ i t ≠ ⟨Sum.inr i, !(t == 0)⟩ := by
  unfold splitLit
  match hl : slotLit? φ ((i, t) : Slot φ 2) with
  | some l => simp
  | none => simp

/-- **The split pairs are distinct as clauses** — GJS's "we may assume that no
two clauses are identical", discharged by the construction: every pair carries
its block's fresh variable, at opposite polarities within a block. This is
exactly the faithfulness input the framework consumes. -/
theorem nodup_splitPairSyms (φ : CNF V) :
    ((splitPairs φ).map fun p ↦ s(p.1, p.2)).Nodup := by
  rw [splitPairs, List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · -- within a block: the fresh polarities differ
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_iff, List.nodup_nil, and_true]
    intro hc
    rcases Sym2.eq_iff.mp hc with ⟨-, h2⟩ | ⟨h1, -⟩
    · simp [freshLit] at h2
    · exact absurd h1 (by simpa [freshLit] using splitLit_ne_fresh_neg (φ := φ) i 0)
  · -- across blocks: the fresh variable
    refine (List.nodup_finRange _).imp_of_mem fun _ _ hne ↦ ?_
    simp only [Function.onFun, List.map_cons, List.map_nil, List.disjoint_left,
      List.mem_cons, List.not_mem_nil, or_false]
    rename_i i i' _ _
    rintro s (rfl | rfl) (hc | hc) <;>
      rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact hne (by simpa [freshLit] using congrArg Literal.var h2)
        | exact absurd (by simpa [freshLit] using congrArg Literal.var h1)
            (splitLit_var_ne_inr hne)

/-! ## Relabeling into the framework's variable index

The framework wants variables in `Fin m`. `varSlot` supplies the positional
labels — total thanks to its dummy slot, whose ladder in the framework is free
and untouched — and the existing relabel lemmas transport the count. This is
the only place variable identity is ever reasoned about. -/

section Relabel

variable [DecidableEq V]

/-- The variable list behind the relabeling: the source's variables first,
then the fresh block. *Structured*, not `cnfVars (splitCNF φ)` — the two list
the same variables (up to slots the split never reads), but this order gives
the fresh variable of clause `i` the position `n₀ + i` by *arithmetic*, which
is what the certificate's program can compute; the split formula's own
occurrence order interleaves the two families and would have to be replayed
label by label. -/
def cutVarList (φ : CNF V) : List (CutVar φ) :=
  (cnfVars φ).map Sum.inl ++ (List.finRange φ.length).map Sum.inr

/-- Every variable of the split formula is listed: a split literal's variable
is a source literal's (which `cnfVars` lists) or a clause index (which the
fresh block lists). -/
theorem mem_cutVarList_of_mem_vars {u : CutVar φ} (hu : u ∈ (splitCNF φ).vars) :
    u ∈ cutVarList φ := by
  obtain ⟨c, hc, l, hl, rfl⟩ := hu
  rw [splitCNF, List.mem_flatMap] at hc
  obtain ⟨i, -, hci⟩ := hc
  rw [cutVarList, List.mem_append, List.mem_map]
  have hfresh : ∀ b : Bool, (freshLit φ i b).var ∈ (List.finRange φ.length).map Sum.inr :=
    fun b ↦ List.mem_map_of_mem (List.mem_finRange i)
  have hsplit : ∀ t : Fin 2, (splitLit φ i t).var ∈ ((cnfVars φ).map Sum.inl : List (CutVar φ))
      ∨ (splitLit φ i t).var ∈ (List.finRange φ.length).map Sum.inr := by
    intro t
    unfold splitLit
    match hlit : slotLit? φ ((i, t) : Slot φ 2) with
    | some l' =>
      exact Or.inl (List.mem_map_of_mem
        (mem_cnfVars (List.getElem_mem i.isLt) (slotLit?_mem hlit)))
    | none =>
      exact Or.inr (List.mem_map_of_mem (List.mem_finRange i))
  rw [splitBlock, List.mem_cons, List.mem_singleton] at hci
  rcases hci with rfl | rfl <;>
    rw [List.mem_cons, List.mem_singleton] at hl <;>
    rcases hl with rfl | rfl
  · rcases hsplit 0 with h | h
    · exact Or.inl (List.mem_map.mp h)
    · exact Or.inr h
  · exact Or.inr (hfresh true)
  · rcases hsplit 1 with h | h
    · exact Or.inl (List.mem_map.mp h)
    · exact Or.inr h
  · exact Or.inr (hfresh false)

theorem length_cutVarList (φ : CNF V) :
    (cutVarList φ).length = (cnfVars φ).length + φ.length := by
  rw [cutVarList, List.length_append, List.length_map, List.length_map, List.length_finRange]

/-- The framework's variable index: positions in the structured variable list,
plus `varSlot`'s dummy slot — `n₀ + p + 1` in all. -/
def cutIndex (φ : CNF V) : ℕ := (cutVarList φ).length + 1

/-- The variable index in closed form — the shape a certificate computes. -/
theorem cutIndex_eq (φ : CNF V) : cutIndex φ = (cnfVars φ).length + φ.length + 1 := by
  rw [cutIndex, length_cutVarList]

/-- The positional relabeling. -/
def cutRelab (φ : CNF V) : CutVar φ → Fin (cutIndex φ) :=
  varSlot (cutVarList φ)

/-- The split pairs, relabeled positionally: the framework's input. -/
def cutPairs (φ : CNF V) :
    List (Literal (Fin (cutIndex φ)) × Literal (Fin (cutIndex φ))) :=
  (splitPairs φ).map fun p ↦ (p.1.relabel (cutRelab φ), p.2.relabel (cutRelab φ))

theorem length_cutPairs (φ : CNF V) : (cutPairs φ).length = 2 * φ.length := by
  rw [cutPairs, List.length_map, length_splitPairs]

/-- Reading the relabeled pairs as a CNF is relabeling the split formula. -/
theorem cnfOfPairs_cutPairs (φ : CNF V) :
    cnfOfPairs (cutPairs φ) = (splitCNF φ).relabel (cutRelab φ) := by
  rw [splitCNF_eq_cnfOfPairs, cnfOfPairs, cnfOfPairs, cutPairs, CNF.relabel,
    List.map_map, List.map_map]
  rfl

omit [DecidableEq V] in
/-- Both literals of a split pair occur in the split formula — the membership
that lets `varSlot`'s injectivity apply to them. -/
theorem mem_vars_of_splitPairs {p : Literal (CutVar φ) × Literal (CutVar φ)}
    (hp : p ∈ splitPairs φ) :
    p.1.var ∈ (splitCNF φ).vars ∧ p.2.var ∈ (splitCNF φ).vars := by
  have hc : [p.1, p.2] ∈ splitCNF φ := by
    rw [splitCNF_eq_cnfOfPairs, cnfOfPairs]
    exact List.mem_map_of_mem hp
  exact ⟨CNF.mem_vars hc (by simp), CNF.mem_vars hc (by simp)⟩

/-- The relabeling is injective on the occurring variables. -/
theorem injOn_cutRelab (φ : CNF V) : Set.InjOn (cutRelab φ) (splitCNF φ).vars :=
  fun _ hu _ hv h ↦
    varSlot_inj (mem_cutVarList_of_mem_vars hu) (mem_cutVarList_of_mem_vars hv) h

/-! ### The relabeling, positionally

The certificate must reproduce not just *which* variable index a literal gets
but *what number* it is. Both blocks of `cutVarList` answer by arithmetic: a
source variable sits at its position in `cnfVars`, and the fresh variable of
clause `i` at `n₀ + i`. -/

theorem mem_cutVarList_inl {v : V} (hv : v ∈ cnfVars φ) :
    (Sum.inl v : CutVar φ) ∈ cutVarList φ :=
  List.mem_append_left _ (List.mem_map_of_mem hv)

theorem mem_cutVarList_inr (i : Fin φ.length) : (Sum.inr i : CutVar φ) ∈ cutVarList φ :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))

theorem cutRelab_inl_val {v : V} (hv : v ∈ cnfVars φ) :
    (cutRelab φ (Sum.inl v)).1 = (varSlot (cnfVars φ) v).1 :=
  (varSlot_val_append_left (l := (List.finRange φ.length).map Sum.inr)
    (List.mem_map_of_mem hv)).trans (varSlot_val_map Sum.inl_injective hv)

theorem cutRelab_inr_val (i : Fin φ.length) :
    (cutRelab φ (Sum.inr i)).1 = (cnfVars φ).length + i.1 := by
  refine (varSlot_val_append_right (vs := (cnfVars φ).map Sum.inl)
    (l := (List.finRange φ.length).map Sum.inr) (v := (Sum.inr i : CutVar φ))
    (by simp) (List.mem_map_of_mem (List.mem_finRange i))).trans ?_
  rw [List.length_map, varSlot_val_map Sum.inr_injective (List.mem_finRange i),
    varSlot_val_of_mem (List.mem_finRange i), List.idxOf_finRange]

/-! ### The pairs, source clause by source clause -/

/-- The pair source clause `i` contributes on side `t`, after relabeling: the
slot's literal against the clause's fresh literal, positive on side `0`. -/
def cutPair (φ : CNF V) (i : Fin φ.length) (t : Fin 2) :
    Literal (Fin (cutIndex φ)) × Literal (Fin (cutIndex φ)) :=
  ((splitLit φ i t).relabel (cutRelab φ), (freshLit φ i (t == 0)).relabel (cutRelab φ))

/-- The framework's input, regrouped by source clause — the shape a program
iterating the concrete clause list once can emit. -/
theorem cutPairs_eq_flatMap (φ : CNF V) :
    cutPairs φ = (List.finRange φ.length).flatMap fun i ↦ [cutPair φ i 0, cutPair φ i 1] := by
  rw [cutPairs, splitPairs, List.map_flatMap]
  rfl

/-- Pair `2i` and pair `2i + 1` are the two the source clause `i` contributes:
the index correspondence the certificate's rail attachments depend on. -/
theorem getElem?_cutPairs (φ : CNF V) (i : ℕ) :
    (cutPairs φ)[2 * i]? = (List.finRange φ.length)[i]?.map (fun k ↦ cutPair φ k 0) ∧
      (cutPairs φ)[2 * i + 1]? =
        (List.finRange φ.length)[i]?.map (fun k ↦ cutPair φ k 1) := by
  rw [cutPairs_eq_flatMap]
  exact getElem?_flatMap_two _ _ _ i

theorem getElem_cutPairs_zero (φ : CNF V) (i : Fin φ.length)
    (h : 2 * i.1 < (cutPairs φ).length) : (cutPairs φ)[2 * i.1] = cutPair φ i 0 := by
  have hf : (List.finRange φ.length)[i.1]? = some i := by
    rw [List.getElem?_eq_getElem (by simpa using i.isLt)]; simp
  have hp := (getElem?_cutPairs φ i.1).1
  rw [List.getElem?_eq_getElem h, hf] at hp
  simpa using hp

theorem getElem_cutPairs_one (φ : CNF V) (i : Fin φ.length)
    (h : 2 * i.1 + 1 < (cutPairs φ).length) : (cutPairs φ)[2 * i.1 + 1] = cutPair φ i 1 := by
  have hf : (List.finRange φ.length)[i.1]? = some i := by
    rw [List.getElem?_eq_getElem (by simpa using i.isLt)]; simp
  have hp := (getElem?_cutPairs φ i.1).2
  rw [List.getElem?_eq_getElem h, hf] at hp
  simpa using hp

/-! ### The clause edges, regrouped by source clause

The framework indexes its clause blocks by *split pair* (`Fin 2p`); the
certificate emits them by *source clause* (`Fin p`), two per pass. This is the
bridge: one group per source clause, holding the two split pairs' blocks, with
the framework's rail indices `2·(2i)+1 …` reached by arithmetic. -/

/-- The two clause blocks source clause `i` contributes, in the framework's own
vertex type. -/
def cutClauseGroup (φ : CNF V) (i : Fin φ.length) :
    List (CutNode (cutIndex φ) (cutPairs φ).length ×
      CutNode (cutIndex φ) (cutPairs φ).length) :=
  clauseBlock (cutPair φ i 0) ⟨2 * i.1, by rw [length_cutPairs]; omega⟩ ++
    clauseBlock (cutPair φ i 1) ⟨2 * i.1 + 1, by rw [length_cutPairs]; omega⟩

/-- **The framework's clause edges, regrouped by source clause.** -/
theorem clauseEdges_cutPairs (φ : CNF V) :
    clauseEdges (cutPairs φ) = (List.finRange φ.length).flatMap (cutClauseGroup φ) := by
  rw [clauseEdges, flatMap_finRange_two_of_len (length_cutPairs φ)]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [cutClauseGroup, getElem_cutPairs_zero φ i, getElem_cutPairs_one φ i]

/-- Distinctness survives the relabeling: the fresh variables all occur, so
injectivity carries the `Sym2`-`Nodup` across. -/
theorem nodup_cutPairSyms (φ : CNF V) :
    ((cutPairs φ).map fun p ↦ s(p.1, p.2)).Nodup := by
  have hinj : ∀ {a b : Literal (CutVar φ)}, a.var ∈ (splitCNF φ).vars →
      b.var ∈ (splitCNF φ).vars →
      a.relabel (cutRelab φ) = b.relabel (cutRelab φ) → a = b := by
    intro a b ha hb h
    obtain ⟨av, ap⟩ := a
    obtain ⟨bv, bp⟩ := b
    simp only [Literal.relabel, Literal.mk.injEq] at h ⊢
    exact ⟨injOn_cutRelab φ ha hb h.1, h.2⟩
  have hli : ((splitPairs φ).map fun p ↦
        (p.1.relabel (cutRelab φ), p.2.relabel (cutRelab φ))).map (fun p ↦ s(p.1, p.2))
      = ((splitPairs φ).map fun p ↦ s(p.1, p.2)).map
          (Sym2.map (Literal.relabel (cutRelab φ))) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun p _ ↦ rfl
  rw [cutPairs, hli]
  refine (nodup_splitPairSyms φ).map_on ?_
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hp1, hp2⟩ := mem_vars_of_splitPairs hp
  obtain ⟨hr1, hr2⟩ := mem_vars_of_splitPairs hr
  rw [Sym2.map_mk, Sym2.map_mk] at hxy
  rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hinj hp1 hr1 h1, hinj hp2 hr2 h2]
  · rw [hinj hp1 hr2 h1, hinj hp2 hr1 h2]
    exact Sym2.eq_swap

end Relabel

/-! ## The reduction -/

/-- The cut threshold, in the maximization idiom: the aligned target
`frameCount + 2(p + k)` when every source clause has width at most two, and an
unreachable target otherwise, making every junk instance a no-instance for a
reason the proof can state.

The unreachable target is `frameCount + 3q + 1`, not `(cutEdges …).length + 1`:
every clause block contributes at most three edges (`length_clauseBlock_le`),
so this already exceeds the whole edge list, and unlike the list's true length
— which depends on how many blocks the `aᵢ ≠ bᵢ` guard fires on — it is a
closed formula in the two shape parameters. The certificate's program computes
it by arithmetic instead of by measuring a list it would then have to prove
matched edge for edge. -/
def cutThreshold (x : SatThresholdInstance) : ℕ :=
  if ∀ c ∈ x.φ, c.length ≤ 2 then
    frameCount (cutIndex x.φ) (cutPairs x.φ).length + 2 * (x.φ.length + x.k)
  else frameCount (cutIndex x.φ) (cutPairs x.φ).length + 3 * (cutPairs x.φ).length + 1

/-- The instance map: the framework graph of the relabeled split pairs, with
the guarded threshold. -/
def maxSat2ToCutMap (x : SatThresholdInstance) : GraphThresholdInstance where
  V := CutNode (cutIndex x.φ) (cutPairs x.φ).length
  G := cutGraph (cutIndex x.φ) (cutPairs x.φ)
  k := cutThreshold x

/-- The three moves chained, at the aligned threshold: framework export,
relabel transport, split step. -/
theorem exists_cut_iff_maxSat (φ : CNF V) [DecidableEq V]
    (hw : ∀ c ∈ φ, c.length ≤ 2) (k : ℕ) :
    (∃ χ : CutNode (cutIndex φ) (cutPairs φ).length → Bool,
        frameCount (cutIndex φ) (cutPairs φ).length + 2 * (φ.length + k)
          ≤ cutSize (cutGraph (cutIndex φ) (cutPairs φ)) χ)
      ↔ φ.MaxSatAtLeast k := by
  rw [cutAtLeast_iff (nodup_cutPairSyms φ) (φ.length + k)]
  have h2 : (∃ τ, φ.length + k ≤ numSatPairs τ (cutPairs φ))
      ↔ ((splitCNF φ).relabel (cutRelab φ)).MaxSatAtLeast (φ.length + k) :=
    exists_congr fun τ ↦ by rw [numSatPairs_eq_numSat, cnfOfPairs_cutPairs]
  rw [h2, CNF.maxSatAtLeast_relabel_of_injOn (injOn_cutRelab φ),
    maxSatAtLeast_splitCNF hw]

/-- **Correctness of the instance map.** On a wide-clause instance the raised
threshold is unreachable, matching the restriction's no-instance verdict. -/
theorem simpleMaxCut_maxSat2ToCutMap_iff (x : SatThresholdInstance) :
    SIMPLE_MAX_CUT (maxSat2ToCutMap x) ↔ MAX_2SAT x := by
  change (∃ χ : CutNode (cutIndex x.φ) (cutPairs x.φ).length → Bool,
      cutThreshold x ≤ cutSize (cutGraph (cutIndex x.φ) (cutPairs x.φ)) χ) ↔ _
  by_cases hw : ∀ c ∈ x.φ, c.length ≤ 2
  · rw [cutThreshold, if_pos hw, exists_cut_iff_maxSat x.φ hw x.k]
    exact ⟨fun h ↦ ⟨hw, h⟩, fun h ↦ h.2⟩
  · rw [cutThreshold, if_neg hw]
    constructor
    · rintro ⟨χ, hχ⟩
      have hle : cutSize (cutGraph (cutIndex x.φ) (cutPairs x.φ)) χ
          ≤ (cutEdges (cutIndex x.φ) (cutPairs x.φ)).length :=
        cutSize_le_length _ χ
      rw [length_cutEdges] at hle
      have hcl := length_clauseEdges_le (cutPairs x.φ)
      omega
    · rintro ⟨hw', -⟩
      exact absurd hw' hw

/-- **MAX 2SAT reduces to SIMPLE MAX CUT** — Garey–Johnson–Stockmeyer's
Theorem 1.2. -/
def maxSat2ToSimpleMaxCut : MAX_2SAT ⟶ᵣ SIMPLE_MAX_CUT :=
  ⟨maxSat2ToCutMap, fun x ↦ (simpleMaxCut_maxSat2ToCutMap_iff x).symm⟩

end Hardness

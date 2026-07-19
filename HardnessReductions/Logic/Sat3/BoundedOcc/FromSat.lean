import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Dedup
import HardnessReductions.Logic.Sat3.FromSat
import HardnessReductions.Logic.Sat3.BoundedOcc

/-!
# SAT → bounded-occurrence 3SAT

Hardness of `SAT3_OCC3` from SAT, by a total three-stage pipeline on
formulas:

1. `split3` (from `Sat3/FromSat.lean`): clause widths become `≤ 3`;
2. `pad`: widths are normalized into `[2, 3]` — the empty clause is replaced
   by a fixed six-clause unsatisfiable 2-CNF gadget on four fresh variables,
   unit clauses are duplicated with a fresh variable of both polarities;
3. `relabelCycles`: every literal position gets its own fresh variable
   (an occurrence, `CNF.Occ`), and for each original variable the clauses
   `x_o → x_{o'}` cyclically chain its occurrences, forcing them all equal.
   Each fresh variable then occurs once in its home clause and twice in its
   cycle.

The pipeline is total — junk inputs also get width-conforming,
occurrence-bounded outputs — so the SAT → SAT reduction lands in the side
conditions on *every* input, as `Reduction.codRestrict` demands.

All fresh names are tagged tuples of input objects, never counters: stage 2
tags are `Fin ψ.length × Fin 4` (clause index × gadget slot), stage 3 names
are the occurrences of the input formula itself.

The pipeline is certified in `FromSat/Code.lean` and `FromSat/Adequacy.lean`;
`cycleOf_eq` below is the closed form of the cycle construction the
certificate computes.
-/

namespace Hardness

variable {V W : Type*}

/-! ## Stage 2: padding widths into `[2, 3]`

The empty clause cannot be kept (width `0 < 2`), so it is replaced by a fixed
unsatisfiable 2-CNF gadget; a unit clause `[l]` is replaced by the two clauses
`[l, z]` and `[l, ¬z]` with `z` fresh. -/

/-- The six-clause 2-CNF over the four variables `z 0, …, z 3` consisting of
the implication cycle `z 0 → z 1 → z 2 → z 3 → z 0` (forcing all four values
equal), `z 0 ∨ z 1` (not all false) and `¬z 2 ∨ ¬z 3` (not all true). It is
unsatisfiable — even when `z` is not injective. -/
def unsatGadget (z : Fin 4 → V) : CNF V :=
  [[⟨z 0, false⟩, ⟨z 1, true⟩], [⟨z 1, false⟩, ⟨z 2, true⟩],
   [⟨z 2, false⟩, ⟨z 3, true⟩], [⟨z 3, false⟩, ⟨z 0, true⟩],
   [⟨z 0, true⟩, ⟨z 1, true⟩], [⟨z 2, false⟩, ⟨z 3, false⟩]]

/-- The gadget `unsatGadget z` is unsatisfiable. -/
theorem not_satisfiable_unsatGadget (z : Fin 4 → V) :
    ¬(unsatGadget z).Satisfiable := by
  rintro ⟨σ, hσ⟩
  have h₁ := Clause.sat_pair_iff.mp
    (hσ [⟨z 0, false⟩, ⟨z 1, true⟩] (by simp [unsatGadget]))
  have h₂ := Clause.sat_pair_iff.mp
    (hσ [⟨z 1, false⟩, ⟨z 2, true⟩] (by simp [unsatGadget]))
  have h₃ := Clause.sat_pair_iff.mp
    (hσ [⟨z 2, false⟩, ⟨z 3, true⟩] (by simp [unsatGadget]))
  have h₄ := Clause.sat_pair_iff.mp
    (hσ [⟨z 3, false⟩, ⟨z 0, true⟩] (by simp [unsatGadget]))
  have h₅ := Clause.sat_pair_iff.mp
    (hσ [⟨z 0, true⟩, ⟨z 1, true⟩] (by simp [unsatGadget]))
  have h₆ := Clause.sat_pair_iff.mp
    (hσ [⟨z 2, false⟩, ⟨z 3, false⟩] (by simp [unsatGadget]))
  simp only [Literal.Holds] at h₁ h₂ h₃ h₄ h₅ h₆
  cases hb0 : σ (z 0) <;> cases hb1 : σ (z 1) <;> cases hb2 : σ (z 2) <;>
    cases hb3 : σ (z 3) <;> simp_all

/-- Pad a single clause into widths `[2, 3]`, over the four fresh variables
tagged `(i, t)` (`i` the clause's index tag, `t : Fin 4`): the empty clause
becomes the unsatisfiable gadget, a unit clause `[l]` becomes the two clauses
`[l, z]` and `[l, ¬z]` with `z` fresh, and anything longer is kept (embedded
into the extended variable type). -/
def padClause {n : ℕ} (i : Fin n) : Clause W → CNF (W ⊕ (Fin n × Fin 4))
  | [] => unsatGadget fun t ↦ Sum.inr (i, t)
  | [l] => [[l.embed, ⟨Sum.inr (i, 0), true⟩], [l.embed, ⟨Sum.inr (i, 0), false⟩]]
  | l₁ :: l₂ :: c => [(l₁ :: l₂ :: c).map Literal.embed]

/-- Every clause emitted by `padClause` has width two or three, provided the
input clause has width at most three. -/
theorem padClause_width {n : ℕ} (i : Fin n) (c : Clause W) (hc : c.length ≤ 3) :
    ∀ d ∈ padClause i c, 2 ≤ d.length ∧ d.length ≤ 3 := by
  intro d hd
  rcases c with _ | ⟨l, _ | ⟨l₂, c⟩⟩
  · simp only [padClause, unsatGadget, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp
  · simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    rw [List.length_map]
    simp only [List.length_cons] at hc ⊢
    omega

/-- Soundness of `padClause`: an assignment satisfying all emitted clauses
satisfies the original clause, after restriction to the original variables. -/
theorem sat_of_padClause_sat {n : ℕ} (i : Fin n) (c : Clause W)
    (τ : W ⊕ (Fin n × Fin 4) → Bool)
    (h : ∀ d ∈ padClause i c, Clause.Sat τ d) :
    Clause.Sat (fun w ↦ τ (Sum.inl w)) c := by
  rcases c with _ | ⟨l, _ | ⟨l₂, c⟩⟩
  · exact absurd ⟨τ, h⟩ (not_satisfiable_unsatGadget fun t ↦ Sum.inr (i, t))
  · have h₁ := h [l.embed, ⟨Sum.inr (i, 0), true⟩] (by simp [padClause])
    have h₂ := h [l.embed, ⟨Sum.inr (i, 0), false⟩] (by simp [padClause])
    rcases Clause.sat_pair_iff.mp h₁ with hl | hz₁
    · exact ⟨l, List.mem_singleton_self l, hl⟩
    rcases Clause.sat_pair_iff.mp h₂ with hl | hz₂
    · exact ⟨l, List.mem_singleton_self l, hl⟩
    · change τ (Sum.inr (i, 0)) = true at hz₁
      change τ (Sum.inr (i, 0)) = false at hz₂
      rw [hz₁] at hz₂
      simp at hz₂
  · exact (Clause.sat_map_embed _ τ).mp (h _ (by simp [padClause]))

/-- Completeness of `padClause`: a satisfying assignment of the clause
extends — by *any* values on the fresh variables — to all emitted clauses. -/
theorem padClause_sat_of_sat {n : ℕ} (i : Fin n) (c : Clause W) (σ : W → Bool)
    (g : Fin n × Fin 4 → Bool) (h : Clause.Sat σ c) :
    ∀ d ∈ padClause i c, Clause.Sat (Sum.elim σ g) d := by
  rcases c with _ | ⟨l, _ | ⟨l₂, c⟩⟩
  · obtain ⟨l, hl, -⟩ := h
    simp at hl
  · obtain ⟨l', hl', hh⟩ := h
    rw [List.mem_singleton] at hl'
    subst hl'
    intro d hd
    have hemb : Literal.Holds (Sum.elim σ g) (Literal.embed l') := hh
    simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨l'.embed, List.mem_cons_self, hemb⟩
    · exact ⟨l'.embed, List.mem_cons_self, hemb⟩
  · intro d hd
    simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact (Clause.sat_map_embed _ _).mpr h

/-- The padding map on formulas: every clause is padded into width `[2, 3]`;
the fresh variables of the clause with index `i` are the tagged tuples
`Sum.inr (i, t)`. -/
def pad (ψ : CNF W) : CNF (W ⊕ (Fin ψ.length × Fin 4)) :=
  (List.finRange ψ.length).flatMap fun i ↦ padClause i (ψ[i.1]'i.isLt)

/-- Every clause of the padded formula has width two or three, provided the
input widths are at most three. -/
theorem pad_width (ψ : CNF W) (h : ∀ c ∈ ψ, c.length ≤ 3) :
    ∀ d ∈ pad ψ, 2 ≤ d.length ∧ d.length ≤ 3 := by
  intro d hd
  simp only [pad, List.mem_flatMap] at hd
  obtain ⟨i, -, hd⟩ := hd
  exact padClause_width i _ (h _ (List.getElem_mem _)) d hd

/-- Padding preserves and reflects satisfiability. -/
theorem satisfiable_pad_iff (ψ : CNF W) :
    (pad ψ).Satisfiable ↔ ψ.Satisfiable := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun w ↦ τ (Sum.inl w), ?_⟩
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact sat_of_padClause_sat ⟨j, hj⟩ _ τ fun d hd ↦
      hτ d (List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_finRange _, hd⟩)
  · rintro ⟨σ, hσ⟩
    refine ⟨Sum.elim σ fun _ ↦ false, ?_⟩
    intro d hd
    simp only [pad, List.mem_flatMap] at hd
    obtain ⟨i, -, hd⟩ := hd
    exact padClause_sat_of_sat i _ σ _ (hσ _ (List.getElem_mem _)) d hd

/-! ## Stage 3: bounding occurrences by relabeling with equality cycles

Every literal position of the input formula gets its own fresh variable — its
occurrence `CNF.Occ` — and, for each original variable, implication clauses
chain its occurrences cyclically, forcing all fresh copies to take equal
values. Each fresh variable then occurs once in its home clause and at most
twice in the cycle clauses. -/

section RelabelCycles

variable {U : Type*} [DecidableEq U]

/-- The home clause of clause index `i`: each literal position `j` is renamed
to its own fresh variable — the occurrence `⟨i, j⟩` — keeping the polarity. -/
def homeClause (χ : CNF U) (i : Fin χ.length) : Clause χ.Occ :=
  List.ofFn fun j : Fin (χ[i.1]'i.isLt).length ↦
    ⟨⟨i, j⟩, (χ.occLit ⟨i, j⟩).polarity⟩

/-- The home clauses of all clauses of `χ`. -/
def homes (χ : CNF U) : CNF χ.Occ :=
  List.ofFn fun i ↦ homeClause χ i

/-- All occurrences of a formula — the variable list of `relabelCycles χ`. -/
def allOccs (χ : CNF U) : List χ.Occ :=
  (List.finRange χ.length).sigma fun i ↦ List.finRange (χ[i.1]'i.isLt).length

omit [DecidableEq U] in
/-- `allOccs` is complete: every occurrence is listed. -/
theorem mem_allOccs (χ : CNF U) (o : χ.Occ) : o ∈ allOccs χ := by
  obtain ⟨i, j⟩ := o
  exact List.mem_sigma.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩

omit [DecidableEq U] in
/-- `allOccs` has no duplicates. -/
theorem nodup_allOccs (χ : CNF U) : (allOccs χ).Nodup :=
  (List.nodup_finRange _).sigma fun _ ↦ List.nodup_finRange _

/-- The occurrences carrying variable `u` — the fresh copies of `u`. -/
def occsOf (χ : CNF U) (u : U) : List χ.Occ :=
  (allOccs χ).filter fun o ↦ decide ((χ.occLit o).var = u)

/-- Membership in `occsOf` is exactly "carries variable `u`". -/
theorem mem_occsOf {χ : CNF U} {u : U} {o : χ.Occ} :
    o ∈ occsOf χ u ↔ (χ.occLit o).var = u := by
  rw [occsOf, List.mem_filter]
  simp [mem_allOccs]

/-- `occsOf` has no duplicates. -/
theorem nodup_occsOf (χ : CNF U) (u : U) : (occsOf χ u).Nodup :=
  (nodup_allOccs χ).filter _

/-- The variables of `χ`, without duplicates. -/
def cnfVars (χ : CNF U) : List U :=
  ((allOccs χ).map fun o ↦ (χ.occLit o).var).dedup

/-- The rotation underlying the cycle clauses, in closed form over the raw
index: the successor, wrapping to zero at the end. This is the form in which
the certificate (`FromSat/Code.lean`) computes the cycle successor, `Code`
having branches but no `Fin` arithmetic. -/
theorem val_finRotate : ∀ {k : ℕ} (i : Fin k),
    (finRotate k i).1 = if i.1 + 1 = k then 0 else i.1 + 1
  | 0, i => i.elim0
  | k + 1, i => by
    by_cases h : i.1 < k
    · have heq : finRotate (k + 1) i = ⟨i.1 + 1, Nat.succ_lt_succ h⟩ := by
        have h0 := finRotate_of_lt (n := k) h
        have hi : (⟨i.1, h.trans_le k.le_succ⟩ : Fin (k + 1)) = i := Fin.ext rfl
        rwa [hi] at h0
      rw [heq, if_neg (by omega)]
    · have hi : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst hi
      rw [finRotate_last]
      simp

/-- The cycle clauses of `u`: with `os := occsOf χ u`, the implications
`x_{os[i]} → x_{os[i + 1 mod k]}` chaining the occurrences of `u` cyclically —
under any satisfying assignment all fresh copies of `u` are equal. -/
def cycleOf (χ : CNF U) (u : U) : CNF χ.Occ :=
  List.ofFn fun i : Fin (occsOf χ u).length ↦
    [⟨(occsOf χ u)[i.1]'i.isLt, false⟩,
     ⟨(occsOf χ u)[(finRotate _ i).1]'(finRotate _ i).isLt, true⟩]

/-- The cycle clauses in closed form over raw positions: one two-literal
clause per enumerated occurrence of `u`, the cyclic successor read *totally*
(`getD` — positions are in range, so the default is never taken) at the
branch-and-successor index of `val_finRotate`. `getD` takes its index as a
plain number, so the certificate's index arithmetic can be rewritten without
motive trouble; this is the shape `FromSat/Code.lean` computes. -/
theorem cycleOf_eq (χ : CNF U) (u : U) :
    cycleOf χ u = (occsOf χ u).zipIdx.map fun q ↦
      [⟨q.1, false⟩,
       ⟨(occsOf χ u).getD
          (if q.2 + 1 = (occsOf χ u).length then 0 else q.2 + 1) q.1, true⟩] := by
  unfold cycleOf
  refine List.ext_getElem (by simp) fun m hm1 hm2 ↦ ?_
  have hm : m < (occsOf χ u).length := by simpa using hm1
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx]
  simp only [Nat.zero_add]
  have hget : ∀ (a b : ℕ) (hab : a = b) (ha : a < (occsOf χ u).length),
      (occsOf χ u)[a]'ha = (occsOf χ u)[b]'(hab ▸ ha) := fun a b hab ha ↦ by
    subst hab
    rfl
  have hlt : (if m + 1 = (occsOf χ u).length then 0 else m + 1) < (occsOf χ u).length := by
    split <;> omega
  have hgd : ∀ (i : ℕ) (d : χ.Occ) (hi : i < (occsOf χ u).length),
      (occsOf χ u).getD i d = (occsOf χ u)[i]'hi := fun i d hi ↦
    (List.getElem_eq_getD d).symm
  rw [hget _ _ (val_finRotate ⟨m, hm⟩) _, hgd _ _ hlt]

/-- All cycle clauses of all variables of `χ`. -/
def cycles (χ : CNF U) : CNF χ.Occ :=
  (cnfVars χ).flatMap fun u ↦ cycleOf χ u

/-- Stage 3: rename every literal position to its own fresh variable and add,
per original variable, the cycle clauses forcing all its copies equal. -/
def relabelCycles (χ : CNF U) : CNF χ.Occ :=
  homes χ ++ cycles χ

/-- A Boolean function on `Fin k` that is closed under the rotation `i ↦ i + 1`
(truth propagates one step around the cycle) is constant. -/
theorem eq_of_finRotate_closed : ∀ {k : ℕ} (f : Fin k → Bool),
    (∀ i, f i = true → f (finRotate k i) = true) → ∀ i j : Fin k, f i = f j
  | 0, _, _, i, _ => i.elim0
  | n + 1, f, h, i, j => by
    suffices mono : ∀ i' j' : Fin (n + 1), f i' = true → f j' = true by
      cases hi : f i <;> cases hj : f j
      · rfl
      · exact absurd (mono j i hj) (by simp [hi])
      · exact absurd (mono i j hi) (by simp [hj])
      · rfl
    intro i' j' hi'
    -- truth propagates from any position to any position of larger index
    have step : ∀ m (hm : m < n + 1), f ⟨m, hm⟩ = true →
        ∀ m', m ≤ m' → ∀ hm' : m' < n + 1, f ⟨m', hm'⟩ = true := by
      intro m hm hfm m' hmm'
      induction m', hmm' using Nat.le_induction with
      | base => intro hm'; exact hfm
      | succ m' hmm' ih =>
        intro hm'
        have hlt : m' < n + 1 := by omega
        have h' := h ⟨m', hlt⟩ (ih hlt)
        rwa [finRotate_of_lt (show m' < n by omega)] at h'
    -- around the corner: the last position forces position 0
    have hlast : f ⟨n, Nat.lt_succ_self n⟩ = true :=
      step i'.1 i'.isLt hi' n (by omega) (Nat.lt_succ_self n)
    have h0 : f ⟨0, Nat.succ_pos n⟩ = true := by
      have h' := h (Fin.last n) hlast
      rw [finRotate_last] at h'
      simpa using h'
    exact step 0 (Nat.succ_pos n) h0 j'.1 (Nat.zero_le _) j'.isLt

/-- An assignment satisfying the cycle clauses of `u` is constant on the
occurrences of `u`. -/
theorem cycleOf_sat_const {χ : CNF U} {u : U} {τ : χ.Occ → Bool}
    (hτ : ∀ d ∈ cycleOf χ u, Clause.Sat τ d) :
    ∀ o₁ ∈ occsOf χ u, ∀ o₂ ∈ occsOf χ u, τ o₁ = τ o₂ := by
  intro o₁ h₁ o₂ h₂
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h₂
  have key : ∀ i : Fin (occsOf χ u).length,
      τ ((occsOf χ u)[i.1]'i.isLt) = true →
      τ ((occsOf χ u)[(finRotate (occsOf χ u).length i).1]'
        (finRotate (occsOf χ u).length i).isLt) = true := by
    intro i hi
    have hd := hτ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rcases Clause.sat_pair_iff.mp hd with hl | hl
    · simp only [Literal.Holds] at hl
      rw [hi] at hl
      simp at hl
    · exact hl
  exact eq_of_finRotate_closed
    (fun i : Fin (occsOf χ u).length ↦ τ ((occsOf χ u)[i.1]'i.isLt))
    key ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩

/-- Relabeling with cycles preserves and reflects satisfiability. -/
theorem satisfiable_relabelCycles_iff (χ : CNF U) :
    (relabelCycles χ).Satisfiable ↔ χ.Satisfiable := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun u ↦ if h : 0 < (occsOf χ u).length
      then τ ((occsOf χ u)[0]'h) else false, ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    -- the home clause of clause i is satisfied at some position j
    have hhome := hτ (homeClause χ ⟨i, hi⟩)
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩))
    obtain ⟨l', hl', hh'⟩ := hhome
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl'
    set o : χ.Occ := ⟨⟨i, hi⟩, j⟩ with ho
    -- hh' : τ o = (χ.occLit o).polarity
    have hmem : o ∈ occsOf χ ((χ.occLit o).var) := mem_occsOf.mpr rfl
    have hpos : 0 < (occsOf χ ((χ.occLit o).var)).length :=
      List.length_pos_of_mem hmem
    have hvar : (χ.occLit o).var ∈ cnfVars χ :=
      List.mem_dedup.mpr (List.mem_map.mpr ⟨o, mem_allOccs χ o, rfl⟩)
    have hcyc : ∀ d ∈ cycleOf χ ((χ.occLit o).var), Clause.Sat τ d :=
      fun d hd ↦ hτ d (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_, hvar, hd⟩))
    have hconst := cycleOf_sat_const hcyc _ (List.getElem_mem hpos) o hmem
    refine ⟨χ.occLit o, List.getElem_mem _, ?_⟩
    simp only [Literal.Holds]
    rw [dif_pos hpos, hconst]
    exact hh'
  · rintro ⟨σ, hσ⟩
    refine ⟨fun o ↦ σ ((χ.occLit o).var), ?_⟩
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · -- home clauses: the literal of χ that held still holds, relabeled
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      obtain ⟨l, hl, hh⟩ := hσ _ (List.getElem_mem i.isLt)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      exact ⟨⟨⟨i, ⟨j, hj⟩⟩, (χ.occLit ⟨i, ⟨j, hj⟩⟩).polarity⟩,
        List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩, hh⟩
    · -- cycle clauses: both endpoints carry variable u, so whatever σ u is,
      -- one of the two literals holds
      obtain ⟨u, hu, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
      have h₁ : (χ.occLit ((occsOf χ u)[k.1]'k.isLt)).var = u :=
        mem_occsOf.mp (List.getElem_mem _)
      have h₂ : (χ.occLit ((occsOf χ u)[(finRotate _ k).1]'
          (finRotate _ k).isLt)).var = u :=
        mem_occsOf.mp (List.getElem_mem _)
      rw [Clause.sat_pair_iff]
      cases hσu : σ u
      · left
        change σ ((χ.occLit ((occsOf χ u)[k.1]'k.isLt)).var) = false
        rw [h₁, hσu]
      · right
        change σ ((χ.occLit ((occsOf χ u)[(finRotate _ k).1]'
          (finRotate _ k).isLt)).var) = true
        rw [h₂, hσu]

/-- Every clause of `relabelCycles χ` has width two or three, provided the
input widths lie in `[2, 3]` (home clauses keep the input widths, cycle
clauses have width two). -/
theorem relabelCycles_width (χ : CNF U)
    (h : ∀ c ∈ χ, 2 ≤ c.length ∧ c.length ≤ 3) :
    ∀ d ∈ relabelCycles χ, 2 ≤ d.length ∧ d.length ≤ 3 := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    have hlen : (homeClause χ i).length = (χ[i.1]'i.isLt).length :=
      List.length_ofFn
    rw [hlen]
    exact h _ (List.getElem_mem _)
  · obtain ⟨u, -, hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
    simp

/-! ### Occurrence counting -/

/-- A list in which no two positions both satisfy `p` (`Pairwise`-ly) has
`countP p` at most one. -/
theorem countP_le_one_of_pairwise {α : Type*} {p : α → Bool} {l : List α}
    (h : l.Pairwise fun a b ↦ ¬(p a = true ∧ p b = true)) : l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    rw [List.countP_cons]
    by_cases hpa : p a = true
    · have h0 : l.countP p = 0 :=
        List.countP_eq_zero.mpr fun b hb hpb ↦ ha b hb ⟨hpa, hpb⟩
      rw [h0, if_pos hpa]
    · rw [if_neg hpa, Nat.add_zero]
      exact ih hl

/-- Bounding a sum over a duplicate-free list when the function vanishes
everywhere except possibly at `a₀`. -/
theorem sum_map_le_of_eq_zero {α : Type*} {l : List α} {g : α → ℕ} {a₀ : α}
    {m : ℕ} (hnd : l.Nodup) (h₀ : g a₀ ≤ m)
    (h : ∀ a ∈ l, a ≠ a₀ → g a = 0) : (l.map g).sum ≤ m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hal, hl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a = a₀
    · subst ha
      have h0 : (l.map g).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact h b (List.mem_cons_of_mem _ hb) fun hba ↦ hal (hba ▸ hb)
      omega
    · rw [h a List.mem_cons_self ha, Nat.zero_add]
      exact ih hl fun b hb hba ↦ h b (List.mem_cons_of_mem _ hb) hba

/-- `countP` of a two-element list. -/
theorem countP_pair {α : Type*} (p : α → Bool) (a b : α) :
    List.countP p [a, b] = (if p a then 1 else 0) + if p b then 1 else 0 := by
  rw [List.countP_cons, List.countP_cons, List.countP_nil, Nat.zero_add]
  omega

/-- If at most one index satisfies `b`, the boolean-counting sum is at most
one. -/
theorem sum_ite_le_one {n : ℕ} (b : Fin n → Bool)
    (h : ∀ i j, b i = true → b j = true → i = j) :
    (∑ i : Fin n, if b i then 1 else 0) ≤ 1 := by
  rw [Finset.sum_boole, Nat.cast_id]
  exact Finset.card_le_one.mpr fun i hi j hj ↦
    h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

omit [DecidableEq U] in
/-- Each fresh variable occurs at most once among the home clauses (exactly
once: in its own home clause, at its own position). -/
theorem varOccs_homes_le (χ : CNF U) (v : χ.Occ) :
    CNF.varOccs (homes χ) v ≤ 1 := by
  have hbound : ∀ i : Fin χ.length,
      ((homeClause χ i).countP fun l ↦ decide (l.var = v))
        ≤ if i = v.1 then 1 else 0 := by
    intro i
    by_cases hiv : i = v.1
    · rw [if_pos hiv]
      apply countP_le_one_of_pairwise
      unfold homeClause
      rw [List.pairwise_ofFn]
      intro j j' hjj'
      rintro ⟨hj, hj'⟩
      simp only [decide_eq_true_eq] at hj hj'
      have hj₂ : (⟨i, j⟩ : χ.Occ) = ⟨i, j'⟩ := hj.trans hj'.symm
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hj₂
      exact absurd hj₂ (Fin.ne_of_lt hjj')
    · rw [if_neg hiv, Nat.le_zero, List.countP_eq_zero]
      intro l hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      simp only [decide_eq_true_eq]
      intro hv
      exact hiv (congrArg Sigma.fst hv)
  unfold CNF.varOccs homes
  rw [List.map_ofFn, List.sum_ofFn]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ hbound i) ?_
  rw [Finset.sum_ite_eq' Finset.univ v.1 fun _ ↦ 1]
  simp

/-- Within the cycle clauses of a single variable, each fresh variable occurs
at most twice: once as the negative and once as the positive endpoint. -/
theorem varOccs_cycleOf_le (χ : CNF U) (u : U) (v : χ.Occ) :
    CNF.varOccs (cycleOf χ u) v ≤ 2 := by
  unfold CNF.varOccs cycleOf
  rw [List.map_ofFn, List.sum_ofFn]
  have hstep : ∀ i : Fin (occsOf χ u).length,
      (((fun c : Clause χ.Occ ↦ c.countP fun l ↦ decide (l.var = v)) ∘ fun i ↦
          [(⟨(occsOf χ u)[i.1]'i.isLt, false⟩ : Literal χ.Occ),
            ⟨(occsOf χ u)[(finRotate _ i).1]'(finRotate _ i).isLt, true⟩]) i)
        = (if decide ((occsOf χ u)[i.1]'i.isLt = v) then 1 else 0)
          + if decide ((occsOf χ u)[(finRotate _ i).1]'(finRotate _ i).isLt = v)
              then 1 else 0 :=
    fun i ↦ countP_pair _ _ _
  refine le_trans (Finset.sum_le_sum fun i _ ↦ le_of_eq (hstep i)) ?_
  rw [Finset.sum_add_distrib]
  have hA : (∑ i : Fin (occsOf χ u).length,
      if decide ((occsOf χ u)[i.1]'i.isLt = v) then 1 else 0) ≤ 1 := by
    apply sum_ite_le_one
    intro i j hi hj
    have hi' := of_decide_eq_true hi
    have hj' := of_decide_eq_true hj
    exact Fin.ext ((nodup_occsOf χ u).getElem_inj_iff.mp (hi'.trans hj'.symm))
  have hB : (∑ i : Fin (occsOf χ u).length,
      if decide ((occsOf χ u)[(finRotate _ i).1]'(finRotate _ i).isLt = v)
        then 1 else 0) ≤ 1 := by
    apply sum_ite_le_one
    intro i j hi hj
    have hi' := of_decide_eq_true hi
    have hj' := of_decide_eq_true hj
    exact (finRotate _).injective
      (Fin.ext ((nodup_occsOf χ u).getElem_inj_iff.mp (hi'.trans hj'.symm)))
  omega

/-- The cycle clauses of `u` do not mention the fresh copies of other
variables. -/
theorem varOccs_cycleOf_eq_zero (χ : CNF U) {u : U} (v : χ.Occ)
    (h : (χ.occLit v).var ≠ u) : CNF.varOccs (cycleOf χ u) v = 0 := by
  unfold CNF.varOccs
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  rw [List.countP_eq_zero]
  intro l hl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  have hvar : l.var ∈ occsOf χ u := by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact List.getElem_mem _
    · obtain rfl := List.mem_singleton.mp hl
      exact List.getElem_mem _
  simp only [decide_eq_true_eq]
  intro hlv
  exact h (mem_occsOf.mp (hlv ▸ hvar))

/-- Every fresh variable occurs at most twice among all cycle clauses: only
the cycle of its own original variable mentions it. -/
theorem varOccs_cycles_le (χ : CNF U) (v : χ.Occ) :
    CNF.varOccs (cycles χ) v ≤ 2 := by
  unfold cycles
  rw [CNF.varOccs_flatMap]
  exact sum_map_le_of_eq_zero (List.nodup_dedup _)
    (varOccs_cycleOf_le χ ((χ.occLit v).var) v)
    fun u _ hne ↦ varOccs_cycleOf_eq_zero χ v hne.symm

/-- Every fresh variable occurs at most three times in `relabelCycles χ`. -/
theorem varOccs_relabelCycles_le (χ : CNF U) (v : χ.Occ) :
    CNF.varOccs (relabelCycles χ) v ≤ 3 := by
  unfold relabelCycles
  rw [CNF.varOccs_append]
  have h₁ := varOccs_homes_le χ v
  have h₂ := varOccs_cycles_le χ v
  omega

end RelabelCycles

/-! ## The reductions -/

/-- SAT reduces to bounded-occurrence 3SAT: split clauses into width at most
three (`split3`), pad the widths into `[2, 3]` (`pad`), then give every
literal position its own variable with equality cycles (`relabelCycles`).
The pipeline is total — junk inputs get width-conforming, occurrence-bounded
outputs too — so the SAT → SAT reduction restricts into the side conditions
on every input (`Reduction.codRestrict`). -/
def satToSat3Occ3 : SAT ⟶ᵣ SAT3_OCC3 :=
  Reduction.codRestrict
    (⟨fun x ↦ { V := CNF.Occ (pad (split3 x.φ))
                φ := relabelCycles (pad (split3 x.φ)) },
      fun x ↦ (satisfiable_split3_iff x.φ).trans
        ((satisfiable_pad_iff _).symm.trans
          (satisfiable_relabelCycles_iff _).symm)⟩ : SAT ⟶ᵣ SAT)
    _
    fun x ↦ ⟨relabelCycles_width _ (pad_width _ (split3_width x.φ)),
      varOccs_relabelCycles_le _⟩

/-- 3SAT reduces to bounded-occurrence 3SAT, through SAT. -/
def sat3ToSat3Occ3 : SAT3 ⟶ᵣ SAT3_OCC3 :=
  sat3ToSat.comp satToSat3Occ3

end Hardness

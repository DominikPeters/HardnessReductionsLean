import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import HardnessReductions.Logic.Sat3
import HardnessReductions.Logic.Nae3Sat

/-!
# 3SAT → NOT-ALL-EQUAL 3SAT

The classic two-clause gadget. One global fresh variable `s` stands in for the
constant `false`; a clause padded to three literals `(u, v, w)` is replaced by

  `NAE(u, v, a)` and `NAE(¬a, w, s)`

over one fresh variable `a` per clause. With `s` false the second clause says
`a → w` and the first says "not all of `u, v, a` agree", and together those two
say exactly `u ∨ v ∨ w`: if `u` and `v` both fail then `a` is forced true and
so is `w`, and conversely a holding literal always leaves a legal choice of
`a`. The asymmetry is what `s` is for — without it the second clause would be
`NAE(¬a, w)`, which forces `a ↔ w` rather than `a → w`, and the gadget would
fail on a clause satisfied only by `u`.

That `s` may be *assumed* false is not part of the construction, it is
`CNF.exists_naeSat_eq_false`: not-all-equal solutions come in complementary
pairs, so a solution assigning `s` true has a mirror image assigning it false.

Two housekeeping points, both of them consequences of the promise-free
discipline rather than of the mathematics.

*Padding.* The source is 3SAT, whose clauses have width **at most** three, so a
narrow clause has to be filled up to a triple before the gadget applies —
`pad3` fills it with `s` itself, which under the intended assignment is false
and so changes nothing.

*The wide case.* A clause of four or more literals makes its instance a
no-instance of 3SAT, but the first three of its literals might well be
satisfiable, so the gadget must not simply truncate. `pad3` sends such a clause
to the constant triple `(s, s, s)`, whose gadget no assignment can satisfy —
in either direction, since `NAE(s, s, a) ∧ NAE(¬a, s, s)` fails for both values
of `s`. The width condition is therefore *reflected*, not merely preserved:
the backward direction of the correctness proof derives it rather than
assuming it.

Fresh names are tagged tuples: the extended variable type is
`V ⊕ Option (Fin φ.length)`, with `Sum.inr none` the global variable and
`Sum.inr (some i)` the variable of clause `i`.
-/

namespace Hardness

variable {V W : Type*}

/-! ## Padding a clause to three literals -/

/-- Reading a list at a position either finds an element of the list or falls
back on the default. -/
theorem getD_mem_or_eq {α : Type*} (l : List α) (k : ℕ) (d : α) :
    l.getD k d ∈ l ∨ l.getD k d = d := by
  by_cases h : k < l.length
  · exact Or.inl (by rw [List.getD_eq_getElem l d h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default l d (by omega))

/-- Pad a clause to exactly three literals with the literal `s`, which the
gadget will hold false. A clause of four or more literals is *not* truncated —
it collapses to the constant triple, so that its gadget becomes unsatisfiable
and the width restriction of the source is reflected. -/
def pad3 (s : Literal V) (c : Clause V) : Literal V × Literal V × Literal V :=
  if c.length ≤ 3 then (c.getD 0 s, c.getD 1 s, c.getD 2 s) else (s, s, s)

/-- The padded triple, read as a clause: the shape the gadget's first two
clauses and the satisfaction lemmas both want. -/
def pad3Clause (s : Literal V) (c : Clause V) : Clause V :=
  [(pad3 s c).1, (pad3 s c).2.1, (pad3 s c).2.2]

/-- Every padded literal is either the padding literal or a literal of the
clause: padding invents nothing. -/
theorem mem_pad3Clause {s : Literal V} {c : Clause V} {l : Literal V}
    (hl : l ∈ pad3Clause s c) : l = s ∨ l ∈ c := by
  have hcomp : ∀ k : ℕ, c.getD k s = s ∨ c.getD k s ∈ c :=
    fun k ↦ (getD_mem_or_eq c k s).symm
  unfold pad3Clause pad3 at hl
  split at hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    exacts [hcomp 0, hcomp 1, hcomp 2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> exact Or.inl rfl

/-- A clause of four or more literals collapses to the constant triple. -/
theorem pad3Clause_of_lt {s : Literal V} {c : Clause V} (h : 3 < c.length) :
    pad3Clause s c = [s, s, s] := by
  unfold pad3Clause pad3
  rw [if_neg (by omega)]

/-- **Padding changes nothing a narrow clause could say**: as long as the
padding literal fails, the padded triple is satisfied exactly when the clause
is. -/
theorem sat_pad3Clause_iff {σ : V → Bool} {s : Literal V} (hs : ¬s.Holds σ)
    {c : Clause V} (hc : c.length ≤ 3) :
    Clause.Sat σ (pad3Clause s c) ↔ Clause.Sat σ c := by
  unfold pad3Clause pad3
  rw [if_pos hc]
  match c with
  | [] => simp [Clause.Sat, hs]
  | [_] => simp [Clause.Sat, hs]
  | [_, _] => simp [Clause.Sat, hs]
  | [_, _, _] => simp [Clause.Sat]
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hc; omega

/-! ## The gadget on one clause -/

/-- The two not-all-equal clauses replacing a clause padded to `(u, v, w)`:
`NAE(u, v, a)` and `NAE(¬a, w, s)`, over the clause's fresh variable `a` and
the global variable `s`. -/
def naeGadget (s a : V) (t : Literal V × Literal V × Literal V) : CNF V :=
  [[t.1, t.2.1, ⟨a, true⟩], [⟨a, false⟩, t.2.2, ⟨s, true⟩]]

/-- Every clause of the gadget has exactly three literals — which is what lets
the reduction land in the sharp restriction `= 3`. -/
theorem naeGadget_width {s a : V} {t : Literal V × Literal V × Literal V} :
    ∀ d ∈ naeGadget s a t, d.length = 3 := by
  intro d hd
  simp only [naeGadget, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> rfl

/-- **Soundness of the gadget**: with the global variable false, an assignment
not-all-equal satisfying both gadget clauses satisfies the padded triple. Only
the *positive* demand of each clause is used: the second gives "`a` is false or
`w` holds", and in the first case the first clause's own positive demand must
be met by `u` or `v`. -/
theorem sat_of_naeSat_gadget {σ : V → Bool} {s a : V} (hs : σ s = false)
    {t : Literal V × Literal V × Literal V}
    (h : ∀ d ∈ naeGadget s a t, Clause.Nae σ d) :
    Clause.Sat σ [t.1, t.2.1, t.2.2] := by
  have hsn : ¬(⟨s, true⟩ : Literal V).Holds σ := by
    change ¬σ s = true
    rw [hs]
    simp
  obtain ⟨l, hl, hh⟩ :=
    (h [⟨a, false⟩, t.2.2, ⟨s, true⟩] (by simp [naeGadget])).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · -- `a` is false, so the first clause's positive demand falls on `u` or `v`
    have ha : σ a = false := hh
    obtain ⟨l', hl', hh'⟩ :=
      (h [t.1, t.2.1, ⟨a, true⟩] (by simp [naeGadget])).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl
    · exact ⟨t.1, by simp, hh'⟩
    · exact ⟨t.2.1, by simp, hh'⟩
    · exact absurd hh' (by change ¬σ a = true; rw [ha]; simp)
  · exact ⟨t.2.2, by simp, hh⟩
  · exact absurd hh hsn

/-- **Completeness of the gadget**: with the global variable false and the
clause's fresh variable set to the intended value — false unless both of the
first two padded literals fail — a satisfying assignment of the padded triple
not-all-equal satisfies both gadget clauses. The global variable supplies the
failing literal of the second clause; the fresh variable supplies it for the
first. -/
theorem naeSat_gadget_of_sat {σ : V → Bool} {s a : V} (hs : σ s = false)
    {t : Literal V × Literal V × Literal V}
    (ha : σ a = if t.1.Holds σ ∨ t.2.1.Holds σ then false else true)
    (h : Clause.Sat σ [t.1, t.2.1, t.2.2]) :
    ∀ d ∈ naeGadget s a t, Clause.Nae σ d := by
  classical
  have hsn : ¬(⟨s, true⟩ : Literal V).Holds σ := by
    change ¬σ s = true
    rw [hs]
    simp
  intro d hd
  simp only [naeGadget, List.mem_cons, List.not_mem_nil, or_false] at hd
  by_cases hc : t.1.Holds σ ∨ t.2.1.Holds σ
  · have ha' : σ a = false := by rw [ha, if_pos hc]
    have hna : ¬(⟨a, true⟩ : Literal V).Holds σ := by
      change ¬σ a = true
      rw [ha']
      simp
    rcases hd with rfl | rfl
    · exact ⟨hc.elim (fun hh ↦ ⟨t.1, by simp, hh⟩) fun hh ↦ ⟨t.2.1, by simp, hh⟩,
        ⟨⟨a, true⟩, by simp, hna⟩⟩
    · exact ⟨⟨⟨a, false⟩, by simp, ha'⟩, ⟨⟨s, true⟩, by simp, hsn⟩⟩
  · have ha' : σ a = true := by rw [ha, if_neg hc]
    rw [not_or] at hc
    obtain ⟨hn1, hn2⟩ := hc
    have hw : t.2.2.Holds σ := by
      obtain ⟨l, hl, hh⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      exacts [absurd hh hn1, absurd hh hn2, hh]
    rcases hd with rfl | rfl
    · exact ⟨⟨⟨a, true⟩, by simp, ha'⟩, ⟨t.1, by simp, hn1⟩⟩
    · exact ⟨⟨t.2.2, by simp, hw⟩, ⟨⟨s, true⟩, by simp, hsn⟩⟩

/-! ## The gadget on a formula -/

/-- The stand-in for the constant `false`: the positive literal of the one
global fresh variable. -/
def naeFalse (V : Type*) (n : ℕ) : Literal (V ⊕ Option (Fin n)) :=
  ⟨Sum.inr none, true⟩

/-- The three literals clause `i` is padded to, over the extended variable
type. -/
def naeTriple (φ : CNF V) (i : Fin φ.length) :
    Literal (V ⊕ Option (Fin φ.length)) × Literal (V ⊕ Option (Fin φ.length)) ×
      Literal (V ⊕ Option (Fin φ.length)) :=
  pad3 (naeFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)

/-- The not-all-equal gadget on formulas: two clauses per clause of `φ`, over
one fresh variable per clause and one global variable. -/
def naeSplit (φ : CNF V) : CNF (V ⊕ Option (Fin φ.length)) :=
  (List.finRange φ.length).flatMap fun i ↦
    naeGadget (Sum.inr none) (Sum.inr (some i)) (naeTriple φ i)

/-- Every clause of the gadget formula has exactly three literals. -/
theorem naeSplit_width (φ : CNF V) : ∀ d ∈ naeSplit φ, d.length = 3 := by
  intro d hd
  simp only [naeSplit, List.mem_flatMap] at hd
  obtain ⟨i, -, hd⟩ := hd
  exact naeGadget_width d hd

/-! ### The intended assignment -/

/-- The assignment of the extended variables that ignores the fresh ones: the
original assignment, with the global variable and every clause variable
false. The intended assignment agrees with it wherever a padded literal can
look. -/
def naeBase (φ : CNF V) (σ : V → Bool) : V ⊕ Option (Fin φ.length) → Bool :=
  Sum.elim σ fun _ ↦ false

/-- The value the fresh variable of clause `i` takes in the intended
extension: false, unless both of the first two padded literals fail — in which
case the third has to carry the clause, and the gadget forces the fresh
variable true. -/
def naeExt (φ : CNF V) (σ : V → Bool) (i : Fin φ.length) : Bool :=
  if (naeTriple φ i).1.Holds (naeBase φ σ) ∨ (naeTriple φ i).2.1.Holds (naeBase φ σ)
  then false else true

/-- The intended extension of a satisfying assignment. -/
def naeAssign (φ : CNF V) (σ : V → Bool) : V ⊕ Option (Fin φ.length) → Bool
  | .inl v => σ v
  | .inr none => false
  | .inr (some i) => naeExt φ σ i

/-- The intended extension agrees with the base assignment on every literal a
padded clause contains — the fresh clause variables are exactly what padding
cannot produce (`mem_pad3Clause`), so the circularity in "set `a` according to
the values of the literals" is only apparent. -/
theorem naeAssign_eq_naeBase {φ : CNF V} {σ : V → Bool} {i : Fin φ.length}
    {l : Literal (V ⊕ Option (Fin φ.length))}
    (hl : l ∈ pad3Clause (naeFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)) :
    naeAssign φ σ l.var = naeBase φ σ l.var := by
  rcases mem_pad3Clause hl with rfl | hl'
  · rfl
  · obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hl'
    rfl

/-- The padded triple of clause `i`, as a clause. -/
theorem pad3Clause_naeTriple (φ : CNF V) (i : Fin φ.length) :
    pad3Clause (naeFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)
      = [(naeTriple φ i).1, (naeTriple φ i).2.1, (naeTriple φ i).2.2] := rfl

/-- The global variable is false under the base assignment, and under the
intended extension. -/
theorem not_holds_naeFalse_naeBase (φ : CNF V) (σ : V → Bool) :
    ¬(naeFalse V φ.length).Holds (naeBase φ σ) := by
  change ¬(naeBase φ σ (Sum.inr none) = true)
  simp [naeBase]

/-! ### Correctness -/

/-- **Correctness of the gadget**: the formula is a yes-instance of 3SAT —
narrow *and* satisfiable — exactly when its gadget formula is not-all-equal
satisfiable. Both conjuncts come out of the backward direction together: a
wide clause would have collapsed to the constant triple, whose gadget no
assignment satisfies. -/
theorem naeSatisfiable_naeSplit_iff (φ : CNF V) :
    ((∀ c ∈ φ, c.length ≤ 3) ∧ φ.Satisfiable) ↔ (naeSplit φ).NaeSatisfiable := by
  constructor
  · rintro ⟨hw, σ, hσ⟩
    refine ⟨naeAssign φ σ, fun d hd ↦ ?_⟩
    simp only [naeSplit, List.mem_flatMap] at hd
    obtain ⟨i, -, hd⟩ := hd
    have hagree : ∀ l ∈ pad3Clause (naeFalse V φ.length)
        ((φ[i.1]'i.isLt).map Literal.embed),
        naeAssign φ σ l.var = naeBase φ σ l.var := fun _ hl ↦ naeAssign_eq_naeBase hl
    have hlen : ((φ[i.1]'i.isLt).map
        (Literal.embed (W := Option (Fin φ.length)))).length ≤ 3 := by
      rw [List.length_map]
      exact hw _ (List.getElem_mem _)
    have hsatBase : Clause.Sat (naeBase φ σ)
        (pad3Clause (naeFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)) :=
      (sat_pad3Clause_iff (not_holds_naeFalse_naeBase φ σ) hlen).mpr
        ((Clause.sat_map_embed _ _).mpr (hσ _ (List.getElem_mem _)))
    have hsat : Clause.Sat (naeAssign φ σ)
        (pad3Clause (naeFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)) :=
      (Clause.sat_congr hagree).mpr hsatBase
    have h1 : (naeTriple φ i).1.Holds (naeAssign φ σ)
        ↔ (naeTriple φ i).1.Holds (naeBase φ σ) :=
      Literal.holds_congr (hagree _ (by rw [pad3Clause_naeTriple]; simp))
    have h2 : (naeTriple φ i).2.1.Holds (naeAssign φ σ)
        ↔ (naeTriple φ i).2.1.Holds (naeBase φ σ) :=
      Literal.holds_congr (hagree _ (by rw [pad3Clause_naeTriple]; simp))
    refine naeSat_gadget_of_sat rfl ?_ hsat d hd
    change naeExt φ σ i = _
    unfold naeExt
    by_cases hcase : (naeTriple φ i).1.Holds (naeBase φ σ)
        ∨ (naeTriple φ i).2.1.Holds (naeBase φ σ)
    · rw [if_pos hcase, if_pos (by tauto)]
    · rw [if_neg hcase, if_neg (by tauto)]
  · intro h
    obtain ⟨τ, hτ, hfalse⟩ := CNF.exists_naeSat_eq_false h (Sum.inr none)
    have hnf : ¬(naeFalse V φ.length).Holds τ := by
      change ¬(τ (Sum.inr none) = true)
      rw [hfalse]
      simp
    have hgadget : ∀ i : Fin φ.length, Clause.Sat τ
        (pad3Clause (naeFalse V φ.length) ((φ[i.1]'i.isLt).map Literal.embed)) := by
      intro i
      rw [pad3Clause_naeTriple]
      refine sat_of_naeSat_gadget (a := Sum.inr (some i)) hfalse fun d hd ↦ hτ d ?_
      simp only [naeSplit, List.mem_flatMap]
      exact ⟨i, List.mem_finRange _, hd⟩
    have hw : ∀ c ∈ φ, c.length ≤ 3 := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      by_contra hlt
      have h3 : 3 < ((φ[j]'hj).map
          (Literal.embed (W := Option (Fin φ.length)))).length := by
        rw [List.length_map]
        omega
      obtain ⟨l, hl, hh⟩ := hgadget ⟨j, hj⟩
      rw [pad3Clause_of_lt h3] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact absurd hh hnf
    refine ⟨hw, fun v ↦ τ (Sum.inl v), fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    refine (Clause.sat_map_embed (W := Option (Fin φ.length)) _ τ).mp ?_
    have hlen : ((φ[j]'hj).map
        (Literal.embed (W := Option (Fin φ.length)))).length ≤ 3 := by
      rw [List.length_map]
      exact hw _ (List.getElem_mem _)
    exact (sat_pad3Clause_iff hnf hlen).mp (hgadget ⟨j, hj⟩)

/-- 3SAT reduces to NOT-ALL-EQUAL 3SAT: the gadget is a correct
3SAT → NAE-SAT reduction whose outputs all have clauses of exactly three
literals, so it strengthens into the restriction
(`Reduction.codRestrict`). -/
def sat3ToNae3Sat : SAT3 ⟶ᵣ NAE_SAT3 :=
  Reduction.codRestrict
    (⟨fun x ↦ { V := x.V ⊕ Option (Fin x.φ.length), φ := naeSplit x.φ },
      fun x ↦ naeSatisfiable_naeSplit_iff x.φ⟩ : SAT3 ⟶ᵣ NAE_SAT)
    (fun x ↦ ∀ c ∈ x.φ, c.length = 3)
    fun x ↦ naeSplit_width x.φ

end Hardness

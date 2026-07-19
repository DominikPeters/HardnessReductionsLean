import Mathlib.Data.List.FinRange
import Mathlib.Logic.Function.Basic
import HardnessReductions.Logic.Sat3

/-!
# SAT → 3SAT

The classic clause-splitting reduction. A clause `[l₀, …, l_{m−1}]` with `m > 3`
literals is replaced by the chain

  `[l₀, l₁, y₁], [¬y₁, l₂, y₂], …, [¬y_{m−3}, l_{m−2}, l_{m−1}]`

over fresh chain variables `y₁, …, y_{m−3}`; shorter clauses (including the
empty clause) are kept as they are. Fresh names are tagged tuples: the chain
variable `y_j` of the clause with index `i` is `Sum.inr (i, j)` in the extended
variable type `V ⊕ (Fin φ.length × ℕ)`.

The construction on a single clause is `chainSplit`, a structural recursion
that carries the "pending" literal of the current chain clause (initially `l₀`,
afterwards `¬y_j`); all per-clause lemmas are proved by the same induction
(`fun_induction chainSplit`). The formula-level statements glue the per-clause
extensions together, using that chain variables of distinct clauses are
distinct tags.

`splitClause_eq` records the same construction in closed form — one emitted
clause per interior position — which is what the certificate needs, a `Code`
program being able to enumerate but not to recurse (`FromSat/Code.lean`,
`FromSat/Adequacy.lean`).
-/

namespace Hardness

variable {V W : Type*}

/-! ## Splitting a single clause -/

/-- Split the clause `p :: c` into clauses of width at most three. The literal
`p` is the *pending* head of the current chain clause; fresh chain variables
are `y (j + 1), y (j + 2), …`. If `c` has at most two literals the chain
closes with the single clause `p :: c`; otherwise we emit `[p, l, y (j + 1)]`
and continue with pending literal `¬(y (j + 1))`. -/
def chainSplit (y : ℕ → V) : ℕ → Literal V → Clause V → CNF V
  | _, p, [] => [[p]]
  | _, p, [l] => [[p, l]]
  | _, p, [l₁, l₂] => [[p, l₁, l₂]]
  | j, p, l :: l₁ :: l₂ :: rest =>
      [p, l, ⟨y (j + 1), true⟩] ::
        chainSplit y (j + 1) ⟨y (j + 1), false⟩ (l₁ :: l₂ :: rest)

/-- Every clause emitted by `chainSplit` has at most three literals. -/
theorem chainSplit_width (y : ℕ → V) (j : ℕ) (p : Literal V) (c : Clause V) :
    ∀ d ∈ chainSplit y j p c, d.length ≤ 3 := by
  fun_induction chainSplit y j p c with
  | case1 j p =>
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    simp
  | case2 j p l =>
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    simp
  | case3 j p l₁ l₂ =>
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    simp
  | case4 j p l l₁ l₂ rest ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp
    · exact ih d hd

/-- Every variable occurring in `chainSplit y j p c` comes from `p`, from `c`,
or is a chain variable `y k`. -/
theorem chainSplit_var_mem (y : ℕ → V) (j : ℕ) (p : Literal V) (c : Clause V) :
    ∀ d ∈ chainSplit y j p c, ∀ l' ∈ d,
      l'.var = p.var ∨ (∃ l ∈ c, l'.var = l.var) ∨ ∃ k, l'.var = y k := by
  fun_induction chainSplit y j p c with
  | case1 j p =>
    intro d hd l' hl'
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl := List.mem_singleton.mp hl'
    exact Or.inl rfl
  | case2 j p l =>
    intro d hd l' hl'
    obtain rfl := List.mem_singleton.mp hd
    rcases List.mem_cons.mp hl' with heq | hl'
    · exact Or.inl (by rw [heq])
    · obtain heq := List.mem_singleton.mp hl'
      exact Or.inr (Or.inl ⟨l, by simp, by rw [heq]⟩)
  | case3 j p l₁ l₂ =>
    intro d hd l' hl'
    obtain rfl := List.mem_singleton.mp hd
    rcases List.mem_cons.mp hl' with heq | hl'
    · exact Or.inl (by rw [heq])
    rcases List.mem_cons.mp hl' with heq | hl'
    · exact Or.inr (Or.inl ⟨l₁, by simp, by rw [heq]⟩)
    · obtain heq := List.mem_singleton.mp hl'
      exact Or.inr (Or.inl ⟨l₂, by simp, by rw [heq]⟩)
  | case4 j p l l₁ l₂ rest ih =>
    intro d hd l' hl'
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases List.mem_cons.mp hl' with heq | hl'
      · exact Or.inl (by rw [heq])
      rcases List.mem_cons.mp hl' with heq | hl'
      · exact Or.inr (Or.inl ⟨l, by simp, by rw [heq]⟩)
      · obtain rfl := List.mem_singleton.mp hl'
        exact Or.inr (Or.inr ⟨j + 1, rfl⟩)
    · rcases ih d hd l' hl' with heq | ⟨l'', hl'', heq⟩ | ⟨k, heq⟩
      · exact Or.inr (Or.inr ⟨j + 1, heq⟩)
      · exact Or.inr (Or.inl ⟨l'', List.mem_cons_of_mem _ hl'', heq⟩)
      · exact Or.inr (Or.inr ⟨k, heq⟩)

/-- Soundness of clause splitting: any assignment satisfying all emitted
clauses satisfies the original clause `p :: c`. This needs no freshness
hypotheses: the chain literals cancel along the chain. -/
theorem sat_of_chainSplit_sat (y : ℕ → V) (j : ℕ) (p : Literal V) (c : Clause V)
    (τ : V → Bool) :
    (∀ d ∈ chainSplit y j p c, Clause.Sat τ d) → Clause.Sat τ (p :: c) := by
  fun_induction chainSplit y j p c with
  | case1 j p => intro h; exact h [p] (by simp)
  | case2 j p l => intro h; exact h [p, l] (by simp)
  | case3 j p l₁ l₂ => intro h; exact h [p, l₁, l₂] (by simp)
  | case4 j p l l₁ l₂ rest ih =>
    intro h
    obtain ⟨l', hl', hh⟩ := h [p, l, ⟨y (j + 1), true⟩] (by simp)
    have hrec := ih fun d hd ↦ h d (List.mem_cons_of_mem _ hd)
    rcases List.mem_cons.mp hl' with heq | hl'
    · exact ⟨p, by simp, heq ▸ hh⟩
    rcases List.mem_cons.mp hl' with heq | hl'
    · exact ⟨l, by simp, heq ▸ hh⟩
    obtain heq := List.mem_singleton.mp hl'
    -- the chain literal `y (j + 1)` holds; look inside the recursive clause
    obtain ⟨l'', hl'', hh'⟩ := hrec
    rcases List.mem_cons.mp hl'' with heq' | htail
    · exfalso
      rw [heq] at hh
      rw [heq'] at hh'
      change τ (y (j + 1)) = true at hh
      change τ (y (j + 1)) = false at hh'
      rw [hh] at hh'
      simp at hh'
    · exact ⟨l'', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail), hh'⟩

/-- Completeness of clause splitting: an assignment satisfying `p :: c`
extends, by changing only the fresh chain variables `y k` for `k > j`, to an
assignment satisfying all emitted clauses. The intended extension sets `y k`
to `true` as long as the satisfied literal lies strictly beyond the part of
the clause already consumed by the chain. -/
theorem exists_extension_chainSplit_sat (y : ℕ → V) (hy : Function.Injective y)
    (j : ℕ) (p : Literal V) (c : Clause V) :
    ∀ τ : V → Bool, (∀ k, j < k → p.var ≠ y k) →
      (∀ l ∈ c, ∀ k, j < k → l.var ≠ y k) → Clause.Sat τ (p :: c) →
      ∃ τ' : V → Bool, (∀ u, (∀ k, j < k → u ≠ y k) → τ' u = τ u) ∧
        ∀ d ∈ chainSplit y j p c, Clause.Sat τ' d := by
  classical
  fun_induction chainSplit y j p c with
  | case1 j p =>
    intro τ _ _ hsat
    refine ⟨τ, fun _ _ ↦ rfl, ?_⟩
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact hsat
  | case2 j p l =>
    intro τ _ _ hsat
    refine ⟨τ, fun _ _ ↦ rfl, ?_⟩
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact hsat
  | case3 j p l₁ l₂ =>
    intro τ _ _ hsat
    refine ⟨τ, fun _ _ ↦ rfl, ?_⟩
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact hsat
  | case4 j p l l₁ l₂ rest ih =>
    intro τ hp hc hsat
    have hyfresh : ∀ k, j + 1 < k → y (j + 1) ≠ y k := by
      intro k hk heq
      have := hy heq
      omega
    have hcfresh : ∀ l' ∈ l₁ :: l₂ :: rest, ∀ k, j + 1 < k → l'.var ≠ y k :=
      fun l' hl' k hk ↦ hc l' (List.mem_cons_of_mem _ hl') k (by omega)
    -- shared argument for the case that `p` or `l` holds under `τ`:
    -- set the new chain variable to `false`
    have caseA : ∀ l'' : Literal V, l'' = p ∨ l'' = l → Literal.Holds τ l'' →
        ∃ τ' : V → Bool, (∀ u, (∀ k, j < k → u ≠ y k) → τ' u = τ u) ∧
          ∀ d ∈ [p, l, (⟨y (j + 1), true⟩ : Literal V)] ::
              chainSplit y (j + 1) ⟨y (j + 1), false⟩ (l₁ :: l₂ :: rest),
            Clause.Sat τ' d := by
      intro l'' hor hh
      have hfr : ∀ k, j < k → l''.var ≠ y k := by
        rcases hor with heq | heq
        · rw [heq]; exact hp
        · rw [heq]; exact hc l (by simp)
      have hmem : l'' ∈ [p, l, (⟨y (j + 1), true⟩ : Literal V)] := by
        rcases hor with heq | heq <;> simp [heq]
      obtain ⟨τ', hagree, hsat'⟩ := ih (Function.update τ (y (j + 1)) false)
        hyfresh hcfresh ⟨⟨y (j + 1), false⟩, by simp, by simp [Literal.Holds]⟩
      refine ⟨τ', ?_, ?_⟩
      · intro u hu
        rw [hagree u fun k hk ↦ hu k (by omega),
          Function.update_of_ne (hu (j + 1) (by omega))]
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · refine ⟨l'', hmem, ?_⟩
          change τ' l''.var = l''.polarity
          rw [hagree l''.var fun k hk ↦ hfr k (by omega),
            Function.update_of_ne (hfr (j + 1) (by omega))]
          exact hh
        · exact hsat' d hd
    obtain ⟨l', hl', hh⟩ := hsat
    rcases List.mem_cons.mp hl' with heq | hl'
    · exact caseA l' (Or.inl heq) hh
    rcases List.mem_cons.mp hl' with heq | hl'
    · exact caseA l' (Or.inr heq) hh
    -- a literal strictly beyond the emitted clause holds:
    -- set the new chain variable to `true`
    obtain ⟨τ', hagree, hsat'⟩ := ih (Function.update τ (y (j + 1)) true)
      hyfresh hcfresh
      ⟨l', List.mem_cons_of_mem _ hl', by
        change Function.update τ (y (j + 1)) true l'.var = l'.polarity
        rw [Function.update_of_ne
          (hc l' (List.mem_cons_of_mem _ hl') (j + 1) (by omega))]
        exact hh⟩
    refine ⟨τ', ?_, ?_⟩
    · intro u hu
      rw [hagree u fun k hk ↦ hu k (by omega),
        Function.update_of_ne (hu (j + 1) (by omega))]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · refine ⟨⟨y (j + 1), true⟩, by simp, ?_⟩
        change τ' (y (j + 1)) = true
        rw [hagree (y (j + 1)) fun k hk heq ↦ absurd (hy heq) (by omega)]
        simp
      · exact hsat' d hd

/-- Split a clause into clauses of width at most three, using fresh chain
variables `y 1, y 2, …`. The empty clause is kept as is (it has width `0 ≤ 3`,
and both sides are unsatisfiable). -/
def splitClause (y : ℕ → V) : Clause V → CNF V
  | [] => [[]]
  | l :: c => chainSplit y 0 l c

/-- Every clause emitted by `splitClause` has at most three literals. -/
theorem splitClause_width (y : ℕ → V) (c : Clause V) :
    ∀ d ∈ splitClause y c, d.length ≤ 3 := by
  cases c with
  | nil =>
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    simp
  | cons l c => exact chainSplit_width y 0 l c

/-- Every variable occurring in `splitClause y c` comes from `c` or is a chain
variable `y k`. -/
theorem splitClause_var_mem (y : ℕ → V) (c : Clause V) :
    ∀ d ∈ splitClause y c, ∀ l' ∈ d,
      (∃ l ∈ c, l'.var = l.var) ∨ ∃ k, l'.var = y k := by
  cases c with
  | nil =>
    intro d hd l' hl'
    obtain rfl := List.mem_singleton.mp hd
    simp at hl'
  | cons l c =>
    intro d hd l' hl'
    rcases chainSplit_var_mem y 0 l c d hd l' hl' with heq | ⟨l'', hl'', heq⟩ | hk
    · exact Or.inl ⟨l, by simp, heq⟩
    · exact Or.inl ⟨l'', List.mem_cons_of_mem _ hl'', heq⟩
    · exact Or.inr hk

/-- Soundness of `splitClause`: an assignment satisfying all emitted clauses
satisfies the original clause. -/
theorem sat_of_splitClause_sat (y : ℕ → V) (c : Clause V) (τ : V → Bool)
    (h : ∀ d ∈ splitClause y c, Clause.Sat τ d) : Clause.Sat τ c := by
  cases c with
  | nil => exact h [] (by simp [splitClause])
  | cons l c => exact sat_of_chainSplit_sat y 0 l c τ h

/-- Completeness of `splitClause`: an assignment satisfying `c` extends, by
changing only the chain variables `y k` (`k > 0`), to an assignment satisfying
all emitted clauses. -/
theorem exists_extension_splitClause_sat (y : ℕ → V) (hy : Function.Injective y)
    (c : Clause V) (τ : V → Bool)
    (hfresh : ∀ l ∈ c, ∀ k, 0 < k → l.var ≠ y k) (hsat : Clause.Sat τ c) :
    ∃ τ' : V → Bool, (∀ u, (∀ k, 0 < k → u ≠ y k) → τ' u = τ u) ∧
      ∀ d ∈ splitClause y c, Clause.Sat τ' d := by
  cases c with
  | nil =>
    obtain ⟨l, hl, -⟩ := hsat
    simp at hl
  | cons l c =>
    exact exists_extension_chainSplit_sat y hy 0 l c τ (hfresh l (by simp))
      (fun l' hl' ↦ hfresh l' (List.mem_cons_of_mem _ hl')) hsat

/-- A clause that is already narrow is kept as it is: the chain never starts.
(The empty clause included — it is unsatisfiable on both sides.) -/
theorem splitClause_of_length_le_two (y : ℕ → V) (c : Clause V) (h : c.length ≤ 2) :
    splitClause y c = [c] := by
  match c with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at h; omega

/-! ### The splitting in closed form

`chainSplit` is a structural recursion, and a `Code` program cannot recurse:
it can only enumerate. The following closed form describes the same output
*positionally* — one emitted clause per position of the clause other than the
first and the last — and is what lets the certificate build the split formula
by enumeration instead of by recursion.

Indices are taken from `zipIdx (j + 1)`, so that the index of a position is
the chain variable the emitted clause *ends* with; the one it starts with is
the previous chain variable, whence the single `q.2 - 1`. -/

theorem chainSplit_eq (y : ℕ → V) (j : ℕ) (p : Literal V) (c : Clause V)
    (hc : 2 ≤ c.length) {z : Literal V} (hz : c.getLast? = some z) :
    chainSplit y j p c =
      ((c.zipIdx (j + 1)).filter fun q ↦ decide (q.2 + 2 ≤ j + 1 + c.length)).map
        fun q ↦
          [if q.2 = j + 1 then p else ⟨y (q.2 - 1), false⟩, q.1,
           if q.2 + 2 = j + 1 + c.length then z else ⟨y q.2, true⟩] := by
  revert hc hz
  fun_induction chainSplit y j p c with
  | case1 j p => intro hc _; simp at hc
  | case2 j p l => intro hc _; simp at hc
  | case3 j p l₁ l₂ =>
    intro _ hz
    rw [List.getLast?_cons_cons, List.getLast?_singleton, Option.some_inj] at hz
    subst hz
    rw [show ([l₁, l₂] : Clause V).zipIdx (j + 1) = [(l₁, j + 1), (l₂, j + 2)] from rfl,
      List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp)]
    simp
  | case4 j p l l₁ l₂ rest ih =>
    intro _ hz
    rw [List.getLast?_cons_cons] at hz
    have hlen : j + 1 + (l :: l₁ :: l₂ :: rest).length
        = j + 2 + (l₁ :: l₂ :: rest).length := by
      simp only [List.length_cons]; omega
    rw [ih (by simp) hz, hlen,
      show (l :: l₁ :: l₂ :: rest).zipIdx (j + 1)
        = (l, j + 1) :: (l₁ :: l₂ :: rest).zipIdx (j + 2) from rfl,
      List.filter_cons_of_pos (by simp only [List.length_cons]; simp; omega),
      List.map_cons]
    refine congrArg₂ _ ?_ (List.map_congr_left fun q hq ↦ ?_)
    · rw [if_pos rfl, if_neg (by simp only [List.length_cons]; omega)]
    · have h2 : j + 2 ≤ q.2 := List.le_snd_of_mem_zipIdx (List.mem_of_mem_filter hq)
      rw [if_neg (show ¬q.2 = j + 1 by omega)]
      by_cases h : q.2 = j + 2
      · rw [if_pos h, h]
        simp
      · rw [if_neg h]

/-- Closed form of `splitClause` on a clause of width at least three: one
emitted clause per position other than the first and the last, carrying the
literal at that position between two chain variables — the first and last
emitted clauses reaching back to the clause's own first and last literals. -/
theorem splitClause_eq (y : ℕ → V) (d : Clause V) (hd : 3 ≤ d.length)
    {a z : Literal V} (ha : d.head? = some a) (hz : d.getLast? = some z) :
    splitClause y d =
      (d.zipIdx.filter fun q ↦ decide (1 ≤ q.2 ∧ q.2 + 2 ≤ d.length)).map fun q ↦
        [if q.2 = 1 then a else ⟨y (q.2 - 1), false⟩, q.1,
         if q.2 + 2 = d.length then z else ⟨y q.2, true⟩] := by
  cases d with
  | nil => simp at hd
  | cons l₀ c =>
    rw [List.head?_cons, Option.some_inj] at ha
    subst ha
    have hc : 2 ≤ c.length := by simp only [List.length_cons] at hd; omega
    have hz' : c.getLast? = some z := by
      cases c with
      | nil => simp at hc
      | cons l₁ c' => rwa [List.getLast?_cons_cons] at hz
    rw [show splitClause y (l₀ :: c) = chainSplit y 0 l₀ c from rfl,
      chainSplit_eq y 0 l₀ c hc hz',
      show (l₀ :: c).zipIdx = (l₀, 0) :: c.zipIdx 1 from rfl,
      List.filter_cons_of_neg (by simp)]
    simp only [List.length_cons, Nat.zero_add, Nat.add_comm 1 c.length]
    refine congrArg₂ _ rfl (List.filter_congr fun q hq ↦ ?_)
    have h1 : 1 ≤ q.2 := List.le_snd_of_mem_zipIdx hq
    simp only [and_iff_right h1]

/-! ## Splitting a formula -/

/-- Embed a literal into a sum variable type; used to inject the original
variables of a formula into the extended variable set of its splitting. -/
def Literal.embed (l : Literal V) : Literal (V ⊕ W) :=
  ⟨Sum.inl l.var, l.polarity⟩

/-- Satisfaction of an embedded clause only depends on the assignment's
restriction to the original variables. -/
theorem Clause.sat_map_embed (c : Clause V) (τ : V ⊕ W → Bool) :
    Clause.Sat τ (c.map Literal.embed) ↔ Clause.Sat (fun v ↦ τ (Sum.inl v)) c := by
  constructor
  · rintro ⟨l', hl', hh⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    exact ⟨l, hl, hh⟩
  · rintro ⟨l, hl, hh⟩
    exact ⟨l.embed, List.mem_map.mpr ⟨l, hl, rfl⟩, hh⟩

/-- Satisfaction of a clause only depends on the assignment's values at the
variables of the clause. -/
theorem Clause.sat_congr {c : Clause V} {τ τ' : V → Bool}
    (h : ∀ l ∈ c, τ l.var = τ' l.var) : Clause.Sat τ c ↔ Clause.Sat τ' c := by
  constructor
  · rintro ⟨l, hl, hh⟩
    refine ⟨l, hl, ?_⟩
    change τ' l.var = l.polarity
    rw [← h l hl]
    exact hh
  · rintro ⟨l, hl, hh⟩
    refine ⟨l, hl, ?_⟩
    change τ l.var = l.polarity
    rw [h l hl]
    exact hh

/-- The clause-splitting map on formulas: every clause of `φ` is split into
clauses of width at most three. The chain variables of the clause with index
`i` are the tagged tuples `Sum.inr (i, k)`. -/
def split3 (φ : CNF V) : CNF (V ⊕ (Fin φ.length × ℕ)) :=
  (List.finRange φ.length).flatMap fun i ↦
    splitClause (fun k ↦ Sum.inr (i, k)) ((φ[i.1]'i.isLt).map Literal.embed)

/-- Every clause of the split formula has at most three literals. -/
theorem split3_width (φ : CNF V) : ∀ d ∈ split3 φ, d.length ≤ 3 := by
  intro d hd
  simp only [split3, List.mem_flatMap] at hd
  obtain ⟨i, -, hd⟩ := hd
  exact splitClause_width _ _ d hd

/-- Clause splitting preserves satisfiability: the per-clause extensions glue,
because chain variables of distinct clauses are distinct tags. -/
theorem split3_satisfiable (φ : CNF V) (h : φ.Satisfiable) :
    (split3 φ).Satisfiable := by
  obtain ⟨σ, hσ⟩ := h
  have key : ∀ i : Fin φ.length,
      ∃ τ' : (V ⊕ (Fin φ.length × ℕ)) → Bool,
        (∀ u, (∀ k, 0 < k → u ≠ Sum.inr (i, k)) →
          τ' u = Sum.elim σ (fun _ ↦ false) u) ∧
        ∀ d ∈ splitClause (fun k ↦ Sum.inr (i, k)) ((φ[i.1]'i.isLt).map Literal.embed),
          Clause.Sat τ' d := by
    intro i
    have hy : Function.Injective
        (fun k ↦ (Sum.inr (i, k) : V ⊕ (Fin φ.length × ℕ))) := by
      intro k₁ k₂ hk
      simpa using hk
    have hfr : ∀ l' ∈ (φ[i.1]'i.isLt).map (Literal.embed (W := Fin φ.length × ℕ)),
        ∀ k, 0 < k → l'.var ≠ Sum.inr (i, k) := by
      intro l' hl' k _
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl'
      simp [Literal.embed]
    have hst : Clause.Sat (Sum.elim σ fun _ ↦ false)
        ((φ[i.1]'i.isLt).map (Literal.embed (W := Fin φ.length × ℕ))) := by
      rw [Clause.sat_map_embed]
      exact hσ _ (List.getElem_mem _)
    exact exists_extension_splitClause_sat _ hy _ _ hfr hst
  choose τs hagree hsats using key
  refine ⟨Sum.elim σ (fun q ↦ τs q.1 (Sum.inr q)), ?_⟩
  intro d hd
  simp only [split3, List.mem_flatMap] at hd
  obtain ⟨i, -, hd⟩ := hd
  refine (Clause.sat_congr ?_).mp (hsats i d hd)
  intro l' hl'
  rcases splitClause_var_mem _ _ d hd l' hl' with ⟨l, hl, heq⟩ | ⟨k, heq⟩
  · obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hl
    rw [show l'.var = Sum.inl l₀.var from heq,
      hagree i (Sum.inl l₀.var) (by intro k _; simp)]
    simp
  · rw [heq]
    simp

/-- Clause splitting reflects satisfiability: restricting a satisfying
assignment of the split formula to the original variables satisfies `φ`. -/
theorem satisfiable_of_split3 (φ : CNF V) (h : (split3 φ).Satisfiable) :
    φ.Satisfiable := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨fun v ↦ τ (Sum.inl v), ?_⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  refine (Clause.sat_map_embed (W := Fin φ.length × ℕ) _ τ).mp ?_
  apply sat_of_splitClause_sat (fun k ↦ Sum.inr (⟨i, hi⟩, k))
  intro d hd
  refine hτ d ?_
  simp only [split3, List.mem_flatMap]
  exact ⟨⟨i, hi⟩, List.mem_finRange _, hd⟩

/-- Correctness of the SAT → 3SAT clause-splitting reduction: satisfiability
is preserved and reflected. -/
theorem satisfiable_split3_iff (φ : CNF V) :
    φ.Satisfiable ↔ (split3 φ).Satisfiable :=
  ⟨split3_satisfiable φ, satisfiable_of_split3 φ⟩

/-- SAT reduces to 3SAT by clause splitting: the splitting is a correct
SAT → SAT reduction whose outputs all have width at most three, so it
strengthens into the restriction (`Reduction.codRestrict`). -/
def satTo3Sat : SAT ⟶ᵣ SAT3 :=
  Reduction.codRestrict
    (⟨fun x ↦ { V := x.V ⊕ (Fin x.φ.length × ℕ), φ := split3 x.φ },
      fun x ↦ satisfiable_split3_iff x.φ⟩ : SAT ⟶ᵣ SAT)
    (fun x ↦ ∀ c ∈ x.φ, c.length ≤ 3)
    fun x ↦ split3_width x.φ

end Hardness

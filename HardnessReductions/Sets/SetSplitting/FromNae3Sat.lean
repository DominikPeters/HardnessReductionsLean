import Mathlib.Data.Fintype.Prod
import HardnessReductions.Logic.Nae3Sat
import HardnessReductions.Sets.SetSplitting

/-!
# NAE3SAT → SET SPLITTING

Lovász's reduction. The ground set is the *literals* — for each variable slot,
the two elements `(slot, true)` and `(slot, false)` — and the family has one set
per variable, its complementary pair, together with one set per clause, the set
of the clause's literals.

The two demands then line up one for one. A splitting must put the two
elements of a complementary pair on opposite sides, so a splitting *is* a truth
assignment: read one side as the true literals. Under that reading a clause's
set has an element on each side exactly when the clause has a true literal and
a false one, which is not-all-equal satisfaction. Both directions of the
correspondence are the same computation, `splittingAssign` one way and
`f (·, true)` the other; the construction is symmetric under swapping the two
sides, matching the symmetry of not-all-equal satisfaction itself
(`CNF.naeSat_not`), so the backward direction may read off either side.

Variables are indexed by *slots* (`varSlot`), so the ground set carries the
dummy slot's pair as well. It is split like any other and no clause mentions
it — totality of the slot map bought at the price of one inert pair, which is
the standing trade of `varSlot`.

The construction never looks at clause widths, so it is a correct reduction
from unrestricted NAE-SAT; the width-3 restriction of the catalog entry is
therefore discharged by `Reduction.ofRestrict` rather than reflected by the
gadget — a wide formula is sent to a fixed unsatisfiable one instead of being
mistranslated.
-/

namespace Hardness

variable {V : Type} [DecidableEq V]

/-! ### The literal set system -/

/-- The ground element realizing a literal: its variable's slot, paired with
its polarity. -/
def splittingElt (vs : List V) (l : Literal V) : Fin (vs.length + 1) × Bool :=
  (varSlot vs l.var, l.polarity)

/-- The complementary pair at a slot: the two elements sharing it. -/
def splittingPair {n : ℕ} (i : Fin n) : Finset (Fin n × Bool) := {(i, true), (i, false)}

theorem mem_splittingPair {n : ℕ} {i : Fin n} {u : Fin n × Bool} :
    u ∈ splittingPair i ↔ u.1 = i := by
  obtain ⟨j, b⟩ := u
  cases b <;> simp [splittingPair, Prod.ext_iff, eq_comm]

/-- The pair sets, one per variable slot. -/
def splittingPairs (vs : List V) : List (Finset (Fin (vs.length + 1) × Bool)) :=
  (List.finRange (vs.length + 1)).map fun i ↦ splittingPair i

omit [DecidableEq V] in
theorem length_splittingPairs (vs : List V) :
    (splittingPairs vs).length = vs.length + 1 := by
  simp [splittingPairs]

omit [DecidableEq V] in
theorem getElem_splittingPairs (vs : List V) (i : ℕ)
    (hi : i < (splittingPairs vs).length) :
    (splittingPairs vs)[i] =
      splittingPair ⟨i, by rwa [length_splittingPairs] at hi⟩ := by
  simp [splittingPairs]

/-- The literal set of a clause. -/
def splittingClause (vs : List V) (c : Clause V) : Finset (Fin (vs.length + 1) × Bool) :=
  (c.map (splittingElt vs)).toFinset

theorem mem_splittingClause {vs : List V} {c : Clause V} {u : Fin (vs.length + 1) × Bool} :
    u ∈ splittingClause vs c ↔ ∃ l ∈ c, splittingElt vs l = u := by
  simp [splittingClause]

/-- The family: the complementary pairs, then the clauses' literal sets. -/
def splittingFamily (vs : List V) (φ : CNF V) :
    List (Finset (Fin (vs.length + 1) × Bool)) :=
  splittingPairs vs ++ φ.map (splittingClause vs)

theorem length_splittingFamily (vs : List V) (φ : CNF V) :
    (splittingFamily vs φ).length = (vs.length + 1) + φ.length := by
  simp [splittingFamily, length_splittingPairs]

/-- The family at an index of the pair block. Phrased through `getElem?`, whose
index carries no bound proof, so the block lengths can be rewritten; a client
converts back with `List.getElem?_eq_getElem`. -/
theorem getElem?_splittingFamily_left (vs : List V) (φ : CNF V) {i : ℕ}
    (h : i < vs.length + 1) :
    (splittingFamily vs φ)[i]? = some (splittingPair ⟨i, h⟩) := by
  have hp : i < (splittingPairs vs).length := by rw [length_splittingPairs]; exact h
  have h1 : (splittingFamily vs φ)[i]? = (splittingPairs vs)[i]? :=
    List.getElem?_append_left hp
  rw [h1, List.getElem?_eq_getElem hp, getElem_splittingPairs]

/-- The family at an index of the clause block. -/
theorem getElem?_splittingFamily_right (vs : List V) (φ : CNF V) {i : ℕ}
    (h : vs.length + 1 ≤ i) (hj : i - (vs.length + 1) < φ.length) :
    (splittingFamily vs φ)[i]? =
      some (splittingClause vs (φ[i - (vs.length + 1)]'hj)) := by
  have hp : (splittingPairs vs).length ≤ i := by rw [length_splittingPairs]; exact h
  have h1 : (splittingFamily vs φ)[i]?
      = (φ.map (splittingClause vs))[i - (splittingPairs vs).length]? :=
    List.getElem?_append_right hp
  rw [length_splittingPairs] at h1
  rw [h1, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-! ### The two readings

An assignment labels a literal by whether it holds; a labelling reads a
variable off the positive literal's side. -/

/-- The labelling an assignment induces: a literal element is labelled `true`
exactly when the literal holds. -/
def splittingAssign (vs : List V) (σ : V → Bool) (u : Fin (vs.length + 1) × Bool) : Bool :=
  u.2 == slotValue vs σ u.1

theorem splittingAssign_splittingElt {vs : List V} {σ : V → Bool} {l : Literal V}
    (hl : l.var ∈ vs) :
    splittingAssign vs σ (splittingElt vs l) = true ↔ l.Holds σ := by
  have h : splittingAssign vs σ (splittingElt vs l) = (l.polarity == σ l.var) := by
    rw [splittingAssign, splittingElt, slotValue_varSlot hl]
  rw [h, beq_iff_eq]
  exact eq_comm

/-- A labelling splitting every complementary pair puts the two elements of a
slot on opposite sides — the fact that turns a splitting into an assignment. -/
theorem splitting_neg_of_pairs {vs : List V} {φ : CNF V}
    {f : Fin (vs.length + 1) × Bool → Bool}
    (hf : ∀ A ∈ splittingFamily vs φ, (∃ u ∈ A, f u = true) ∧ ∃ u ∈ A, f u = false)
    (i : Fin (vs.length + 1)) : f (i, false) = !f (i, true) := by
  have hmem : splittingPair i ∈ splittingFamily vs φ :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  obtain ⟨⟨u, hu, hut⟩, ⟨v, hv, hvf⟩⟩ := hf _ hmem
  obtain ⟨j, b⟩ := u
  obtain ⟨j', b'⟩ := v
  rw [mem_splittingPair] at hu hv
  simp only at hu hv
  subst hu
  subst hv
  cases b <;> cases b' <;> simp_all

/-- Under such a labelling, a literal's element is labelled by whether the
literal holds for the assignment read off the positive side. -/
theorem splitting_splittingElt_iff {vs : List V}
    {f : Fin (vs.length + 1) × Bool → Bool}
    (hne : ∀ i, f (i, false) = !f (i, true)) (l : Literal V) :
    f (splittingElt vs l) = true ↔ l.Holds fun v ↦ f (varSlot vs v, true) := by
  cases hp : l.polarity <;>
    simp [splittingElt, Literal.Holds, hp, hne]

/-! ### Correctness -/

/-- **The mathematical content**: a formula is not-all-equal satisfiable
exactly when its literal set system can be split. The variable list is
arbitrary, asked only to name every variable that occurs. -/
theorem naeSatisfiable_iff_exists_splitting (φ : CNF V) (vs : List V)
    (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.var ∈ vs) :
    φ.NaeSatisfiable ↔
      ∃ f : Fin (vs.length + 1) × Bool → Bool, ∀ A ∈ splittingFamily vs φ,
        (∃ u ∈ A, f u = true) ∧ ∃ u ∈ A, f u = false := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨splittingAssign vs σ, fun A hA ↦ ?_⟩
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
      refine ⟨⟨(i, slotValue vs σ i), mem_splittingPair.mpr rfl, ?_⟩,
        ⟨(i, !slotValue vs σ i), mem_splittingPair.mpr rfl, ?_⟩⟩
      · simp [splittingAssign]
      · cases h : slotValue vs σ i <;> simp [splittingAssign, h]
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hA
      obtain ⟨⟨l, hl, hh⟩, ⟨l', hl', hh'⟩⟩ := hσ c hc
      refine ⟨⟨splittingElt vs l, mem_splittingClause.mpr ⟨l, hl, rfl⟩,
          (splittingAssign_splittingElt (hvs c hc l hl)).mpr hh⟩,
        ⟨splittingElt vs l', mem_splittingClause.mpr ⟨l', hl', rfl⟩, ?_⟩⟩
      rw [Bool.eq_false_iff, ne_eq, splittingAssign_splittingElt (hvs c hc l' hl')]
      exact hh'
  · rintro ⟨f, hf⟩
    have hne := splitting_neg_of_pairs hf
    refine ⟨fun v ↦ f (varSlot vs v, true), fun c hc ↦ ?_⟩
    obtain ⟨⟨u, hu, hut⟩, ⟨v, hv, hvf⟩⟩ :=
      hf _ (List.mem_append_right _ (List.mem_map_of_mem hc))
    obtain ⟨l, hl, rfl⟩ := mem_splittingClause.mp hu
    obtain ⟨l', hl', rfl⟩ := mem_splittingClause.mp hv
    refine ⟨⟨l, hl, (splitting_splittingElt_iff hne l).mp hut⟩, ⟨l', hl', ?_⟩⟩
    rw [← splitting_splittingElt_iff hne l', hvf]
    simp

/-! ### The reductions -/

/-- NAE-SAT reduces to SET SPLITTING: the literal set system. The target's
instance carries no threshold, so none is emitted. -/
def naeSatToSetSplitting : NAE_SAT ⟶ᵣ SET_SPLITTING where
  map x :=
    { U := Fin ((cnfVars x.φ).length + 1) × Bool
      family := splittingFamily (cnfVars x.φ) x.φ }
  correct x := by
    rw [show NAE_SAT x ↔ x.φ.NaeSatisfiable from Iff.rfl,
      naeSatisfiable_iff_exists_splitting x.φ (cnfVars x.φ)
        fun _ hc _ hl ↦ mem_cnfVars hc hl]
    exact exists_congr fun _ ↦ (forall_getElem_iff_forall_mem _ _).symm

/-- The empty clause is not not-all-equal satisfiable — a fixed no-instance of
NAE-SAT, which is what weakening the width restriction needs. -/
theorem not_naeSat_emptyClause : ¬ NAE_SAT { V := ℕ, φ := [[]] } := by
  rintro ⟨σ, hσ⟩
  obtain ⟨⟨l, hl, -⟩, -⟩ := hσ [] (List.mem_singleton_self _)
  exact absurd hl (List.not_mem_nil)

/-- NAE3SAT reduces to SET SPLITTING. The gadget is width-blind, so the
restriction is weakened away first: a formula with a clause of width other than
three goes to the empty clause, whose system cannot be split. -/
def nae3SatToSetSplitting : NAE_SAT3 ⟶ᵣ SET_SPLITTING :=
  (Reduction.ofRestrict _ { V := ℕ, φ := [[]] } not_naeSat_emptyClause).comp
    naeSatToSetSplitting

end Hardness

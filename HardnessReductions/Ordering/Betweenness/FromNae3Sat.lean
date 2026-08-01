import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Prod.Lex
import HardnessReductions.Logic.Nae3Sat
import HardnessReductions.Ordering.Betweenness

/-!
# NAE3SAT → BETWEENNESS

Opatrný's gadget. Garey–Johnson cite the reduction from SET SPLITTING; the
source here is NAE3SAT, whose clauses carry the not-all-equal condition the
gadget forbids one clause at a time, and whose *occurrences* are already
distinct objects — a set-splitting set of three elements would be too, but a
splitting family has sets of every size, and the gadget reads exactly three.

## What an arrangement decides

Betweenness is reversal-symmetric, so an arrangement decides nothing absolute.
One element is singled out as the **centre**, and an element's truth value is
the *side* of the centre it lands on. Two elements lie on opposite sides
exactly when the centre is between them, so `(u, centre, v)` is the gadget
language's "`u` and `v` disagree" — and that is all the language can say about
two elements alone. It is not enough: a system of disagreements is a
2-colouring problem. The clause gadget is where a third element buys the
not-all-equal condition.

## The gadget

Every variable slot gets its two literal elements, kept on opposite sides by
the triple `(lit⁺, centre, lit⁻)`, so a splitting *is* an assignment. Every
clause gets three **occurrence** elements, one per position, each held on the
side of the literal it reads by a triple against that literal's *complement*.
Occurrences rather than literals, because a clause may repeat a literal and a
triple with a repeated element is never between — the gadget would refuse a
satisfiable clause.

Each clause also gets one fresh element `aux`, with two triples:

* `(occ 0, centre, aux)` — `aux` sits on the side opposite the clause's first
  occurrence;
* `(occ 1, aux, occ 2)` — `aux` sits strictly between the other two.

If all three occurrences were on one side, `aux` would have to be on the other
side and yet between two elements of the first — impossible, since the open
interval between two elements on one side of the centre stays on that side.
That is the whole backward direction. Forwards, a not-all-equal clause leaves
`aux` a place: put every element on its side, and `aux` just inside the
outermost of `occ 1`, `occ 2` on the required side — which exists precisely
because the three are not all equal.

## The width restriction, reflected

NAE3SAT's clauses have width *exactly* three, so a clause of any other width
must be refused rather than truncated. It is, without a branch: each such
clause emits the degenerate triple `(centre, centre, centre)`, which no
arrangement satisfies (`not_btw_self`). An occurrence slot beyond a short
clause reads the dummy slot's positive literal, and nothing depends on that
reading.

## Building the arrangement

The forward direction hands `exists_btw_of_key` a key into `ℕ ×ₗ ℕ`: the first
coordinate is the element's *slot* — its index, offset by the number of
elements when it lies on the right of the centre, with the centre itself at
the boundary — and the second coordinate is `0` except for the clause elements,
which use it to sit inside a slot. No gap arithmetic is needed: the
lexicographic order provides the room, and every comparison the triples ask
for is decided by `omega` on the two coordinates.
-/

namespace Hardness

variable {V : Type} [DecidableEq V]

/-! ### General facts about sides of a centre -/

/-- The side of an element relative to a distinguished centre: `true` on the
centre's left. Reversing an arrangement complements every side, which is the
symmetry the gadget lives with. -/
def btwSideOf {A K : Type*} [LinearOrder K] (f : A → K) (z u : A) : Bool :=
  decide (f u < f z)

/-- The centre is between two elements exactly when they take opposite sides
of it; this is the direction every gadget reads. -/
theorem side_ne_of_btw {A K : Type*} [LinearOrder K] {f : A → K} {z u v : A}
    (h : Btw f (u, z, v)) : btwSideOf f z u ≠ btwSideOf f z v := by
  simp only [btwSideOf]
  simp only [Btw] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [decide_eq_true h1, decide_eq_false (asymm h2)]
    simp
  · rw [decide_eq_false (asymm h2), decide_eq_true h1]
    simp

/-- **The clause gadget**: an element opposite `a` and between `b` and `c`
cannot exist when `a`, `b` and `c` all lie on one side of the centre. The open
interval between two elements on one side stays on that side, so the fresh
element would have to be on both. -/
theorem not_all_side_eq_of_btw {A K : Type*} [LinearOrder K] {f : A → K}
    {z a b c w : A} (h1 : Btw f (a, z, w)) (h2 : Btw f (b, w, c)) :
    ¬ (btwSideOf f z a = btwSideOf f z b ∧ btwSideOf f z b = btwSideOf f z c) := by
  simp only [Btw, btwSideOf] at h1 h2 ⊢
  rintro ⟨hab, hbc⟩
  rcases hd : decide (f a < f z) with _ | _
  · -- Every one of `a`, `b`, `c` is on the right of the centre.
    rw [hd] at hab
    rw [← hab] at hbc
    have ha : ¬ f a < f z := of_decide_eq_false hd
    have hb : ¬ f b < f z := of_decide_eq_false hab.symm
    have hc : ¬ f c < f z := of_decide_eq_false hbc.symm
    have hw : f w < f z := by
      rcases h1 with ⟨hx, -⟩ | ⟨hx, -⟩
      · exact absurd hx ha
      · exact hx
    rcases h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hb (lt_trans hx hw)
    · exact hc (lt_trans hx hw)
  · -- Every one of `a`, `b`, `c` is on the left of the centre.
    rw [hd] at hab
    rw [← hab] at hbc
    have ha : f a < f z := of_decide_eq_true hd
    have hb : f b < f z := of_decide_eq_true hab.symm
    have hc : f c < f z := of_decide_eq_true hbc.symm
    have hw : f z < f w := by
      rcases h1 with ⟨-, hx⟩ | ⟨-, hx⟩
      · exact hx
      · exact absurd hx (asymm ha)
    rcases h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact absurd (lt_trans hw hy) (asymm hc)
    · exact absurd (lt_trans hw hy) (asymm hb)

/-- A not-all-equal triple of Booleans has a `true` and a `false` — the shape
the clause gadget hands back. -/
theorem exists_true_false_of_not_all_eq {x y z : Bool} (h : ¬ (x = y ∧ y = z)) :
    (x = true ∨ y = true ∨ z = true) ∧ (x = false ∨ y = false ∨ z = false) := by
  revert h
  cases x <;> cases y <;> cases z <;> simp

/-! ### The elements -/

/-- The elements of the betweenness system: the centre, the two literals of
each variable slot, the three occurrences of each clause, and one fresh element
per clause. -/
abbrev BtwElt (s m : ℕ) : Type :=
  Option ((Fin s × Bool) ⊕ ((Fin m × Fin 3) ⊕ Fin m))

/-- A prescribed triple of elements. -/
abbrev BtwTriple (s m : ℕ) : Type := BtwElt s m × BtwElt s m × BtwElt s m

/-- The centre: the element whose sides are the two truth values. -/
def btwCentre {s m : ℕ} : BtwElt s m := none

/-- The element of a literal, named by its variable slot and polarity. -/
def btwLit {s m : ℕ} (p : Fin s × Bool) : BtwElt s m := some (.inl p)

/-- The element of occurrence slot `j` of clause `i`. -/
def btwOcc {s m : ℕ} (i : Fin m) (j : Fin 3) : BtwElt s m := some (.inr (.inl (i, j)))

/-- The fresh element of clause `i`. -/
def btwAux {s m : ℕ} (i : Fin m) : BtwElt s m := some (.inr (.inr i))

/-! ### The triples -/

/-- The slot and polarity that occurrence slot `j` of a clause reads: the
literal there, or the dummy slot's positive literal when the clause is too
short — a reading nothing depends on, since a clause of width other than three
is refused outright. -/
def occSlot (vs : List V) (c : Clause V) (j : Fin 3) : Fin (vs.length + 1) × Bool :=
  (c[j.1]?).elim (Fin.last vs.length, true) fun l ↦ (varSlot vs l.var, l.polarity)

/-- One triple per variable slot: the two literals of a slot take opposite
sides of the centre. -/
def pairTriples (s m : ℕ) : List (BtwTriple s m) :=
  (List.finRange s).map fun i ↦ (btwLit (i, true), btwCentre, btwLit (i, false))

/-- One triple per occurrence slot: the occurrence takes the side opposite the
*complement* of the literal it reads, hence the side of that literal itself. -/
def linkTriples (vs : List V) (φ : CNF V) : List (BtwTriple (vs.length + 1) φ.length) :=
  (List.finRange φ.length).flatMap fun i ↦
    (List.finRange 3).map fun j ↦
      (btwOcc i j, btwCentre,
        btwLit ((occSlot vs (φ[i.1]'i.isLt) j).1, !(occSlot vs (φ[i.1]'i.isLt) j).2))

/-- Two triples per clause: the fresh element sits opposite the first
occurrence and between the other two. -/
def clauseTriples (s m : ℕ) : List (BtwTriple s m) :=
  (List.finRange m).flatMap fun i ↦
    [(btwOcc i 0, btwCentre, btwAux i), (btwOcc i 1, btwAux i, btwOcc i 2)]

/-- One degenerate triple per clause of width other than three: no arrangement
puts an element strictly between itself and itself, so such a clause makes the
whole system unsatisfiable. -/
def widthTriples (vs : List V) (φ : CNF V) : List (BtwTriple (vs.length + 1) φ.length) :=
  (List.finRange φ.length).flatMap fun i ↦
    if (φ[i.1]'i.isLt).length = 3 then [] else [(btwCentre, btwCentre, btwCentre)]

/-- The prescribed triples of the gadget, in the order the certificate emits
them. -/
def btwTriples (vs : List V) (φ : CNF V) : List (BtwTriple (vs.length + 1) φ.length) :=
  pairTriples _ _ ++ linkTriples vs φ ++ clauseTriples _ _ ++ widthTriples vs φ

theorem mem_btwTriples_pair (vs : List V) (φ : CNF V) (i : Fin (vs.length + 1)) :
    (btwLit (i, true), btwCentre, btwLit (i, false)) ∈ btwTriples vs φ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (List.mem_finRange i))))

theorem mem_btwTriples_link (vs : List V) (φ : CNF V) (i : Fin φ.length) (j : Fin 3) :
    (btwOcc i j, btwCentre,
        btwLit ((occSlot vs (φ[i.1]'i.isLt) j).1, !(occSlot vs (φ[i.1]'i.isLt) j).2))
      ∈ btwTriples vs φ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map_of_mem (List.mem_finRange j)⟩)))

theorem mem_btwTriples_clause_fst (vs : List V) (φ : CNF V) (i : Fin φ.length) :
    (btwOcc i 0, btwCentre, btwAux i) ∈ btwTriples vs φ :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩))

theorem mem_btwTriples_clause_snd (vs : List V) (φ : CNF V) (i : Fin φ.length) :
    (btwOcc i 1, btwAux i, btwOcc i 2) ∈ btwTriples vs φ :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))

theorem mem_btwTriples_width (vs : List V) (φ : CNF V) (i : Fin φ.length)
    (h : (φ[i.1]'i.isLt).length ≠ 3) :
    ((btwCentre, btwCentre, btwCentre) : BtwTriple (vs.length + 1) φ.length)
      ∈ btwTriples vs φ :=
  List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by rw [if_neg h]; exact List.mem_cons_self⟩)

/-! ### Reading an assignment off an arrangement -/

/-- The reading of an in-range occurrence slot: the literal that sits there. -/
theorem occSlot_of_lt {vs : List V} {c : Clause V} {j : Fin 3} (h : j.1 < c.length) :
    occSlot vs c j = (varSlot vs (c[j.1]'h).var, (c[j.1]'h).polarity) := by
  rw [occSlot, List.getElem?_eq_getElem h]
  rfl

/-- **The forward direction**: an arrangement of the gadget's elements forces
every clause to have width three, and its sides of the centre are a
not-all-equal satisfying assignment. -/
theorem nae_of_btw {K : Type*} [LinearOrder K] (vs : List V) (φ : CNF V)
    (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.var ∈ vs)
    (f : BtwElt (vs.length + 1) φ.length → K)
    (hf : ∀ t ∈ btwTriples vs φ, Btw f t) :
    (∀ c ∈ φ, c.length = 3) ∧ φ.NaeSatisfiable := by
  set sd : BtwElt (vs.length + 1) φ.length → Bool :=
    btwSideOf f (btwCentre : BtwElt (vs.length + 1) φ.length) with hsd
  -- The widths, from the degenerate triples.
  have hwidth : ∀ i : Fin φ.length, (φ[i.1]'i.isLt).length = 3 := by
    intro i
    by_contra hne
    exact not_btw_self f btwCentre (hf _ (mem_btwTriples_width vs φ i hne))
  -- The complementary pairs take opposite sides.
  have hpair : ∀ i : Fin (vs.length + 1),
      sd (btwLit (i, false)) = !sd (btwLit (i, true)) := by
    intro i
    have := side_ne_of_btw (hf _ (mem_btwTriples_pair vs φ i))
    rw [← hsd] at this
    revert this
    rcases sd (btwLit (i, true)) with _ | _ <;>
      rcases sd (btwLit (i, false)) with _ | _ <;> simp_all
  -- A literal element's side, in terms of the assignment read off the
  -- positive literals.
  set σ : V → Bool := fun v ↦ sd (btwLit (varSlot vs v, true)) with hσ
  have hlit : ∀ (p : Fin (vs.length + 1) × Bool),
      sd (btwLit (p.1, !p.2)) = !sd (btwLit p) := by
    rintro ⟨i, b⟩
    cases b
    · simp only [Bool.not_false]
      rw [hpair i]
      simp
    · simpa using hpair i
  -- An occurrence takes the side of the literal it reads.
  have hocc : ∀ (i : Fin φ.length) (j : Fin 3),
      sd (btwOcc i j) = sd (btwLit (occSlot vs (φ[i.1]'i.isLt) j)) := by
    intro i j
    have hne := side_ne_of_btw (hf _ (mem_btwTriples_link vs φ i j))
    rw [← hsd] at hne
    have := hlit (occSlot vs (φ[i.1]'i.isLt) j)
    revert hne this
    rcases sd (btwOcc i j) with _ | _ <;>
      rcases sd (btwLit (occSlot vs (φ[i.1]'i.isLt) j)) with _ | _ <;> simp_all
  refine ⟨fun c hc ↦ ?_, σ, fun c hc ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact hwidth ⟨i, hi⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    set I : Fin φ.length := ⟨i, hi⟩ with hI
    -- Each occurrence's side is the truth value of the literal it reads.
    have hval : ∀ j : Fin 3, ∃ l ∈ φ[i]'hi, sd (btwOcc I j) = decide (l.Holds σ) := by
      intro j
      have hj : j.1 < (φ[I.1]'I.isLt).length := by rw [hwidth I]; exact j.isLt
      refine ⟨(φ[I.1]'I.isLt)[j.1]'hj, List.getElem_mem hj, ?_⟩
      rw [hocc I j, occSlot_of_lt hj]
      set l := (φ[I.1]'I.isLt)[j.1]'hj with hl
      have hmem : l.var ∈ vs := hvs _ (List.getElem_mem I.isLt) l (List.getElem_mem hj)
      cases hp : l.polarity
      · rw [hpair]
        simp only [Literal.Holds, hp, hσ]
        rcases sd (btwLit (varSlot vs l.var, true)) with _ | _ <;> simp
      · simp only [Literal.Holds, hp, hσ]
        rcases sd (btwLit (varSlot vs l.var, true)) with _ | _ <;> simp
    have hnae := not_all_side_eq_of_btw (hf _ (mem_btwTriples_clause_fst vs φ I))
      (hf _ (mem_btwTriples_clause_snd vs φ I))
    rw [← hsd] at hnae
    obtain ⟨htrue, hfalse⟩ := exists_true_false_of_not_all_eq hnae
    constructor
    · rcases htrue with h | h | h
      · obtain ⟨l, hlm, hle⟩ := hval 0
        exact ⟨l, hlm, of_decide_eq_true (hle ▸ h)⟩
      · obtain ⟨l, hlm, hle⟩ := hval 1
        exact ⟨l, hlm, of_decide_eq_true (hle ▸ h)⟩
      · obtain ⟨l, hlm, hle⟩ := hval 2
        exact ⟨l, hlm, of_decide_eq_true (hle ▸ h)⟩
    · rcases hfalse with h | h | h
      · obtain ⟨l, hlm, hle⟩ := hval 0
        exact ⟨l, hlm, of_decide_eq_false (hle ▸ h)⟩
      · obtain ⟨l, hlm, hle⟩ := hval 1
        exact ⟨l, hlm, of_decide_eq_false (hle ▸ h)⟩
      · obtain ⟨l, hlm, hle⟩ := hval 2
        exact ⟨l, hlm, of_decide_eq_false (hle ▸ h)⟩

/-! ### The arrangement built from an assignment

The key is a pair, ordered lexicographically. Its first coordinate is the
element's *slot*: the index within its side, shifted past the centre's slot
`btwMid` when the element lies on the right. Its second coordinate is `0` for
everything except a clause's fresh element, which uses it to sit inside a slot
— which is exactly the room the gadget needs and the reason no gap arithmetic
appears anywhere. -/

/-- The index of a side-placed element within its side: the two literals of
each variable slot, then the three occurrences of each clause. -/
def btwIdx {s m : ℕ} : BtwElt s m → ℕ
  | some (.inl (i, b)) => 2 * i.1 + (if b then 0 else 1)
  | some (.inr (.inl (i, j))) => 2 * s + 3 * i.1 + j.1
  | _ => 0

/-- The centre's own slot: one past every index, so that the elements on the
left of the centre are exactly those whose slot is their index. -/
def btwMid (s m : ℕ) : ℕ := 2 * s + 3 * m

@[simp] theorem btwIdx_lit {s m : ℕ} (p : Fin s × Bool) :
    btwIdx (m := m) (btwLit p) = 2 * p.1.1 + (if p.2 then 0 else 1) := by
  obtain ⟨i, b⟩ := p; rfl

@[simp] theorem btwIdx_occ {s m : ℕ} (i : Fin m) (j : Fin 3) :
    btwIdx (s := s) (btwOcc i j) = 2 * s + 3 * i.1 + j.1 := rfl

theorem btwIdx_lit_lt {s m : ℕ} (p : Fin s × Bool) :
    btwIdx (m := m) (btwLit p) < btwMid s m := by
  have := p.1.isLt
  rw [btwIdx_lit, btwMid]
  split <;> omega

theorem btwIdx_occ_lt {s m : ℕ} (i : Fin m) (j : Fin 3) :
    btwIdx (s := s) (btwOcc i j) < btwMid s m := by
  have := i.isLt
  have := j.isLt
  rw [btwIdx_occ, btwMid]
  omega

/-- The side a literal element takes: `true` — the left of the centre — exactly
when the literal holds. -/
def litSide (vs : List V) (σ : V → Bool) (p : Fin (vs.length + 1) × Bool) : Bool :=
  p.2 == slotValue vs σ p.1

/-- The side each element takes. An occurrence copies the side of the literal
it reads; the centre and the fresh elements are placed by other means, and the
value here is not read for them. -/
def btwSide (vs : List V) (φ : CNF V) (σ : V → Bool) :
    BtwElt (vs.length + 1) φ.length → Bool
  | some (.inl p) => litSide vs σ p
  | some (.inr (.inl (i, j))) => litSide vs σ (occSlot vs (φ[i.1]'i.isLt) j)
  | _ => false

@[simp] theorem btwSide_lit (vs : List V) (φ : CNF V) (σ : V → Bool)
    (p : Fin (vs.length + 1) × Bool) :
    btwSide vs φ σ (btwLit p) = litSide vs σ p := rfl

@[simp] theorem btwSide_occ (vs : List V) (φ : CNF V) (σ : V → Bool)
    (i : Fin φ.length) (j : Fin 3) :
    btwSide vs φ σ (btwOcc i j) = litSide vs σ (occSlot vs (φ[i.1]'i.isLt) j) := rfl

/-- The slot of a side-placed element: its index on the left of the centre,
that index shifted past the centre on the right. -/
def btwSlot (vs : List V) (φ : CNF V) (σ : V → Bool)
    (u : BtwElt (vs.length + 1) φ.length) : ℕ :=
  if btwSide vs φ σ u then btwIdx u else btwMid (vs.length + 1) φ.length + 1 + btwIdx u

theorem btwSlot_lt_mid {vs : List V} {φ : CNF V} {σ : V → Bool}
    {u : BtwElt (vs.length + 1) φ.length} (hb : btwIdx u < btwMid (vs.length + 1) φ.length)
    (hs : btwSide vs φ σ u = true) : btwSlot vs φ σ u < btwMid (vs.length + 1) φ.length := by
  rw [btwSlot, if_pos hs]
  exact hb

theorem mid_lt_btwSlot {vs : List V} {φ : CNF V} {σ : V → Bool}
    {u : BtwElt (vs.length + 1) φ.length} (hs : btwSide vs φ σ u = false) :
    btwMid (vs.length + 1) φ.length < btwSlot vs φ σ u := by
  rw [btwSlot, if_neg (by rw [hs]; exact Bool.false_ne_true)]
  omega

theorem btwSlot_ne {vs : List V} {φ : CNF V} {σ : V → Bool}
    {u v : BtwElt (vs.length + 1) φ.length}
    (hbu : btwIdx u < btwMid (vs.length + 1) φ.length)
    (hbv : btwIdx v < btwMid (vs.length + 1) φ.length) (h : btwIdx u ≠ btwIdx v) :
    btwSlot vs φ σ u ≠ btwSlot vs φ σ v := by
  rw [btwSlot, btwSlot]
  rcases hu : btwSide vs φ σ u <;> rcases hv : btwSide vs φ σ v <;>
    simp only [Bool.false_eq_true, if_true, if_false] <;> omega

/-- The slot the fresh element of a clause takes: just inside the outermost of
the clause's second and third occurrences, on the side required by the first.
The second coordinate of the key makes "just inside" a genuine position. -/
def btwAuxSlot (vs : List V) (φ : CNF V) (σ : V → Bool) (i : Fin φ.length) : ℕ :=
  if btwSide vs φ σ (btwOcc i 0) then
    max (btwSlot vs φ σ (btwOcc i 1)) (btwSlot vs φ σ (btwOcc i 2)) - 1
  else min (btwSlot vs φ σ (btwOcc i 1)) (btwSlot vs φ σ (btwOcc i 2))

/-- **The arrangement**, as a key into the lexicographic product. -/
def btwKey (vs : List V) (φ : CNF V) (σ : V → Bool) :
    BtwElt (vs.length + 1) φ.length → ℕ ×ₗ ℕ
  | none => toLex (btwMid (vs.length + 1) φ.length, 0)
  | some (.inr (.inr i)) => toLex (btwAuxSlot vs φ σ i, i.1 + 1)
  | some (.inl p) => toLex (btwSlot vs φ σ (btwLit p), 0)
  | some (.inr (.inl (i, j))) => toLex (btwSlot vs φ σ (btwOcc i j), 0)

@[simp] theorem btwKey_centre (vs : List V) (φ : CNF V) (σ : V → Bool) :
    btwKey vs φ σ btwCentre = toLex (btwMid (vs.length + 1) φ.length, 0) := rfl

@[simp] theorem btwKey_lit (vs : List V) (φ : CNF V) (σ : V → Bool)
    (p : Fin (vs.length + 1) × Bool) :
    btwKey vs φ σ (btwLit p) = toLex (btwSlot vs φ σ (btwLit p), 0) := rfl

@[simp] theorem btwKey_occ (vs : List V) (φ : CNF V) (σ : V → Bool)
    (i : Fin φ.length) (j : Fin 3) :
    btwKey vs φ σ (btwOcc i j) = toLex (btwSlot vs φ σ (btwOcc i j), 0) := rfl

@[simp] theorem btwKey_aux (vs : List V) (φ : CNF V) (σ : V → Bool) (i : Fin φ.length) :
    btwKey vs φ σ (btwAux i) = toLex (btwAuxSlot vs φ σ i, i.1 + 1) := rfl

/-! ### The arrangement is one-to-one -/

/-- The centre's slot is taken by no side-placed element. -/
theorem btwSlot_ne_mid {vs : List V} {φ : CNF V} {σ : V → Bool}
    {u : BtwElt (vs.length + 1) φ.length} (hb : btwIdx u < btwMid (vs.length + 1) φ.length) :
    btwSlot vs φ σ u ≠ btwMid (vs.length + 1) φ.length := by
  rcases hs : btwSide vs φ σ u with _ | _
  · exact Nat.ne_of_gt (mid_lt_btwSlot hs)
  · exact Nat.ne_of_lt (btwSlot_lt_mid hb hs)

/-- **The key is one-to-one.** The second coordinate separates the clauses'
fresh elements from everything else, the centre's slot is taken by nothing
else, and within a side the index is a mixed-radix layout. -/
theorem btwKey_injective (vs : List V) (φ : CNF V) (σ : V → Bool) :
    Function.Injective (btwKey vs φ σ) := by
  have hslot : ∀ {u v : BtwElt (vs.length + 1) φ.length},
      btwIdx u < btwMid (vs.length + 1) φ.length →
      btwIdx v < btwMid (vs.length + 1) φ.length →
      btwSlot vs φ σ u = btwSlot vs φ σ v → btwIdx u = btwIdx v := by
    intro u v hu hv h
    by_contra hc
    exact btwSlot_ne hu hv hc h
  rintro (_ | (p | (⟨i, j⟩ | i))) (_ | (p' | (⟨i', j'⟩ | i'))) huv <;>
    simp only [btwKey, toLex_inj, Prod.mk.injEq] at huv
  · rfl
  · exact absurd huv.1.symm (btwSlot_ne_mid (btwIdx_lit_lt p'))
  · exact absurd huv.1.symm (btwSlot_ne_mid (btwIdx_occ_lt i' j'))
  · omega
  · exact absurd huv.1 (btwSlot_ne_mid (btwIdx_lit_lt p))
  · have h := hslot (btwIdx_lit_lt p) (btwIdx_lit_lt p') huv.1
    rw [btwIdx_lit, btwIdx_lit] at h
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := p'
    have ha := a.isLt
    have ha' := a'.isLt
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_true, if_false] at h <;>
      first
        | omega
        | (obtain rfl : a = a' := Fin.ext (by omega); rfl)
  · have h := hslot (btwIdx_lit_lt p) (btwIdx_occ_lt i' j') huv.1
    rw [btwIdx_lit, btwIdx_occ] at h
    have := p.1.isLt
    revert h
    split <;> omega
  · omega
  · exact absurd huv.1 (btwSlot_ne_mid (btwIdx_occ_lt i j))
  · have h := hslot (btwIdx_occ_lt i j) (btwIdx_lit_lt p') huv.1
    rw [btwIdx_occ, btwIdx_lit] at h
    have := p'.1.isLt
    revert h
    split <;> omega
  · have h := hslot (btwIdx_occ_lt i j) (btwIdx_occ_lt i' j') huv.1
    rw [btwIdx_occ, btwIdx_occ] at h
    have hj := j.isLt
    have hj' := j'.isLt
    obtain rfl : i = i' := Fin.ext (by omega)
    obtain rfl : j = j' := Fin.ext (by omega)
    rfl
  · omega
  · omega
  · omega
  · omega
  · obtain rfl : i = i' := Fin.ext (by omega)
    rfl

/-! ### The arrangement satisfies the triples -/

/-- An element on the left of the centre keys below it. -/
theorem key_lt_centre {vs : List V} {φ : CNF V} {σ : V → Bool}
    {u : BtwElt (vs.length + 1) φ.length} (hb : btwIdx u < btwMid (vs.length + 1) φ.length)
    (hu : btwKey vs φ σ u = toLex (btwSlot vs φ σ u, 0))
    (hs : btwSide vs φ σ u = true) :
    btwKey vs φ σ u < btwKey vs φ σ btwCentre := by
  rw [hu, btwKey_centre, Prod.Lex.lt_iff]
  exact Or.inl (btwSlot_lt_mid hb hs)

/-- An element on the right of the centre keys above it. -/
theorem centre_lt_key {vs : List V} {φ : CNF V} {σ : V → Bool}
    {u : BtwElt (vs.length + 1) φ.length}
    (hu : btwKey vs φ σ u = toLex (btwSlot vs φ σ u, 0))
    (hs : btwSide vs φ σ u = false) :
    btwKey vs φ σ btwCentre < btwKey vs φ σ u := by
  rw [hu, btwKey_centre, Prod.Lex.lt_iff]
  exact Or.inl (mid_lt_btwSlot hs)

/-- The centre is between two side-placed elements taking opposite sides. -/
theorem btw_centre_of_side_ne {vs : List V} {φ : CNF V} {σ : V → Bool}
    {u v : BtwElt (vs.length + 1) φ.length}
    (hu : btwKey vs φ σ u = toLex (btwSlot vs φ σ u, 0))
    (hv : btwKey vs φ σ v = toLex (btwSlot vs φ σ v, 0))
    (hbu : btwIdx u < btwMid (vs.length + 1) φ.length)
    (hbv : btwIdx v < btwMid (vs.length + 1) φ.length)
    (h : btwSide vs φ σ u ≠ btwSide vs φ σ v) :
    Btw (btwKey vs φ σ) (u, btwCentre, v) := by
  rcases hsu : btwSide vs φ σ u with _ | _ <;> rcases hsv : btwSide vs φ σ v with _ | _
  · exact absurd (hsu.trans hsv.symm) h
  · exact Or.inr ⟨key_lt_centre hbv hv hsv, centre_lt_key hu hsu⟩
  · exact Or.inl ⟨key_lt_centre hbu hu hsu, centre_lt_key hv hsv⟩
  · exact absurd (hsu.trans hsv.symm) h

/-- **The first clause triple**: the fresh element takes the side opposite the
clause's first occurrence. Its slot is `1` short of the outermost of the other
two occurrences on the right, or their innermost on the left, and the
not-all-equal condition is exactly what puts that slot on the required side. -/
theorem btw_centre_aux (vs : List V) (φ : CNF V) (σ : V → Bool) (i : Fin φ.length)
    (hne : ¬ (btwSide vs φ σ (btwOcc i 0) = btwSide vs φ σ (btwOcc i 1) ∧
        btwSide vs φ σ (btwOcc i 1) = btwSide vs φ σ (btwOcc i 2))) :
    Btw (btwKey vs φ σ) (btwOcc i 0, btwCentre, btwAux i) := by
  rcases h0 : btwSide vs φ σ (btwOcc i 0) with _ | _
  · -- The first occurrence is on the right, so the fresh element goes left.
    have h12 : btwSide vs φ σ (btwOcc i 1) = true ∨ btwSide vs φ σ (btwOcc i 2) = true := by
      rcases h1 : btwSide vs φ σ (btwOcc i 1) with _ | _
      · rcases h2 : btwSide vs φ σ (btwOcc i 2) with _ | _
        · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ hne
        · exact Or.inr rfl
      · exact Or.inl rfl
    have hs : btwAuxSlot vs φ σ i
        = min (btwSlot vs φ σ (btwOcc i 1)) (btwSlot vs φ σ (btwOcc i 2)) := by
      rw [btwAuxSlot, if_neg (by simp [h0])]
    have hlt : btwAuxSlot vs φ σ i < btwMid (vs.length + 1) φ.length := by
      rcases h12 with h | h
      · have := btwSlot_lt_mid (btwIdx_occ_lt i 1) h
        omega
      · have := btwSlot_lt_mid (btwIdx_occ_lt i 2) h
        omega
    refine Or.inr ⟨?_, centre_lt_key rfl h0⟩
    simp only [btwKey_aux, btwKey_centre, Prod.Lex.lt_iff, ofLex_toLex]
    omega
  · -- The first occurrence is on the left, so the fresh element goes right.
    have h12 : btwSide vs φ σ (btwOcc i 1) = false ∨ btwSide vs φ σ (btwOcc i 2) = false := by
      rcases h1 : btwSide vs φ σ (btwOcc i 1) with _ | _
      · exact Or.inl rfl
      · rcases h2 : btwSide vs φ σ (btwOcc i 2) with _ | _
        · exact Or.inr rfl
        · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ hne
    have hs : btwAuxSlot vs φ σ i
        = max (btwSlot vs φ σ (btwOcc i 1)) (btwSlot vs φ σ (btwOcc i 2)) - 1 := by
      rw [btwAuxSlot, if_pos h0]
    have hge : btwMid (vs.length + 1) φ.length ≤ btwAuxSlot vs φ σ i := by
      rcases h12 with h | h
      · have := mid_lt_btwSlot (σ := σ) h
        omega
      · have := mid_lt_btwSlot (σ := σ) h
        omega
    refine Or.inl ⟨key_lt_centre (btwIdx_occ_lt i 0) rfl h0, ?_⟩
    simp only [btwKey_aux, btwKey_centre, Prod.Lex.lt_iff, ofLex_toLex]
    omega

/-- **The second clause triple**: the fresh element lies between the clause's
other two occurrences. It sits one short of the outermost or exactly at the
innermost of the two, and the second coordinate of the key supplies the room —
no assumption on the assignment is needed. -/
theorem btw_aux_between (vs : List V) (φ : CNF V) (σ : V → Bool) (i : Fin φ.length) :
    Btw (btwKey vs φ σ) (btwOcc i 1, btwAux i, btwOcc i 2) := by
  have hne : btwSlot vs φ σ (btwOcc i 1) ≠ btwSlot vs φ σ (btwOcc i 2) :=
    btwSlot_ne (btwIdx_occ_lt i 1) (btwIdx_occ_lt i 2)
      (by rw [btwIdx_occ, btwIdx_occ]; omega)
  have hrange : min (btwSlot vs φ σ (btwOcc i 1)) (btwSlot vs φ σ (btwOcc i 2))
        ≤ btwAuxSlot vs φ σ i ∧
      btwAuxSlot vs φ σ i
        < max (btwSlot vs φ σ (btwOcc i 1)) (btwSlot vs φ σ (btwOcc i 2)) := by
    rw [btwAuxSlot]
    split <;> omega
  rcases Nat.lt_or_ge (btwSlot vs φ σ (btwOcc i 1)) (btwSlot vs φ σ (btwOcc i 2)) with h | h
  · refine Or.inl ⟨?_, ?_⟩ <;>
      simp only [btwKey_occ, btwKey_aux, Prod.Lex.lt_iff, ofLex_toLex] <;> omega
  · refine Or.inr ⟨?_, ?_⟩ <;>
      simp only [btwKey_occ, btwKey_aux, Prod.Lex.lt_iff, ofLex_toLex] <;> omega

/-! ### The two sides of the correspondence -/

omit [DecidableEq V] in
/-- A literal element and its complement take opposite sides. -/
theorem litSide_not (vs : List V) (σ : V → Bool) (p : Fin (vs.length + 1) × Bool) :
    litSide vs σ (p.1, !p.2) = !litSide vs σ p := by
  obtain ⟨i, b⟩ := p
  cases b <;> cases hv : slotValue vs σ i <;> simp [litSide, hv]

/-- An occurrence's side is the truth value of the literal it reads. -/
theorem btwSide_occ_holds (vs : List V) (φ : CNF V) (σ : V → Bool)
    (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.var ∈ vs) {i : Fin φ.length} {j : Fin 3}
    (hj : j.1 < (φ[i.1]'i.isLt).length) :
    btwSide vs φ σ (btwOcc i j) = decide (((φ[i.1]'i.isLt)[j.1]'hj).Holds σ) := by
  rw [btwSide_occ, occSlot_of_lt hj, litSide,
    slotValue_varSlot (hvs _ (List.getElem_mem i.isLt) _ (List.getElem_mem hj))]
  cases hp : ((φ[i.1]'i.isLt)[j.1]'hj).polarity <;>
    cases hv : σ ((φ[i.1]'i.isLt)[j.1]'hj).var <;>
      simp [Literal.Holds, hp, hv]

/-- A not-all-equal satisfied clause of width three leaves its three
occurrences not all on one side — the hypothesis the fresh element needs. -/
theorem not_all_side_eq_of_nae (vs : List V) (φ : CNF V) (σ : V → Bool)
    (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.var ∈ vs) (i : Fin φ.length)
    (hw : (φ[i.1]'i.isLt).length = 3) (hnae : Clause.Nae σ (φ[i.1]'i.isLt)) :
    ¬ (btwSide vs φ σ (btwOcc i 0) = btwSide vs φ σ (btwOcc i 1) ∧
        btwSide vs φ σ (btwOcc i 1) = btwSide vs φ σ (btwOcc i 2)) := by
  rintro ⟨h01, h12⟩
  have hall : ∀ k : Fin 3, btwSide vs φ σ (btwOcc i k) = btwSide vs φ σ (btwOcc i 0) := by
    intro k
    have hk : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
    rcases hk k with rfl | rfl | rfl
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
  obtain ⟨⟨l, hl, hh⟩, ⟨l', hl', hh'⟩⟩ := hnae
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hl'
  have e1 := btwSide_occ_holds vs φ σ hvs (i := i) (j := ⟨j, by omega⟩) hj
  have e2 := btwSide_occ_holds vs φ σ hvs (i := i) (j := ⟨j', by omega⟩) hj'
  rw [hall ⟨j, by omega⟩, decide_eq_true hh] at e1
  rw [hall ⟨j', by omega⟩, decide_eq_false hh'] at e2
  exact absurd (e1.symm.trans e2) (by simp)

/-- **The backward direction**: a not-all-equal satisfying assignment of a
width-three formula arranges the gadget's elements. -/
theorem exists_btw_of_nae (vs : List V) (φ : CNF V)
    (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.var ∈ vs) (hw : ∀ c ∈ φ, c.length = 3)
    (hsat : φ.NaeSatisfiable) :
    ∃ f : BtwElt (vs.length + 1) φ.length →
        Fin (Fintype.card (BtwElt (vs.length + 1) φ.length)),
      Function.Injective f ∧ ∀ t ∈ btwTriples vs φ, Btw f t := by
  obtain ⟨σ, hσ⟩ := hsat
  refine exists_btw_of_key _ (btwKey vs φ σ) (btwKey_injective vs φ σ) ?_
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with h | h
      · -- A complementary pair.
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
        refine btw_centre_of_side_ne rfl rfl (btwIdx_lit_lt _) (btwIdx_lit_lt _) ?_
        rw [btwSide_lit, btwSide_lit]
        cases hv : slotValue vs σ i <;> simp [litSide, hv]
      · -- An occurrence against its literal's complement.
        obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
        refine btw_centre_of_side_ne rfl rfl (btwIdx_occ_lt _ _) (btwIdx_lit_lt _) ?_
        rw [btwSide_occ, btwSide_lit, litSide_not]
        cases litSide vs σ (occSlot vs (φ[i.1]'i.isLt) j) <;> simp
    · -- A clause's two triples.
      obtain ⟨i, -, h⟩ := List.mem_flatMap.mp ht
      have hne := not_all_side_eq_of_nae vs φ σ hvs i
        (hw _ (List.getElem_mem i.isLt)) (hσ _ (List.getElem_mem i.isLt))
      rcases List.mem_cons.mp h with rfl | h
      · exact btw_centre_aux vs φ σ i hne
      · obtain rfl := List.mem_singleton.mp h
        exact btw_aux_between vs φ σ i
  · -- No clause has width other than three, so nothing is emitted here.
    obtain ⟨i, -, h⟩ := List.mem_flatMap.mp ht
    rw [if_pos (hw _ (List.getElem_mem i.isLt))] at h
    exact absurd h (List.not_mem_nil)

/-! ### The reduction -/

/-- **The mathematical content**: the gadget's triple system can be arranged
exactly when the formula has all its clauses of width three and is
not-all-equal satisfiable. The variable list is arbitrary, asked only to name
every variable that occurs. -/
theorem exists_btw_iff_naeSatisfiable (vs : List V) (φ : CNF V)
    (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.var ∈ vs) :
    (∃ f : BtwElt (vs.length + 1) φ.length →
        Fin (Fintype.card (BtwElt (vs.length + 1) φ.length)),
      Function.Injective f ∧ ∀ t ∈ btwTriples vs φ, Btw f t) ↔
      (∀ c ∈ φ, c.length = 3) ∧ φ.NaeSatisfiable :=
  ⟨fun ⟨f, _, hf⟩ ↦ nae_of_btw vs φ hvs f hf,
    fun h ↦ exists_btw_of_nae vs φ hvs h.1 h.2⟩

/-- NAE3SAT reduces to BETWEENNESS: the literal, occurrence and clause
elements of Opatrný's gadget. The width restriction is reflected by the
degenerate triples, not assumed. -/
def nae3SatToBetweenness : NAE_SAT3 ⟶ᵣ BETWEENNESS where
  map x :=
    { A := BtwElt ((cnfVars x.φ).length + 1) x.φ.length
      triples := btwTriples (cnfVars x.φ) x.φ }
  correct x :=
    (exists_btw_iff_naeSatisfiable (cnfVars x.φ) x.φ
      fun _ hc _ hl ↦ mem_cnfVars hc hl).symm

end Hardness

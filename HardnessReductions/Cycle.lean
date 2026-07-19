import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic

/-!
# Chaining a family into a cycle

Two gadgets in this library take the members of a group — the occurrences of
one variable — and chain them into a cycle, so that a local constraint between
consecutive members forces a global agreement across the whole group:

* the implication clauses `x_o → x_{o'}` that bound occurrences in 3SAT
  (`Logic/Sat3/BoundedOcc/FromSat.lean`), and
* the alternating circuit `T_1 F_1 T_2 F_2 …` of degree-bounded VERTEX COVER
  (`Graph/VertexCover/BoundedDegree/FromSat3.lean`).

They share their apparatus, which is what this file holds. The cycle is
`finRotate` on the positions of the group's list; `val_finRotate` is the closed
form a certificate has to reproduce (`Code` has branches but no `Fin`
arithmetic), and `eq_of_finRotate_closed` is the forcing argument — a Boolean
property that propagates one step around the cycle is constant on it.

The counting lemmas are the other half. A cyclic family touches each name a
bounded number of times, and both gadgets have to prove it: there, to bound a
variable's occurrences; here, to bound a vertex's degree. In both cases the sum
is over the groups, all but one contribute nothing, and inside the surviving
group the rotation's injectivity leaves at most one match.
-/

namespace Hardness

/-! ## The rotation -/

/-- The rotation `i ↦ i + 1` on `Fin k`, in closed form over the raw index: the
successor, wrapping to zero at the end. This is the form in which a certificate
computes the cycle successor, `Code` having branches but no `Fin` arithmetic. -/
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

/-- **The forcing argument**: a Boolean function on `Fin k` closed under the
rotation `i ↦ i + 1` (truth propagates one step around the cycle) is constant.
Truth travels forward to every larger index, then around the corner from the
last position to the zeroth, and so reaches everything. -/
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

/-! ## Counting the touches of a cyclic family -/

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

/-- A `countP` over a duplicate-free list whose predicate cannot hold at two
different elements is at most one. The form that needs no *name* for the
matching element — which is what an edge family chained by a rotation offers:
the match is unique because the rotation is injective, not because anyone can
say where it is. -/
theorem countP_le_one_of_unique {α : Type*} {p : α → Bool} {l : List α}
    (hnd : l.Nodup) (h : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) :
    l.countP p ≤ 1 :=
  countP_le_one_of_pairwise
    (hnd.imp_of_mem fun ha hb hne hp ↦ hne (h _ ha _ hb hp.1 hp.2))

/-- A `countP` over a duplicate-free list whose predicate confines the matching
element to a given list is bounded by that list's length. -/
theorem countP_le_of_nodup {α : Type*} {p : α → Bool} {l t : List α}
    (hnd : l.Nodup) (h : ∀ a ∈ l, p a = true → a ∈ t) : l.countP p ≤ t.length := by
  rw [List.countP_eq_length_filter]
  exact ((hnd.filter p).subperm fun a ha ↦
    h a (List.mem_filter.mp ha).1 (List.mem_filter.mp ha).2).length_le

/-- Bounding a sum over a duplicate-free list when the function vanishes
everywhere except possibly at `a₀`. The shape of every "only one group touches
this name" argument. -/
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
one. The shape of every "the rotation matches at one position only"
argument. -/
theorem sum_ite_le_one {n : ℕ} (b : Fin n → Bool)
    (h : ∀ i j, b i = true → b j = true → i = j) :
    (∑ i : Fin n, if b i then 1 else 0) ≤ 1 := by
  rw [Finset.sum_boole, Nat.cast_id]
  exact Finset.card_le_one.mpr fun i hi j hj ↦
    h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end Hardness

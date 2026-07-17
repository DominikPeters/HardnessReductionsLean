import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import HardnessReductions.Graph.VertexCover
import HardnessReductions.Numbers.SubsetSum

/-!
# Vertex Cover → Subset Sum

The classic base-`4` construction (Karp): reserve one base-`4` digit position
per edge (via an enumeration `eE : ↥G.edgeSet ≃ Fin m`), plus a high digit at
position `m`. The number of a vertex `v` is `4 ^ m` plus `4 ^ (eE e)` for each
edge `e` incident to `v`; the number of an edge item `e` is `4 ^ (eE e)`. The
target is `k * 4 ^ m + ∑ j, 2 * 4 ^ j`.

Each edge has at most two endpoints, so every edge digit of any selection is
at most `3` and no carries occur (`sum_digit_mul_pow_four_lt`,
`digit_eq_of_sum_digit_mul_pow_four_eq`). A selection hits the target iff it
consists of exactly `k` vertices meeting every edge, padded by the edges with
exactly one selected endpoint: edge items can raise a covered digit from `1`
to `2`, but cannot rescue an uncovered digit `0`.

The construction needs `k ≤ |V|` (a small cover must be inflated to exactly
`k` vertices); instances with `k ≥ |V|` are trivial yes-instances of VERTEX
COVER and are sent to the trivial yes-instance `⟨[], 0⟩` of SUBSET SUM.
-/

namespace Hardness

open SimpleGraph

/-! ### Base-4 digit arithmetic -/

/-- Shifting a digit sum up by one position multiplies its value by `4`. -/
theorem sum_mul_pow_four_succ {n : ℕ} (g : Fin n → ℕ) :
    ∑ j : Fin n, g j * 4 ^ ((j : ℕ) + 1) = 4 * ∑ j : Fin n, g j * 4 ^ (j : ℕ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ]
  ring

/-- Base-4 digit bound: a number all of whose `m` digits are at most `3` is
less than `4 ^ m`, so distinct digit strings cannot interfere by carrying. -/
theorem sum_digit_mul_pow_four_lt :
    ∀ {m : ℕ} (d : Fin m → ℕ), (∀ j, d j ≤ 3) → ∑ j, d j * 4 ^ (j : ℕ) < 4 ^ m
  | 0, _, _ => by simp
  | n + 1, d, hd => by
    have htail : ∑ j : Fin n, d j.succ * 4 ^ (j : ℕ) < 4 ^ n :=
      sum_digit_mul_pow_four_lt (fun j ↦ d j.succ) fun j ↦ hd j.succ
    have h0 := hd 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [sum_mul_pow_four_succ, pow_succ]
    omega

/-- Uniqueness of Euclidean division: two decompositions `a * B + r` with
remainders below `B` are equal componentwise. -/
theorem eq_of_mul_add_eq_mul_add {B a a' r r' : ℕ} (hr : r < B) (hr' : r' < B)
    (h : a * B + r = a' * B + r') : a = a' ∧ r = r' := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hdiv : ∀ (c : ℕ) {s : ℕ}, s < B → (c * B + s) / B = c := by
    intro c s hs
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hs, Nat.add_zero]
  have ha : a = a' := by rw [← hdiv a hr, ← hdiv a' hr', h]
  subst ha
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- Base-4 digit uniqueness: two digit strings with all digits at most `3`
representing the same number are equal. Peel the lowest digit off with
`Fin.sum_univ_succ` and recurse. -/
theorem digit_eq_of_sum_digit_mul_pow_four_eq :
    ∀ {m : ℕ} (d d' : Fin m → ℕ), (∀ j, d j ≤ 3) → (∀ j, d' j ≤ 3) →
      ∑ j, d j * 4 ^ (j : ℕ) = ∑ j, d' j * 4 ^ (j : ℕ) → ∀ j, d j = d' j
  | 0, _, _, _, _, _ => fun j ↦ j.elim0
  | n + 1, d, d', hd, hd', h => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at h
    rw [sum_mul_pow_four_succ, sum_mul_pow_four_succ] at h
    have h0 := hd 0
    have h0' := hd' 0
    have hhead : d 0 = d' 0 := by omega
    have htailsum : ∑ j : Fin n, d j.succ * 4 ^ (j : ℕ)
        = ∑ j : Fin n, d' j.succ * 4 ^ (j : ℕ) := by omega
    have htail := digit_eq_of_sum_digit_mul_pow_four_eq (fun j ↦ d j.succ)
      (fun j ↦ d' j.succ) (fun j ↦ hd j.succ) (fun j ↦ hd' j.succ) htailsum
    intro j
    exact Fin.cases hhead (fun i ↦ htail i) j

/-! ### Transport of subset-sum solvability across reindexings -/

/-- Subset-sum solvability transports along an equivalence of index types. -/
theorem exists_finsetSum_eq_iff_map {α β : Type} (e : α ≃ β) (f : α → ℕ) (t : ℕ) :
    (∃ s : Finset α, ∑ a ∈ s, f a = t) ↔ ∃ s : Finset β, ∑ b ∈ s, f (e.symm b) = t := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map e.toEmbedding, ?_⟩
    rw [Finset.sum_map, ← hs]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg f (e.symm_apply_apply a)
  · rintro ⟨s, hs⟩
    refine ⟨s.map e.symm.toEmbedding, ?_⟩
    rw [Finset.sum_map]
    exact hs

/-- Selecting positions of the list `List.ofFn g` is the same as selecting
indices of `g`: the passage from an indexed family of numbers to its explicit
listing preserves the subset sums. -/
theorem exists_subsetSum_ofFn_iff {n : ℕ} (g : Fin n → ℕ) (t : ℕ) :
    (∃ s : Finset (Fin (List.ofFn g).length), ∑ i ∈ s, (List.ofFn g)[i.1] = t) ↔
      ∃ s : Finset (Fin n), ∑ i ∈ s, g i = t := by
  have hlen : (List.ofFn g).length = n := List.length_ofFn
  have hget : ∀ i : Fin (List.ofFn g).length, (List.ofFn g)[i.1] = g (finCongr hlen i) :=
    fun i ↦ by rw [List.getElem_ofFn]; rfl
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map (finCongr hlen).toEmbedding, ?_⟩
    rw [Finset.sum_map, ← hs]
    exact Finset.sum_congr rfl fun i _ ↦ (hget i).symm
  · rintro ⟨s, hs⟩
    refine ⟨s.map (finCongr hlen).symm.toEmbedding, ?_⟩
    rw [Finset.sum_map, ← hs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hget ((finCongr hlen).symm.toEmbedding i)]
    exact congrArg g ((finCongr hlen).apply_symm_apply i)

/-! ### Endpoint counting -/

/-- At most two elements of a finset belong to any given unordered pair: the
per-edge digits of the construction never exceed `2 + 1 = 3`. -/
theorem card_filter_mem_sym2_le_two {V : Type} [DecidableEq V] (t : Finset V) (z : Sym2 V) :
    (t.filter (· ∈ z)).card ≤ 2 := by
  induction z with
  | _ a b =>
    have hsub : t.filter (· ∈ s(a, b)) ⊆ {a, b} := fun v hv ↦ by
      rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hv).2 with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

section Construction

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- A vertex cover contains at least one endpoint of every edge. -/
theorem one_le_card_filter_mem_of_isVertexCover {s : Finset V} (hs : G.IsVertexCover ↑s)
    (z : Sym2 V) : z ∈ G.edgeSet → 1 ≤ (s.filter (· ∈ z)).card := by
  induction z with
  | _ a b =>
    intro hz
    rcases hs (G.mem_edgeSet.mp hz) with h | h
    · exact Finset.one_le_card.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h, Sym2.mem_mk_left a b⟩⟩
    · exact Finset.one_le_card.mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h, Sym2.mem_mk_right a b⟩⟩

/-- The base-4 digit contributed by a selection `S` of vertex and edge items at
the digit position of the edge `e`: the number of selected endpoints of `e`,
plus one if the edge item `e` is itself selected. -/
def vcssEdgeDigit (S : Finset (V ⊕ ↥G.edgeSet)) (e : ↥G.edgeSet) : ℕ :=
  (S.toLeft.filter (· ∈ (e : Sym2 V))).card + if e ∈ S.toRight then 1 else 0

/-- No edge digit of any selection exceeds `3`: no carries ever occur. -/
theorem vcssEdgeDigit_le_three (S : Finset (V ⊕ ↥G.edgeSet)) (e : ↥G.edgeSet) :
    vcssEdgeDigit G S e ≤ 3 := by
  have h2 := card_filter_mem_sym2_le_two S.toLeft (e : Sym2 V)
  unfold vcssEdgeDigit
  split <;> omega

/-- An edge whose digit is `2` has a selected endpoint: the edge item alone
contributes at most `1`. -/
theorem one_le_card_filter_of_vcssEdgeDigit_eq_two {S : Finset (V ⊕ ↥G.edgeSet)}
    {e : ↥G.edgeSet} (h : vcssEdgeDigit G S e = 2) :
    1 ≤ (S.toLeft.filter (· ∈ (e : Sym2 V))).card := by
  unfold vcssEdgeDigit at h
  split at h <;> omega

/-- The digits of a disjoint-sum selection, computed componentwise. -/
theorem vcssEdgeDigit_disjSum (s : Finset V) (t : Finset ↥G.edgeSet) (e : ↥G.edgeSet) :
    vcssEdgeDigit G (s.disjSum t) e =
      (s.filter (· ∈ (e : Sym2 V))).card + if e ∈ t then 1 else 0 := by
  simp only [vcssEdgeDigit, Finset.toLeft_disjSum, Finset.toRight_disjSum]

variable [Fintype V] [DecidableRel G.Adj] {m : ℕ} (eE : ↥G.edgeSet ≃ Fin m)

/-- The item weights of the produced SUBSET SUM instance, in base `4` with one
digit position per edge (as enumerated by `eE`) and a high digit at position
`m`: a vertex `v` weighs `4 ^ m` plus `4 ^ (eE e)` for every edge `e` incident
to `v`; an edge item `e` weighs `4 ^ (eE e)`. -/
def vcssNum : V ⊕ ↥G.edgeSet → ℕ
  | Sum.inl v => 4 ^ m + ∑ e : ↥G.edgeSet, if v ∈ (e : Sym2 V) then 4 ^ ((eE e : ℕ)) else 0
  | Sum.inr e => 4 ^ ((eE e : ℕ))

/-- Unfolding `vcssNum` on vertex items. -/
theorem vcssNum_inl (v : V) :
    vcssNum G eE (Sum.inl v)
      = 4 ^ m + ∑ e : ↥G.edgeSet, if v ∈ (e : Sym2 V) then 4 ^ ((eE e : ℕ)) else 0 :=
  rfl

/-- Unfolding `vcssNum` on edge items. -/
theorem vcssNum_inr (e : ↥G.edgeSet) : vcssNum G eE (Sum.inr e) = 4 ^ ((eE e : ℕ)) :=
  rfl

/-- The target value of the produced SUBSET SUM instance: `k` in the high
digit and a `2` in each of the `m` edge digits. -/
def vcssTarget (m k : ℕ) : ℕ :=
  k * 4 ^ m + ∑ j : Fin m, 2 * 4 ^ (j : ℕ)

/-- The base-4 expansion of the weight of an arbitrary selection: the number
of selected vertices in the high digit, and `vcssEdgeDigit` in each edge
digit. This single double-counting identity drives both directions of the
reduction. -/
theorem sum_vcssNum (S : Finset (V ⊕ ↥G.edgeSet)) :
    ∑ a ∈ S, vcssNum G eE a =
      S.toLeft.card * 4 ^ m
        + ∑ j : Fin m, vcssEdgeDigit G S (eE.symm j) * 4 ^ (j : ℕ) := by
  have hV : ∑ v ∈ S.toLeft, vcssNum G eE (Sum.inl v)
      = S.toLeft.card * 4 ^ m
        + ∑ e : ↥G.edgeSet, (S.toLeft.filter (· ∈ (e : Sym2 V))).card * 4 ^ ((eE e : ℕ)) := by
    simp only [vcssNum_inl]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
  have hE : ∑ e ∈ S.toRight, vcssNum G eE (Sum.inr e)
      = ∑ e : ↥G.edgeSet, (if e ∈ S.toRight then 1 else 0) * 4 ^ ((eE e : ℕ)) := by
    simp only [vcssNum_inr]
    rw [← Finset.sum_ite_mem_eq]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, hV, hE, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Fintype.sum_equiv eE _ _ fun e ↦ ?_
  rw [Equiv.symm_apply_apply]
  exact (add_mul _ _ _).symm

/-- The canonical selection witnessing the forward direction: the cover
vertices, together with the edge items of the edges having exactly one
endpoint in the cover. -/
def vcssSelection (s : Finset V) : Finset (V ⊕ ↥G.edgeSet) :=
  s.disjSum (Finset.univ.filter fun e : ↥G.edgeSet ↦ (s.filter (· ∈ (e : Sym2 V))).card = 1)

/-- The vertex part of the canonical selection is the cover itself. -/
theorem toLeft_vcssSelection (s : Finset V) : (vcssSelection G s).toLeft = s := by
  unfold vcssSelection
  exact Finset.toLeft_disjSum

/-- For a vertex cover `s`, every edge digit of the canonical selection is
exactly `2`: covered edges contribute their `1` or `2` selected endpoints, and
the singly-covered ones are padded by their edge item. -/
theorem vcssEdgeDigit_vcssSelection {s : Finset V} (hs : G.IsVertexCover ↑s)
    (e : ↥G.edgeSet) : vcssEdgeDigit G (vcssSelection G s) e = 2 := by
  unfold vcssSelection
  rw [vcssEdgeDigit_disjSum]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : 1 ≤ (s.filter (· ∈ (e : Sym2 V))).card :=
    one_le_card_filter_mem_of_isVertexCover G hs (e : Sym2 V) e.property
  have h2 : (s.filter (· ∈ (e : Sym2 V))).card ≤ 2 :=
    card_filter_mem_sym2_le_two s (e : Sym2 V)
  split <;> omega

/-- Forward direction: a vertex cover of size at most `k ≤ |V|` yields a
selection of weights summing to the target (inflate the cover to exactly `k`
vertices first, then take its canonical selection). -/
theorem exists_sum_vcssNum_eq_target_of_vertexCover {k : ℕ} (hk : k ≤ Fintype.card V)
    (h : ∃ s : Finset V, G.IsVertexCover ↑s ∧ s.card ≤ k) :
    ∃ S : Finset (V ⊕ ↥G.edgeSet), ∑ a ∈ S, vcssNum G eE a = vcssTarget m k := by
  obtain ⟨s, hs, hcard⟩ := h
  obtain ⟨s', hss', hcard'⟩ := Finset.exists_superset_card_eq hcard hk
  have hs' : G.IsVertexCover ↑s' := hs.subset (Finset.coe_subset.mpr hss')
  refine ⟨vcssSelection G s', ?_⟩
  rw [sum_vcssNum, toLeft_vcssSelection]
  have hsum : ∑ j : Fin m, vcssEdgeDigit G (vcssSelection G s') (eE.symm j) * 4 ^ (j : ℕ)
      = ∑ j : Fin m, 2 * 4 ^ (j : ℕ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [vcssEdgeDigit_vcssSelection G hs']
  rw [hsum, hcard']
  rfl

/-- Backward direction: a selection of weights summing to the target consists
of exactly `k` vertices (compare the carry-free high digits) whose vertex part
covers every edge (every edge digit is `2`, of which the edge item accounts
for at most `1`). -/
theorem exists_vertexCover_of_sum_vcssNum_eq_target {k : ℕ}
    (h : ∃ S : Finset (V ⊕ ↥G.edgeSet), ∑ a ∈ S, vcssNum G eE a = vcssTarget m k) :
    ∃ s : Finset V, G.IsVertexCover ↑s ∧ s.card ≤ k := by
  obtain ⟨S, hS⟩ := h
  rw [sum_vcssNum] at hS
  have hS' : S.toLeft.card * 4 ^ m
      + ∑ j : Fin m, vcssEdgeDigit G S (eE.symm j) * 4 ^ (j : ℕ)
      = k * 4 ^ m + ∑ j : Fin m, 2 * 4 ^ (j : ℕ) := hS
  have hd3 : ∀ j : Fin m, vcssEdgeDigit G S (eE.symm j) ≤ 3 :=
    fun j ↦ vcssEdgeDigit_le_three G S (eE.symm j)
  have hlt : ∑ j : Fin m, vcssEdgeDigit G S (eE.symm j) * 4 ^ (j : ℕ) < 4 ^ m :=
    sum_digit_mul_pow_four_lt _ hd3
  have hlt2 : ∑ j : Fin m, 2 * 4 ^ (j : ℕ) < 4 ^ m :=
    sum_digit_mul_pow_four_lt (fun _ ↦ 2) fun _ ↦ Nat.le_succ 2
  obtain ⟨hcard, hsum⟩ := eq_of_mul_add_eq_mul_add hlt hlt2 hS'
  have hdig : ∀ j : Fin m, vcssEdgeDigit G S (eE.symm j) = 2 :=
    digit_eq_of_sum_digit_mul_pow_four_eq _ _ hd3 (fun _ ↦ Nat.le_succ 2) hsum
  refine ⟨S.toLeft, ?_, le_of_eq hcard⟩
  intro v w hadj
  have hmem : s(v, w) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
  have h2 : vcssEdgeDigit G S (⟨s(v, w), hmem⟩ : ↥G.edgeSet) = 2 := by
    have hj := hdig (eE ⟨s(v, w), hmem⟩)
    rwa [Equiv.symm_apply_apply] at hj
  obtain ⟨u, hu⟩ :=
    Finset.one_le_card.mp (one_le_card_filter_of_vcssEdgeDigit_eq_two G h2)
  rw [Finset.mem_filter] at hu
  rcases Sym2.mem_iff.mp hu.2 with rfl | rfl
  · exact Or.inl (Finset.mem_coe.mpr hu.1)
  · exact Or.inr (Finset.mem_coe.mpr hu.1)

/-- The mathematical content of the reduction, valid case `k ≤ |V|`: the graph
has a vertex cover of size at most `k` iff some selection of the constructed
weights sums to the constructed target. -/
theorem exists_vertexCover_iff_exists_sum_vcssNum {k : ℕ} (hk : k ≤ Fintype.card V) :
    (∃ s : Finset V, G.IsVertexCover ↑s ∧ s.card ≤ k) ↔
      ∃ S : Finset (V ⊕ ↥G.edgeSet), ∑ a ∈ S, vcssNum G eE a = vcssTarget m k :=
  ⟨exists_sum_vcssNum_eq_target_of_vertexCover G eE hk,
    exists_vertexCover_of_sum_vcssNum_eq_target G eE⟩

end Construction

/-! ### The reduction -/

/-- The SUBSET SUM instance produced from a graph-threshold instance (valid
case `k ≤ |V|`): the weights of all vertex and edge items, listed in the order
of `Fintype.equivFin`, with target `k * 4 ^ m + ∑ j, 2 * 4 ^ j`. Noncomputable
because enumerating an abstract `Fintype` requires choice; the eventual `Code`
certificate will operate on concretely encoded instances instead. -/
noncomputable def vertexCoverSubsetSumInstance (x : GraphThresholdInstance) :
    SubsetSumInstance where
  nums := List.ofFn fun i : Fin (Fintype.card (x.V ⊕ ↥x.G.edgeSet)) ↦
    vcssNum x.G (Fintype.equivFin ↥x.G.edgeSet)
      ((Fintype.equivFin (x.V ⊕ ↥x.G.edgeSet)).symm i)
  target := vcssTarget (Fintype.card ↥x.G.edgeSet) x.k

/-- Correctness of the main construction for valid thresholds `k ≤ |V|`:
transport `exists_vertexCover_iff_exists_sum_vcssNum` along the enumeration of
the items and the listing of their weights. -/
theorem vertexCover_iff_subsetSum_of_le_card {x : GraphThresholdInstance}
    (hk : x.k ≤ Fintype.card x.V) :
    VERTEX_COVER x ↔ SUBSET_SUM (vertexCoverSubsetSumInstance x) :=
  (exists_vertexCover_iff_exists_sum_vcssNum x.G (Fintype.equivFin ↥x.G.edgeSet) hk).trans
    ((exists_finsetSum_eq_iff_map (Fintype.equivFin (x.V ⊕ ↥x.G.edgeSet))
        (vcssNum x.G (Fintype.equivFin ↥x.G.edgeSet)) _).trans
      (exists_subsetSum_ofFn_iff _ _).symm)

/-- VERTEX COVER reduces to SUBSET SUM by the base-4 digit construction. For
thresholds `k ≥ |V|` (trivial yes-instances, where inflating a cover to
exactly `k` vertices is impossible) the map outputs the trivial yes-instance
`⟨[], 0⟩` instead. -/
noncomputable def vertexCoverToSubsetSum : VERTEX_COVER ⟶ᵣ SUBSET_SUM where
  map x :=
    if Fintype.card x.V ≤ x.k then { nums := [], target := 0 }
    else vertexCoverSubsetSumInstance x
  correct x := by
    by_cases h : Fintype.card x.V ≤ x.k
    · rw [if_pos h]
      constructor
      · intro _
        exact ⟨∅, Finset.sum_empty⟩
      · intro _
        refine ⟨Finset.univ, fun v w _ ↦ Or.inl (Finset.mem_coe.mpr (Finset.mem_univ v)), ?_⟩
        rw [Finset.card_univ]
        exact h
    · rw [if_neg h]
      exact vertexCover_iff_subsetSum_of_le_card (by omega)

end Hardness

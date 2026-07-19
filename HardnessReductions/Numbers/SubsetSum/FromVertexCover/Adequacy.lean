import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Encoding
import HardnessReductions.Numbers.Encoding
import HardnessReductions.Numbers.SubsetSum.FromVertexCover
import HardnessReductions.Numbers.SubsetSum.FromVertexCover.Code

/-!
# Vertex Cover → Subset Sum, certified

Correctness of `vcToSubsetSumCode` on concrete instances, and the bridged
reduction. Polynomial cost and output-size bounds come from the generic
theorem (`CertifiedReduction.cost_size_le`) — including for the exponentially
large weights, whose *bit lengths* are linear in the number of edges.

A concrete input can contain **duplicate** edges, so there is no bijection
between the digit positions of the concrete construction and `edgeSet`, and
the abstract `exists_vertexCover_iff_exists_sum_vcssNum` cannot be
transported. As for DOMINATING SET, we redo the combinatorics directly — here
with one digit position per *occurrence* in the sanitized edge list. Nothing
breaks: a duplicated edge simply gets two digit positions and two edge items,
each behaving exactly like the original. The base-4 digit arithmetic
(`sum_digit_mul_pow_four_lt`, `digit_eq_of_sum_digit_mul_pow_four_eq`) is
stated over abstract digit families and is reused verbatim from
`FromVertexCover.lean`.

The combinatorial content is proved over unbundled data: a vertex count `n`
and a list `E` of index pairs with endpoints in range. The decoded-graph glue
is then a single application of `isVertexCover_iff_goodEdges`.
-/

namespace Hardness
namespace Cert

open VcToSubsetSumCode

namespace VcToSubsetSumCode

/-! ## The construction over unbundled data -/

section Construction

variable (n : ℕ) (E : List (ℕ × ℕ))

/-- A set of positions meets every edge of the list: the concrete face of
`IsVertexCover`, in exactly the shape delivered by
`isVertexCover_iff_goodEdges`. -/
def Meets (c : Finset (Fin n)) : Prop :=
  ∀ q ∈ E, ∀ (h1 : q.1 < n) (h2 : q.2 < n),
    (⟨q.1, h1⟩ : Fin n) ∈ c ∨ (⟨q.2, h2⟩ : Fin n) ∈ c

/-- The weight of the vertex item at position `v`: the high place value `4 ^ m`
plus the place values of the incident edge occurrences. -/
def vertexWeight (v : ℕ) : ℕ :=
  4 ^ E.length
    + ∑ j : Fin E.length, if edgeTouchTest.eval (v, E[(j : ℕ)]) = true then 4 ^ (j : ℕ) else 0

/-- The weights of the produced instance, as a family indexed by the items:
one per vertex position, one per edge occurrence. -/
def itemWeight : Fin n ⊕ Fin E.length → ℕ
  | .inl v => vertexWeight E (v : ℕ)
  | .inr j => 4 ^ (j : ℕ)

/-- The target: `k` in the high digit and a `2` in every edge digit. -/
def targetWeight (k : ℕ) : ℕ := k * 4 ^ E.length + ∑ j : Fin E.length, 2 * 4 ^ (j : ℕ)

/-- The base-4 digit contributed by a selection at the digit position of the
edge occurrence `j`: its number of selected endpoints, plus one if the edge
item itself is selected. -/
def edgeDigit (S : Finset (Fin n ⊕ Fin E.length)) (j : Fin E.length) : ℕ :=
  (S.toLeft.filter fun v : Fin n ↦ edgeTouchTest.eval ((v : ℕ), E[(j : ℕ)]) = true).card
    + if j ∈ S.toRight then 1 else 0

/-- At most two positions touch a given edge — the reason no edge digit ever
reaches `4` and no carry occurs. -/
theorem card_filter_touch_le_two (c : Finset (Fin n)) (q : ℕ × ℕ) (h1 : q.1 < n) (h2 : q.2 < n) :
    (c.filter fun v : Fin n ↦ edgeTouchTest.eval ((v : ℕ), q) = true).card ≤ 2 := by
  have hsub : (c.filter fun v : Fin n ↦ edgeTouchTest.eval ((v : ℕ), q) = true)
      ⊆ {(⟨q.1, h1⟩ : Fin n), ⟨q.2, h2⟩} := by
    intro v hv
    rcases (edgeTouchTest_eval_true (v : ℕ) q).mp (Finset.mem_filter.mp hv).2 with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h.symm))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h.symm)))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- No edge digit of any selection exceeds `3`: the base-4 digits never carry. -/
theorem edgeDigit_le_three (hE : ∀ q ∈ E, q.1 < n ∧ q.2 < n)
    (S : Finset (Fin n ⊕ Fin E.length)) (j : Fin E.length) : edgeDigit n E S j ≤ 3 := by
  obtain ⟨h1, h2⟩ := hE E[(j : ℕ)] (List.getElem_mem j.isLt)
  have h := card_filter_touch_le_two n S.toLeft E[(j : ℕ)] h1 h2
  unfold edgeDigit
  split <;> omega

/-- A meeting set has a selected endpoint on every edge occurrence. -/
theorem one_le_card_filter_of_meets {c : Finset (Fin n)} (hc : Meets n E c) (j : Fin E.length)
    (h1 : E[(j : ℕ)].1 < n) (h2 : E[(j : ℕ)].2 < n) :
    1 ≤ (c.filter fun v : Fin n ↦ edgeTouchTest.eval ((v : ℕ), E[(j : ℕ)]) = true).card := by
  refine Finset.one_le_card.mpr ?_
  rcases hc E[(j : ℕ)] (List.getElem_mem j.isLt) h1 h2 with h | h
  · exact ⟨⟨E[(j : ℕ)].1, h1⟩,
      Finset.mem_filter.mpr ⟨h, (edgeTouchTest_eval_true _ _).mpr (Or.inl rfl)⟩⟩
  · exact ⟨⟨E[(j : ℕ)].2, h2⟩,
      Finset.mem_filter.mpr ⟨h, (edgeTouchTest_eval_true _ _).mpr (Or.inr rfl)⟩⟩

/-- Conversely, a set with a selected endpoint on every occurrence meets every
edge. -/
theorem meets_of_one_le_card_filter {c : Finset (Fin n)}
    (h : ∀ j : Fin E.length,
      1 ≤ (c.filter fun v : Fin n ↦ edgeTouchTest.eval ((v : ℕ), E[(j : ℕ)]) = true).card) :
    Meets n E c := by
  intro q hq h1 h2
  obtain ⟨e, helt, heq⟩ := List.getElem_of_mem hq
  obtain ⟨v, hv⟩ := Finset.one_le_card.mp (h ⟨e, helt⟩)
  rw [Finset.mem_filter] at hv
  have htouch := (edgeTouchTest_eval_true (v : ℕ) E[e]).mp hv.2
  rw [heq] at htouch
  rcases htouch with hh | hh
  · have hveq : v = (⟨q.1, h1⟩ : Fin n) := Fin.ext hh.symm
    exact Or.inl (hveq ▸ hv.1)
  · have hveq : v = (⟨q.2, h2⟩ : Fin n) := Fin.ext hh.symm
    exact Or.inr (hveq ▸ hv.1)

/-- The base-4 expansion of the weight of an arbitrary selection: the number of
selected vertices in the high digit, and `edgeDigit` in each edge digit. This
double-counting identity drives both directions of the reduction. -/
theorem sum_itemWeight (S : Finset (Fin n ⊕ Fin E.length)) :
    ∑ a ∈ S, itemWeight n E a =
      S.toLeft.card * 4 ^ E.length + ∑ j : Fin E.length, edgeDigit n E S j * 4 ^ (j : ℕ) := by
  have hV : ∑ v ∈ S.toLeft, itemWeight n E (Sum.inl v)
      = S.toLeft.card * 4 ^ E.length
        + ∑ j : Fin E.length,
            (S.toLeft.filter fun v : Fin n ↦ edgeTouchTest.eval ((v : ℕ), E[(j : ℕ)]) = true).card
              * 4 ^ (j : ℕ) := by
    simp only [itemWeight, vertexWeight]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
  have hR : ∑ j : Fin E.length, (if j ∈ S.toRight then 1 else 0) * 4 ^ (j : ℕ)
      = ∑ j ∈ S.toRight, itemWeight n E (Sum.inr j) := by
    calc ∑ j : Fin E.length, (if j ∈ S.toRight then 1 else 0) * 4 ^ (j : ℕ)
        = ∑ j : Fin E.length, if j ∈ S.toRight then 4 ^ (j : ℕ) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [ite_mul, one_mul, zero_mul]
      _ = ∑ j ∈ S.toRight, itemWeight n E (Sum.inr j) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
          rfl
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, hV, ← hR, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  simp only [edgeDigit]
  exact Finset.sum_congr rfl fun j _ ↦ (add_mul _ _ _).symm

/-- The canonical selection witnessing the forward direction: the cover
positions, together with the edge items of the occurrences having exactly one
selected endpoint. -/
def canonicalSelection (c : Finset (Fin n)) : Finset (Fin n ⊕ Fin E.length) :=
  c.disjSum (Finset.univ.filter fun j : Fin E.length ↦
    (c.filter fun v : Fin n ↦ edgeTouchTest.eval ((v : ℕ), E[(j : ℕ)]) = true).card = 1)

/-- For a meeting set, every edge digit of the canonical selection is exactly
`2`: an occurrence contributes its one or two selected endpoints, and the
singly-covered ones are padded by their edge item. -/
theorem edgeDigit_canonicalSelection (hE : ∀ q ∈ E, q.1 < n ∧ q.2 < n) {c : Finset (Fin n)}
    (hc : Meets n E c) (j : Fin E.length) :
    edgeDigit n E (canonicalSelection n E c) j = 2 := by
  obtain ⟨h1, h2⟩ := hE E[(j : ℕ)] (List.getElem_mem j.isLt)
  have hlow := one_le_card_filter_of_meets n E hc j h1 h2
  have hhigh := card_filter_touch_le_two n c E[(j : ℕ)] h1 h2
  unfold edgeDigit canonicalSelection
  rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split <;> omega

/-- **Forward**: a meeting set of size at most `k ≤ n` yields a selection of
weights summing to the target — inflate it to exactly `k` positions, then take
its canonical selection. -/
theorem exists_sum_eq_targetWeight_of_meets (hE : ∀ q ∈ E, q.1 < n ∧ q.2 < n) {k : ℕ}
    (hk : k ≤ n) (h : ∃ c : Finset (Fin n), Meets n E c ∧ c.card ≤ k) :
    ∃ S : Finset (Fin n ⊕ Fin E.length), ∑ a ∈ S, itemWeight n E a = targetWeight E k := by
  obtain ⟨c, hc, hcard⟩ := h
  obtain ⟨c', hcc', hcard'⟩ :=
    Finset.exists_superset_card_eq hcard (by rw [Fintype.card_fin]; exact hk)
  have hc' : Meets n E c' := fun q hq h1 h2 ↦ (hc q hq h1 h2).imp (hcc' ·) (hcc' ·)
  refine ⟨canonicalSelection n E c', ?_⟩
  have htoLeft : (canonicalSelection n E c').toLeft = c' := Finset.toLeft_disjSum
  have hsum : ∑ j : Fin E.length, edgeDigit n E (canonicalSelection n E c') j * 4 ^ (j : ℕ)
      = ∑ j : Fin E.length, 2 * 4 ^ (j : ℕ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [edgeDigit_canonicalSelection n E hE hc' j]
  rw [sum_itemWeight, htoLeft, hcard', hsum]
  rfl

/-- **Backward**: a selection summing to the target consists of exactly `k`
positions (compare the carry-free high digits) meeting every occurrence (every
edge digit is `2`, of which the edge item accounts for at most `1`). -/
theorem exists_meets_of_sum_eq_targetWeight (hE : ∀ q ∈ E, q.1 < n ∧ q.2 < n) {k : ℕ}
    (h : ∃ S : Finset (Fin n ⊕ Fin E.length), ∑ a ∈ S, itemWeight n E a = targetWeight E k) :
    ∃ c : Finset (Fin n), Meets n E c ∧ c.card ≤ k := by
  obtain ⟨S, hS⟩ := h
  rw [sum_itemWeight] at hS
  have hS' : S.toLeft.card * 4 ^ E.length
      + ∑ j : Fin E.length, edgeDigit n E S j * 4 ^ (j : ℕ)
      = k * 4 ^ E.length + ∑ j : Fin E.length, 2 * 4 ^ (j : ℕ) := hS
  have hd3 : ∀ j : Fin E.length, edgeDigit n E S j ≤ 3 := edgeDigit_le_three n E hE S
  have hlt := sum_digit_mul_pow_four_lt _ hd3
  have hlt2 := sum_digit_mul_pow_four_lt (fun _ : Fin E.length ↦ 2) fun _ ↦ Nat.le_succ 2
  obtain ⟨hcard, hsum⟩ := eq_of_mul_add_eq_mul_add hlt hlt2 hS'
  have hdig : ∀ j : Fin E.length, edgeDigit n E S j = 2 :=
    digit_eq_of_sum_digit_mul_pow_four_eq _ _ hd3 (fun _ ↦ Nat.le_succ 2) hsum
  refine ⟨S.toLeft, meets_of_one_le_card_filter n E fun j ↦ ?_, le_of_eq hcard⟩
  have h2 := hdig j
  unfold edgeDigit at h2
  split at h2 <;> omega

/-- The mathematical content of the reduction, over unbundled data: for a
threshold `k ≤ n`, the positions can meet every edge of `E` within budget `k`
iff some selection of the constructed weights hits the constructed target. -/
theorem exists_meets_iff_exists_sum (hE : ∀ q ∈ E, q.1 < n ∧ q.2 < n) {k : ℕ} (hk : k ≤ n) :
    (∃ c : Finset (Fin n), Meets n E c ∧ c.card ≤ k) ↔
      ∃ S : Finset (Fin n ⊕ Fin E.length), ∑ a ∈ S, itemWeight n E a = targetWeight E k :=
  ⟨exists_sum_eq_targetWeight_of_meets n E hE hk, exists_meets_of_sum_eq_targetWeight n E hE⟩

end Construction

/-! ## What the program computes -/

/-- The placed edges are the sanitized edges tagged with their place values. -/
theorem placedEdges_eval (x : GraphTy.denote) :
    placedEdges.eval x = (goodEdges.eval x).zipIdx.map fun p ↦ (p.1, 4 ^ p.2) :=
  powEnum_eval 4 (goodEdges.eval x)

/-- The vertex weights are `vertexWeight`, one per position. -/
theorem vertexNums_eval (x : GraphTy.denote) :
    vertexNums.eval x = (List.range x.1.length).map (vertexWeight (goodEdges.eval x)) := by
  have h : vertexNums.eval x =
      (positions.eval x).map fun v ↦
        4 ^ (goodEdges.eval x).length
          + ((placedEdges.eval x).map fun e ↦
              if edgeTouchTest.eval (v, e.1) = true then e.2 else 0).sum := rfl
  rw [h, positions_eval]
  refine List.map_congr_left fun v _ ↦ ?_
  rw [placedEdges_eval, List.map_map]
  simp only [vertexWeight]
  congr 1
  exact sum_map_zipIdx (goodEdges.eval x)
    (fun q j ↦ if edgeTouchTest.eval (v, q) = true then 4 ^ j else 0)

/-- The edge weights are the place values themselves. -/
theorem edgeNums_eval (x : GraphTy.denote) :
    edgeNums.eval x = (goodEdges.eval x).zipIdx.map fun p ↦ 4 ^ p.2 := by
  have h : edgeNums.eval x = (placedEdges.eval x).map Prod.snd := rfl
  rw [h, placedEdges_eval, List.map_map]
  rfl

/-- The target is `targetWeight`. -/
theorem outTarget_eval (x : GraphTy.denote) :
    outTarget.eval x = targetWeight (goodEdges.eval x) x.2.2 := by
  have h : outTarget.eval x =
      x.2.2 * 4 ^ (goodEdges.eval x).length
        + ((placedEdges.eval x).map fun e ↦ 2 * e.2).sum := rfl
  rw [h, placedEdges_eval, List.map_map]
  simp only [targetWeight]
  congr 1
  exact sum_map_zipIdx (goodEdges.eval x) (fun _ j ↦ 2 * 4 ^ j)

/-- The produced weight list: the vertex weights, then the place values. -/
theorem outNums_eval (x : GraphTy.denote) :
    outNums.eval x = (List.range x.1.length).map (vertexWeight (goodEdges.eval x))
      ++ (goodEdges.eval x).zipIdx.map fun p ↦ 4 ^ p.2 := by
  change vertexNums.eval x ++ edgeNums.eval x = _
  rw [vertexNums_eval, edgeNums_eval]

/-- The produced instance has one item per vertex position and one per edge
occurrence. -/
theorem outNums_length (x : GraphTy.denote) :
    (outNums.eval x).length = x.1.length + (goodEdges.eval x).length := by
  rw [outNums_eval]
  simp

/-- The items of the produced instance: vertex positions, then edge
occurrences. -/
def itemEquiv (x : GraphTy.denote) :
    Fin x.1.length ⊕ Fin (goodEdges.eval x).length ≃ Fin (outNums.eval x).length :=
  finSumFinEquiv.trans (finCongr (outNums_length x).symm)

@[simp] theorem itemEquiv_val_inl (x : GraphTy.denote) (v : Fin x.1.length) :
    ((itemEquiv x (Sum.inl v)) : ℕ) = (v : ℕ) := by simp [itemEquiv]

@[simp] theorem itemEquiv_val_inr (x : GraphTy.denote) (j : Fin (goodEdges.eval x).length) :
    ((itemEquiv x (Sum.inr j)) : ℕ) = x.1.length + (j : ℕ) := by simp [itemEquiv]

/-- The weight listed at an item's position is that item's weight. -/
theorem getElem_outNums_itemEquiv (x : GraphTy.denote)
    (a : Fin x.1.length ⊕ Fin (goodEdges.eval x).length) :
    (outNums.eval x)[((itemEquiv x a) : ℕ)] = itemWeight x.1.length (goodEdges.eval x) a := by
  cases a with
  | inl v =>
    simp only [outNums_eval, itemWeight]
    rw [List.getElem_append_left (by rw [itemEquiv_val_inl]; simp),
      List.getElem_map, List.getElem_range, itemEquiv_val_inl]
  | inr j =>
    simp only [outNums_eval, itemWeight]
    rw [List.getElem_append_right (by rw [itemEquiv_val_inr]; simp)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_zipIdx, zero_add]
    congr 1
    rw [itemEquiv_val_inr]
    omega

/-- Subset sums of the produced instance, reindexed by items. -/
theorem subsetSum_out_iff (x : GraphTy.denote) :
    Concrete.SUBSET_SUM (outNums.eval x, outTarget.eval x) ↔
      ∃ S : Finset (Fin x.1.length ⊕ Fin (goodEdges.eval x).length),
        ∑ a ∈ S, itemWeight x.1.length (goodEdges.eval x) a
          = targetWeight (goodEdges.eval x) x.2.2 := by
  change (∃ s : Finset (Fin (outNums.eval x).length),
      ∑ i ∈ s, (outNums.eval x)[(i : ℕ)] = outTarget.eval x) ↔ _
  rw [outTarget_eval]
  refine Iff.trans ?_ (exists_finsetSum_eq_iff_map (itemEquiv x)
    (itemWeight x.1.length (goodEdges.eval x)) (targetWeight (goodEdges.eval x) x.2.2)).symm
  refine exists_congr fun s ↦ ?_
  have hs : ∑ i ∈ s, (outNums.eval x)[(i : ℕ)]
      = ∑ i ∈ s, itemWeight x.1.length (goodEdges.eval x) ((itemEquiv x).symm i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have h := getElem_outNums_itemEquiv x ((itemEquiv x).symm i)
      simpa only [Equiv.apply_symm_apply] using h
  rw [hs]

end VcToSubsetSumCode

/-! ## Correctness -/

/-- Correctness of `vcToSubsetSumCode` on concrete instances. -/
theorem vcToSubsetSumCode_correct (x : GraphTy.denote) :
    Concrete.VERTEX_COVER x ↔ Concrete.SUBSET_SUM (vcToSubsetSumCode.eval x) := by
  have hbranch : vcToSubsetSumCode.eval x =
      if (decide (x.1.length ≤ x.2.2)) = true then ([], 0)
      else (outNums.eval x, outTarget.eval x) := rfl
  by_cases h : x.1.length ≤ x.2.2
  · -- every position fits in the budget: both sides are trivially yes
    rw [hbranch, if_pos (by simp [h])]
    constructor
    · exact fun _ ↦ ⟨∅, Finset.sum_empty⟩
    · refine fun _ ↦ ⟨Finset.univ, fun u _ _ ↦ Or.inl (Finset.mem_coe.mpr (Finset.mem_univ u)), ?_⟩
      rw [Finset.card_univ]
      change Fintype.card (Fin x.1.length) ≤ x.2.2
      rw [Fintype.card_fin]
      exact h
  · rw [hbranch, if_neg (by simp [h]), subsetSum_out_iff]
    have hcov : Concrete.VERTEX_COVER x ↔
        ∃ c : Finset (Fin x.1.length), Meets x.1.length (goodEdges.eval x) c ∧ c.card ≤ x.2.2 := by
      change (∃ c : Finset (decodeGraph x).V,
        (decodeGraph x).G.IsVertexCover ↑c ∧ c.card ≤ x.2.2) ↔ _
      exact exists_congr fun c ↦ and_congr_left' (isVertexCover_iff_goodEdges x c)
    rw [hcov]
    exact exists_meets_iff_exists_sum _ _
      (fun q hq ↦ ⟨(goodEdges_spec x hq).2.1, (goodEdges_spec x hq).2.2.1⟩) (by omega)

/-- **The bridged reduction**: the program `vcToSubsetSumCode` is a correct
VERTEX COVER → SUBSET SUM reduction on concrete instances. Polynomial cost and
size bounds come from the generic theorem — the weights are exponentially
large numbers, but their bit lengths are linear in the number of edges, which
is exactly the discipline `natPowLen` enforces. -/
def vcToSubsetSumCertified :
    CertifiedReduction Concrete.VERTEX_COVER Concrete.SUBSET_SUM where
  code := vcToSubsetSumCode
  correct := vcToSubsetSumCode_correct

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.VERTEX_COVER ⟶ᵣ Concrete.SUBSET_SUM :=
  vcToSubsetSumCertified.toReduction

end Cert
end Hardness

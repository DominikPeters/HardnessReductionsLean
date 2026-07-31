import HardnessReductions.Numbers.BinPacking
import HardnessReductions.Numbers.Partition3

/-!
# 3-Partition → Bin Packing

The instance data crosses over unchanged — the numbers are the item sizes, the
bound `B` is the bin capacity — and the bin count is `n/3`, the number of parts a
3-partition of `n` numbers must have. What makes this a reduction rather than a
coincidence is the Garey–Johnson **window**, which the source is restricted to:
every number lies strictly between `B/4` and `B/2`, and the numbers total `m·B`.

The window is what forces a bin to hold exactly three items. Total capacity is
`(n/3)·B` and the numbers already total that much, so every bin is *exactly*
full (`IsPacking.sum_fiber_eq`); a bin of `k` numbers each above `B/4` and below
`B/2` summing to exactly `B` then has `2 < k < 4`. The three-element parts of a
3-partition are the bins, and conversely.

Without the window the two questions genuinely differ: `[4, 0, 0, 0, 0, 0]` with
`B = 4` admits no 3-partition, but its six items fit in two bins of capacity `4`
with room to spare. So the map cannot be the identity on all instances — the
window is tested, and instances violating it (already no-instances of the
restricted source) go to a fixed no-instance, the `pad3` discipline of
`Logic/Sat3/FromSat.lean` applied to a numerical side condition.

Divisibility by three is *derived*, not assumed. If `3 ∤ n` the numbers total
strictly more than the `n/3` bins can hold, so both sides are no-instances and
no case analysis on `n mod 3` appears anywhere.

The certificate targets the **unary** avatar of both problems
(`FromPartition3/Code.lean`, `FromPartition3/Adequacy.lean`), which is what makes
BIN PACKING strongly NP-hard.
-/

namespace Hardness

/-- A fixed no-instance of BIN PACKING: one item of size one, and one bin of
capacity zero. -/
def binPackingNoInstance : BinPackingInstance := ⟨[1], 0, 1⟩

theorem not_binPacking_binPackingNoInstance : ¬ BIN_PACKING binPackingNoInstance := by
  classical
  rintro ⟨a, ha⟩
  have hlen : binPackingNoInstance.sizes.length = 1 := rfl
  set i₀ : Fin binPackingNoInstance.sizes.length := ⟨0, by rw [hlen]; omega⟩ with hi₀
  have hmem : i₀ ∈ Finset.univ.filter fun i ↦ a i = a i₀ := by simp
  have hsingle := Finset.single_le_sum
    (f := fun i : Fin binPackingNoInstance.sizes.length ↦ binPackingNoInstance.sizes[i.1])
    (fun i _ ↦ Nat.zero_le _) hmem
  have hval : binPackingNoInstance.sizes[i₀.1] = 1 := rfl
  have h := ha (a i₀)
  change ∑ i ∈ Finset.univ.filter (fun i ↦ a i = a i₀),
    binPackingNoInstance.sizes[i.1] ≤ 0 at h
  omega

/-! ## The window forces three items to a bin -/

/-- **The counting core of the window.** A set of numbers each strictly between
`B/4` and `B/2`, totalling exactly `B`, has exactly three elements: fewer than
three cannot reach `B` and more than three must overshoot it. -/
theorem card_eq_three_of_window {n : ℕ} (f : Fin n → ℕ) (B : ℕ) (hB : 0 < B)
    (hwin : ∀ i, B < 4 * f i ∧ 2 * f i < B) {s : Finset (Fin n)}
    (hs : ∑ i ∈ s, f i = B) : s.card = 3 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty] at hs; omega
  have hlow : ∑ i ∈ s, B < ∑ i ∈ s, 4 * f i :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ (hwin i).1
  have hhigh : ∑ i ∈ s, 2 * f i < ∑ i ∈ s, B :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ (hwin i).2
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hs] at hlow hhigh
  have h4 : s.card < 4 := lt_of_mul_lt_mul_right hlow (Nat.zero_le B)
  have h2 : 2 < s.card := lt_of_mul_lt_mul_right hhigh (Nat.zero_le B)
  omega

/-! ## The two directions -/

/-- **Parts are bins.** A 3-partition's parts, numbered, are a packing into
`n/3` bins of capacity `B`. -/
theorem exists_isPacking_of_isSizedPartition {n : ℕ} (f : Fin n → ℕ) (B : ℕ)
    {parts : Finset (Finset (Fin n))} (h : IsSizedPartition f 3 B parts) :
    ∃ a : Fin n → Fin (n / 3), IsPacking f B (n / 3) a := by
  classical
  have hn : n = parts.card * 3 := by
    have hcard := h.card_univ
    rwa [Fintype.card_fin] at hcard
  have hk : parts.card = n / 3 := by omega
  rw [← exists_isPacking_congr_bins f B hk]
  choose p hp using fun i ↦ h.1 i
  refine ⟨fun i ↦ parts.equivFin ⟨p i, (hp i).1.1⟩, fun b ↦ ?_⟩
  -- the bin `b` is the part numbered `b`
  have hfiber : (Finset.univ.filter fun i ↦ parts.equivFin ⟨p i, (hp i).1.1⟩ = b)
      = ((parts.equivFin.symm b : {x // x ∈ parts}) : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hib
      have hsub : (⟨p i, (hp i).1.1⟩ : {x // x ∈ parts}) = parts.equivFin.symm b := by
        rw [← parts.equivFin.symm_apply_apply ⟨p i, (hp i).1.1⟩, hib]
      rw [← congrArg Subtype.val hsub]
      exact (hp i).1.2
    · intro hiq
      have hqp : ((parts.equivFin.symm b : {x // x ∈ parts}) : Finset (Fin n)) = p i :=
        (hp i).2 _ ⟨(parts.equivFin.symm b).2, hiq⟩
      have hsub : (⟨p i, (hp i).1.1⟩ : {x // x ∈ parts}) = parts.equivFin.symm b :=
        Subtype.ext hqp.symm
      rw [hsub, parts.equivFin.apply_symm_apply]
  rw [hfiber]
  exact le_of_eq (h.2 _ (parts.equivFin.symm b).2).2

/-- **Bins are parts.** Under the window, a packing into `n/3` bins of capacity
`B` has exactly-full bins of exactly three items, which are a 3-partition. -/
theorem exists_isSizedPartition_of_isPacking {n : ℕ} (f : Fin n → ℕ) (B : ℕ)
    (hwin : ∀ i, B < 4 * f i ∧ 2 * f i < B) (htot : 3 * ∑ i, f i = n * B)
    {a : Fin n → Fin (n / 3)} (h : IsPacking f B (n / 3) a) :
    ∃ parts, IsSizedPartition f 3 B parts := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by refine ⟨fun i ↦ i.elim0, ?_⟩; simp⟩
  have hB : 0 < B := by have := (hwin ⟨0, hn⟩).2; omega
  -- three divides `n`: otherwise the numbers outgrow the bins
  have hdle : 3 * (n / 3) ≤ n := by omega
  have hmul : n * B ≤ 3 * (n / 3) * B := by
    calc n * B = 3 * ∑ i, f i := htot.symm
      _ ≤ 3 * (n / 3 * B) := Nat.mul_le_mul_left 3 h.sum_le
      _ = 3 * (n / 3) * B := (Nat.mul_assoc 3 (n / 3) B).symm
  have hdvd : 3 * (n / 3) = n :=
    le_antisymm hdle (Nat.le_of_mul_le_mul_right hmul hB)
  have htotal : ∑ i, f i = n / 3 * B := by
    have hrw : 3 * (n / 3 * B) = n * B := by rw [← Nat.mul_assoc, hdvd]
    refine Nat.eq_of_mul_eq_mul_left (show 0 < 3 by omega) ?_
    rw [htot, hrw]
  -- the bins are exactly full, hence of exactly three items
  refine ⟨Finset.univ.image fun b ↦ Finset.univ.filter fun i ↦ a i = b, ?_⟩
  refine isSizedPartition_image _ f 3 B (fun i ↦ ⟨a i, by simp, ?_⟩)
    (fun b ↦ card_eq_three_of_window f B hB hwin (h.sum_fiber_eq htotal b))
    (fun b ↦ h.sum_fiber_eq htotal b)
  intro b hb
  simp only [Finset.mem_filter] at hb
  exact hb.2.symm

/-! ## The reduction -/

/-- The mathematical content, on a windowed instance: the numbers are a
3-partition iff they pack into `n/3` bins of capacity `B`. -/
theorem exists_isSizedPartition_iff_exists_isPacking (x : NumberTargetInstance)
    (hwin : ThreePartitionWindow x) :
    THREE_PARTITION x ↔
      BIN_PACKING ⟨x.nums, x.target, x.nums.length / 3⟩ := by
  have hpt : ∀ i : Fin x.nums.length,
      x.target < 4 * x.nums[i.1] ∧ 2 * x.nums[i.1] < x.target :=
    fun i ↦ hwin.1 _ (List.getElem_mem i.2)
  have htot : 3 * ∑ i : Fin x.nums.length, x.nums[i.1]
      = x.nums.length * x.target := by
    rw [Fin.sum_univ_getElem]
    exact hwin.2
  constructor
  · rintro ⟨parts, hparts⟩
    exact exists_isPacking_of_isSizedPartition _ _ hparts
  · rintro ⟨a, ha⟩
    exact exists_isSizedPartition_of_isPacking _ _ hpt htot ha

/-- 3-PARTITION inside the Garey–Johnson window reduces to BIN PACKING: the
numbers are the items, the bound is the capacity, and there are `n/3` bins.
Instances outside the window — no-instances of the restricted source — go to a
fixed no-instance. -/
def threePartitionToBinPacking :
    THREE_PARTITION.restrict ThreePartitionWindow ⟶ᵣ BIN_PACKING where
  map x :=
    if ThreePartitionWindow x then ⟨x.nums, x.target, x.nums.length / 3⟩
    else binPackingNoInstance
  correct x := by
    change ThreePartitionWindow x ∧ THREE_PARTITION x ↔ _
    by_cases hw : ThreePartitionWindow x
    · rw [if_pos hw]
      exact (and_iff_right hw).trans (exists_isSizedPartition_iff_exists_isPacking x hw)
    · rw [if_neg hw]
      exact iff_of_false (fun hc ↦ hw hc.1) not_binPacking_binPackingNoInstance

end Hardness

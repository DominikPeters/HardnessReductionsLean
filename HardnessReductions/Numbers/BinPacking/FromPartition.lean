import HardnessReductions.Numbers.BinPacking
import HardnessReductions.Numbers.Partition

/-!
# Partition → Bin Packing

Two bins, and every size doubled: the numbers `2·a₁, …, 2·aₙ` are packed into
two bins of capacity `a₁ + ⋯ + aₙ`.

Doubling is how the reduction says "half the total" in a language that has no
division. The doubled sizes total exactly twice the capacity, so both bins are
*exactly full* in any packing, and one bin's items are a set of indices whose
undoubled sizes sum to half the original total — PARTITION's witness. At two
bins that rigidity needs no counting machinery: one bin's items are the
complement of the other's, so their totals add to the whole, and two numbers
adding to `2·capacity` with neither above `capacity` are both equal to it.

An odd total needs no separate treatment. It is a no-instance of PARTITION, and
the doubled instance is a no-instance of BIN PACKING for the same arithmetic
reason — a bin exactly full of even numbers cannot total an odd capacity —
where a reduction that computed `total / 2` would have had to rule it out by
hand, as `Partition/FromSubsetSum.lean` rules out its invalid targets.
-/

namespace Hardness

/-- The mathematical content of the reduction: an even split of `l` is the same
thing as a packing of the doubled sizes into two bins of capacity `l.sum`.

Both directions turn on the two bins being exactly full. Forwards, the two
halves of the split are the two bins; backwards, the bin `0` cannot exceed the
capacity and its complement cannot either, so both meet it exactly. -/
theorem exists_partition_iff_exists_packing (l : List ℕ) :
    (∃ s : Finset (Fin l.length), 2 * ∑ i ∈ s, l[i.1] = l.sum) ↔
      ∃ a : Fin l.length → Fin 2, IsPacking (fun i ↦ 2 * l[i.1]) l.sum 2 a := by
  classical
  -- a bin's total is twice the total of the numbers it holds
  have hdouble : ∀ t : Finset (Fin l.length),
      ∑ i ∈ t, 2 * l[i.1] = 2 * ∑ i ∈ t, l[i.1] :=
    fun t ↦ by rw [Finset.mul_sum]
  have hne : ∀ b : Fin 2, ¬b = 0 ↔ b = 1 := by decide
  constructor
  · rintro ⟨s, hs⟩
    -- put the selected indices in bin `0`, the rest in bin `1`
    have hsplit : ∑ i ∈ s, l[i.1] + ∑ i ∈ sᶜ, l[i.1] = l.sum := by
      rw [Finset.sum_add_sum_compl, Fin.sum_univ_getElem]
    refine ⟨fun i ↦ if i ∈ s then 0 else 1, fun b ↦ ?_⟩
    simp only [hdouble]
    by_cases hb : b = 0
    · subst hb
      have h : (Finset.univ.filter fun i ↦ (if i ∈ s then (0 : Fin 2) else 1) = 0) = s := by
        ext i; by_cases hi : i ∈ s <;> simp [hi]
      rw [h]
      omega
    · obtain rfl : b = 1 := (hne b).mp hb
      have h : (Finset.univ.filter fun i ↦ (if i ∈ s then (0 : Fin 2) else 1) = 1) = sᶜ := by
        ext i; by_cases hi : i ∈ s <;> simp [hi]
      rw [h]
      omega
  · rintro ⟨a, ha⟩
    -- the two bins are exactly full, so bin `0` is the wanted half
    have h0 := ha 0
    have h1 := ha 1
    simp only [hdouble] at h0 h1
    have hcompl : (Finset.univ.filter fun i ↦ a i = 0)ᶜ
        = Finset.univ.filter fun i ↦ a i = 1 := by
      ext i; simp [hne]
    have hsplit : ∑ i ∈ Finset.univ.filter (fun i ↦ a i = 0), l[i.1]
        + ∑ i ∈ Finset.univ.filter (fun i ↦ a i = 1), l[i.1] = l.sum := by
      rw [← hcompl, Finset.sum_add_sum_compl, Fin.sum_univ_getElem]
    exact ⟨Finset.univ.filter fun i ↦ a i = 0, by omega⟩

/-- PARTITION reduces to BIN PACKING: double every number and ask for two bins
of capacity the (undoubled) total. -/
def partitionToBinPacking : PARTITION ⟶ᵣ BIN_PACKING where
  map x :=
    { sizes := x.nums.map (2 * ·)
      capacity := x.nums.sum
      bins := 2 }
  correct x := by
    rw [show BIN_PACKING _ ↔
        ∃ a : Fin (x.nums.map (2 * ·)).length → Fin 2,
          IsPacking (fun i ↦ (x.nums.map (2 * ·))[i.1]) x.nums.sum 2 a from Iff.rfl,
      exists_isPacking_map_iff]
    exact exists_partition_iff_exists_packing x.nums

end Hardness

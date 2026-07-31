import HardnessReductions.Scheduling.MultiprocessorScheduling
import HardnessReductions.Numbers.BinPacking

/-!
# Bin Packing → Multiprocessor Scheduling

The instance data crosses over unchanged: item sizes become task lengths, bins
become processors, the capacity becomes the deadline. All of the work is in the
correctness, which is the theorem that the two questions are the same one:

> tasks can be scheduled on `m` processors against the deadline `D` **iff**
> they can be split into `m` groups of total length at most `D`.

Both directions are constructions.

*A packing gives a schedule.* Run each bin's items back to back in index order:
a task starts when every earlier task of its own bin has finished
(`prefixStart`). Its finishing time is then bounded by its bin's total, hence by
the capacity; and at any instant at most one task per bin is running, so the
load is at most the number of bins.

*A schedule gives a packing.* Interval colouring (`exists_coloring`): a load
bound of `m` paints the tasks in `m` colours with no two same-coloured tasks
overlapping, and non-overlapping tasks that all finish by `D` have total length
at most `D` (`sum_le_of_pairwise_disjoint`). The colours are the bins.

## The one place the two problems differ

With **no bins at all** they part company. Bin packing insists that every item
be placed somewhere, so a single item is already a no-instance; scheduling never
notices a task of length zero, so zero-length tasks are schedulable on no
processors at all. The reduction closes the gap where it opens, by emitting
length `1` for every item when `bins = 0`: with no processors a task of positive
length can never run, so the emitted instance is a yes-instance exactly when
there is nothing to schedule — which is exactly when the source is a
yes-instance. Every other instance is carried across verbatim.
-/

namespace Hardness

/-! ## A packing gives a schedule -/

/-- The **sequential schedule** of a bin assignment: a task starts when every
earlier task of its own bin has finished. -/
def prefixStart {n k : ℕ} (l : Fin n → ℕ) (a : Fin n → Fin k) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ a j = a i ∧ j < i), l j

/-- A task and its predecessors in its own bin are among the bin's items, so the
sequential schedule finishes every task within its bin's total. -/
theorem prefixStart_add_le {n k : ℕ} (l : Fin n → ℕ) (a : Fin n → Fin k) (i : Fin n) :
    prefixStart l a i + l i
      ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ a j = a i), l j := by
  classical
  have hnot : i ∉ Finset.univ.filter (fun j ↦ a j = a i ∧ j < i) := by simp
  have hsub : insert i (Finset.univ.filter (fun j ↦ a j = a i ∧ j < i))
      ⊆ Finset.univ.filter (fun j ↦ a j = a i) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  calc prefixStart l a i + l i
      = ∑ j ∈ insert i (Finset.univ.filter (fun j ↦ a j = a i ∧ j < i)), l j := by
        rw [Finset.sum_insert hnot, prefixStart]; omega
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-- Within one bin the sequential schedule is genuinely sequential: an earlier
task has finished before a later one starts. -/
theorem prefixStart_add_le_of_lt {n k : ℕ} (l : Fin n → ℕ) (a : Fin n → Fin k)
    {i j : Fin n} (hij : i < j) (hbin : a i = a j) :
    prefixStart l a i + l i ≤ prefixStart l a j := by
  classical
  have hnot : i ∉ Finset.univ.filter (fun x ↦ a x = a i ∧ x < i) := by simp
  have hsub : insert i (Finset.univ.filter (fun x ↦ a x = a i ∧ x < i))
      ⊆ Finset.univ.filter (fun x ↦ a x = a j ∧ x < j) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbin, hij⟩
    · obtain ⟨-, hxa, hxi⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa.trans hbin, hxi.trans hij⟩
  calc prefixStart l a i + l i
      = ∑ x ∈ insert i (Finset.univ.filter (fun x ↦ a x = a i ∧ x < i)), l x := by
        rw [Finset.sum_insert hnot, prefixStart]; omega
    _ ≤ prefixStart l a j := Finset.sum_le_sum_of_subset hsub

/-- **The forward construction.** The sequential schedule of a packing is a
schedule: bins bound the finishing times, and at each instant the running tasks
sit in distinct bins. -/
theorem isSchedule_prefixStart {n k : ℕ} (l : Fin n → ℕ) (cap : ℕ)
    (a : Fin n → Fin k) (h : IsPacking l cap k a) :
    IsSchedule l k cap (prefixStart l a) := by
  classical
  refine ⟨fun i ↦ le_trans (prefixStart_add_le l a i) (h (a i)), fun u ↦ ?_⟩
  have hinj : Set.InjOn a (running (prefixStart l a) l Finset.univ u) := by
    intro i hi j hj hbin
    rw [Finset.mem_coe, mem_running] at hi hj
    obtain ⟨-, hi1, hi2⟩ := hi
    obtain ⟨-, hj1, hj2⟩ := hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := prefixStart_add_le_of_lt l a hlt hbin
      omega
    · have := prefixStart_add_le_of_lt l a hlt hbin.symm
      omega
  have := Finset.card_le_card_of_injOn a (fun i _ ↦ Finset.mem_univ (a i)) hinj
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-! ## A schedule gives a packing -/

/-- **The backward construction.** Colour the tasks by machine and read the
colour classes as bins: same-coloured tasks never overlap, and non-overlapping
tasks that finish by the deadline have total length within it. -/
theorem isPacking_of_isSchedule {n k : ℕ} (l : Fin n → ℕ) (cap : ℕ) (hk : 0 < k)
    {σ : Fin n → ℕ} (h : IsSchedule l k cap σ) :
    ∃ a : Fin n → Fin k, IsPacking l cap k a := by
  classical
  obtain ⟨c, hc⟩ := exists_coloring σ l hk h.2 Finset.univ
  refine ⟨c, fun b ↦ sum_le_of_pairwise_disjoint σ l cap _ (fun i _ ↦ h.1 i) ?_⟩
  intro i hi j hj hne
  exact hc i (Finset.mem_univ i) j (Finset.mem_univ j) hne
    (((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm)

/-- **The mathematical content of the reduction**: with at least one processor,
a schedule and a packing are interchangeable data. -/
theorem exists_isPacking_iff_exists_isSchedule {n : ℕ} (l : Fin n → ℕ) (cap k : ℕ)
    (hk : 0 < k) :
    (∃ a : Fin n → Fin k, IsPacking l cap k a) ↔ ∃ σ, IsSchedule l k cap σ :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨_, isSchedule_prefixStart l cap a ha⟩,
    fun ⟨_, hσ⟩ ↦ isPacking_of_isSchedule l cap hk hσ⟩

/-! ## No bins, and no processors -/

/-- With no bins, packing is possible only when there is nothing to pack. -/
theorem exists_isPacking_zero_iff {n : ℕ} (l : Fin n → ℕ) (cap : ℕ) :
    (∃ a : Fin n → Fin 0, IsPacking l cap 0 a) ↔ n = 0 := by
  constructor
  · rintro ⟨a, -⟩
    by_contra hn
    exact (a ⟨0, Nat.pos_of_ne_zero hn⟩).elim0
  · rintro rfl
    exact ⟨id, fun b ↦ b.elim0⟩

/-- With no processors, tasks of positive length cannot be scheduled at all: a
task would be running at its own start instant. -/
theorem exists_isSchedule_zero_procs_iff {n : ℕ} (l : Fin n → ℕ) (cap : ℕ)
    (hpos : ∀ i, 0 < l i) :
    (∃ σ, IsSchedule l 0 cap σ) ↔ n = 0 := by
  classical
  constructor
  · rintro ⟨σ, -, hload⟩
    by_contra hn
    have hi : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)
        ∈ running σ l Finset.univ (σ ⟨0, Nat.pos_of_ne_zero hn⟩) :=
      mem_running.mpr ⟨Finset.mem_univ _, le_rfl, by
        have := hpos ⟨0, Nat.pos_of_ne_zero hn⟩; omega⟩
    have := Finset.card_pos.mpr ⟨_, hi⟩
    have := hload (σ ⟨0, Nat.pos_of_ne_zero hn⟩)
    omega
  · rintro rfl
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun u ↦ ?_⟩
    simp [running]

/-! ## The reduction -/

/-- BIN PACKING reduces to MULTIPROCESSOR SCHEDULING: sizes become lengths, bins
become processors, the capacity becomes the deadline — except that with no bins
every length is emitted as `1`, which is what makes the empty-bin instances
agree (see the note above). -/
def binPackingToMultiprocessorScheduling :
    BIN_PACKING ⟶ᵣ MULTIPROCESSOR_SCHEDULING where
  map x :=
    { lengths := if x.bins = 0 then x.sizes.map (fun _ ↦ 1) else x.sizes
      procs := x.bins
      deadline := x.capacity }
  correct x := by
    by_cases hb : x.bins = 0
    · -- no bins: both sides ask whether there is anything at all
      rw [show ((if x.bins = 0 then x.sizes.map (fun _ ↦ 1) else x.sizes) : List ℕ)
          = x.sizes.map (fun _ ↦ 1) from by rw [if_pos hb]]
      have hlen : (x.sizes.map (fun _ ↦ 1)).length = x.sizes.length := List.length_map _
      have hone : ∀ i : Fin (x.sizes.map (fun _ ↦ 1)).length,
          0 < (x.sizes.map (fun _ ↦ 1))[i.1] := by
        intro i
        simp
      rw [show MULTIPROCESSOR_SCHEDULING _ ↔
            ∃ σ : Fin (x.sizes.map (fun _ ↦ 1)).length → ℕ,
              IsSchedule (fun i ↦ (x.sizes.map (fun _ ↦ 1))[i.1]) x.bins x.capacity σ
          from Iff.rfl,
        show BIN_PACKING x ↔
            ∃ a : Fin x.sizes.length → Fin x.bins,
              IsPacking (fun i ↦ x.sizes[i.1]) x.capacity x.bins a from Iff.rfl, hb,
        exists_isPacking_zero_iff, exists_isSchedule_zero_procs_iff _ _ hone, hlen]
    · -- otherwise the data crosses over unchanged
      rw [show ((if x.bins = 0 then x.sizes.map (fun _ ↦ 1) else x.sizes) : List ℕ)
          = x.sizes from by rw [if_neg hb]]
      exact exists_isPacking_iff_exists_isSchedule _ _ _ (Nat.pos_of_ne_zero hb)

end Hardness

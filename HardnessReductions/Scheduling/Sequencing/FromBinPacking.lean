import HardnessReductions.Scheduling.Sequencing
import HardnessReductions.Numbers.BinPacking

/-!
# Bin Packing → Sequencing with Release Times and Deadlines

Garey–Johnson's §4.2 construction, with BIN PACKING in place of the 3-PARTITION
they reduce from. The bins become **blocks of the time line**, and `m - 1`
unit-length *enforcer* tasks, each released exactly one instant before its
deadline, nail down the gaps between consecutive blocks:

```
 block 0        block 1                block m-1
[0 ....... B)[X)[B+1 ....... 2B+1)[X) ... [(m-1)(B+1) ....... m(B+1)-1)
```

Enforcer `j` has length `1`, release `(j+1)(B+1) - 1` and deadline `(j+1)(B+1)`,
so it can only run in the single instant `[j(B+1) + B, j(B+1) + B + 1)`. The
item tasks have length the item's size, release `0`, and the common deadline
`m(B+1) - 1`, which is where the last block ends. The available time is then
exactly `m` stretches of `B`, and an item task cannot straddle two of them: it
would have to run through an enforcer's instant, or past its own deadline.

*A packing gives a schedule.* Offset each bin's sequential prefix schedule
(`prefixStart`, `Scheduling/Timing.lean`) into its own block; a bin's items total
at most `B`, so they fit.

*A schedule gives a packing.* Send each item task to the block its start time
lies in — `σ / (B+1)`. The straddling argument keeps the task inside that block,
and the tasks of a block are non-overlapping inside a window of width `B`, so
their sizes total at most `B` (`sum_le_of_pairwise_disjoint_Ico`, the windowed
double count).

## Why from BIN PACKING and not from 3-PARTITION

Garey–Johnson reduce from 3-PARTITION, and nothing here needs the window their
instances carry: the argument is about `m` blocks of capacity `B`, which is what
BIN PACKING already asks about. Reducing from BIN PACKING therefore proves more
with less, and Garey–Johnson's statement — hardness from 3-PARTITION, in the
strong sense — is recovered by composing with `BinPacking/FromPartition3.lean`,
which is what `Sequencing/FromBinPacking/Adequacy.lean` does.

With **no bins** the two problems part company for the reason they do in
`MultiprocessorScheduling/FromBinPacking.lean` — an item of size zero must still
be placed, a task of length zero need not be scheduled — and the map answers it
the same way, by emitting unit lengths against a deadline of zero.
-/

namespace Hardness

variable {n : ℕ}

/-! ## The tasks of the construction -/

/-- The lengths: an item task takes its item's size, an enforcer takes one
instant. -/
def seqLen (m : ℕ) (f : Fin n → ℕ) : Fin n ⊕ Fin (m - 1) → ℕ :=
  Sum.elim f fun _ ↦ 1

/-- The release times: item tasks are free from the start, enforcer `j` is
released one instant before the end of block `j`. -/
def seqRel (n B m : ℕ) : Fin n ⊕ Fin (m - 1) → ℕ :=
  Sum.elim (fun _ ↦ 0) fun j ↦ (j.1 + 1) * (B + 1) - 1

/-- The deadlines: item tasks share the horizon `m(B+1) - 1`, and enforcer `j`
is due at the start of block `j + 1`. -/
def seqDl (n B m : ℕ) : Fin n ⊕ Fin (m - 1) → ℕ :=
  Sum.elim (fun _ ↦ m * (B + 1) - 1) fun j ↦ (j.1 + 1) * (B + 1)

@[simp] theorem seqLen_inl (m : ℕ) (f : Fin n → ℕ) (i : Fin n) :
    seqLen m f (Sum.inl i) = f i := rfl

@[simp] theorem seqLen_inr (m : ℕ) (f : Fin n → ℕ) (j : Fin (m - 1)) :
    seqLen m f (Sum.inr j) = 1 := rfl

@[simp] theorem seqRel_inl (n B m : ℕ) (i : Fin n) : seqRel n B m (Sum.inl i) = 0 := rfl

@[simp] theorem seqRel_inr (n B m : ℕ) (j : Fin (m - 1)) :
    seqRel n B m (Sum.inr j) = (j.1 + 1) * (B + 1) - 1 := rfl

@[simp] theorem seqDl_inl (n B m : ℕ) (i : Fin n) :
    seqDl n B m (Sum.inl i) = m * (B + 1) - 1 := rfl

@[simp] theorem seqDl_inr (n B m : ℕ) (j : Fin (m - 1)) :
    seqDl n B m (Sum.inr j) = (j.1 + 1) * (B + 1) := rfl

/-! ## Block arithmetic

Three facts about the blocks, isolated because `omega` cannot multiply
variables: past them, every interval computation in this file is linear. -/

/-- A later block starts after the earlier block's enforcer instant. -/
theorem block_step {B k k' : ℕ} (h : k < k') : k * (B + 1) + B + 1 ≤ k' * (B + 1) := by
  have h1 : (k + 1) * (B + 1) ≤ k' * (B + 1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h1
  omega

/-- Blocks start in index order. -/
theorem block_mono {B k k' : ℕ} (h : k ≤ k') : k * (B + 1) ≤ k' * (B + 1) :=
  Nat.mul_le_mul_right _ h

/-- The last block ends at the horizon. -/
theorem last_block {B m : ℕ} (hm : 0 < m) : (m - 1) * (B + 1) + B = m * (B + 1) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  omega

/-- An enforcer's single instant, in block coordinates. -/
theorem enforcer_slot {B j : ℕ} : (j + 1) * (B + 1) - 1 = j * (B + 1) + B := by
  rw [Nat.succ_mul]
  omega

/-! ## The equivalence -/

/-- **The mathematical content of the reduction**: with at least one bin, a
packing into `m` bins of capacity `B` and a feasible schedule of the blocked
instance are interchangeable data. -/
theorem exists_isPacking_iff_exists_isSequencing (f : Fin n → ℕ) (B m : ℕ)
    (hm : 0 < m) :
    (∃ a : Fin n → Fin m, IsPacking f B m a) ↔
      ∃ σ, IsSequencing (seqLen m f) (seqRel n B m) (seqDl n B m) σ := by
  classical
  constructor
  · -- a packing gives a schedule: offset each bin's prefix schedule into its block
    rintro ⟨a, ha⟩
    set σ : Fin n ⊕ Fin (m - 1) → ℕ :=
      Sum.elim (fun i ↦ (a i).1 * (B + 1) + prefixStart f a i)
        (fun j ↦ (j.1 + 1) * (B + 1) - 1) with hσ
    have hinl : ∀ i, σ (Sum.inl i) = (a i).1 * (B + 1) + prefixStart f a i := fun _ ↦ rfl
    have hinr : ∀ j, σ (Sum.inr j) = j.1 * (B + 1) + B := fun j ↦ by
      rw [hσ]; exact enforcer_slot
    have hfit : ∀ i, prefixStart f a i + f i ≤ B := fun i ↦
      le_trans (prefixStart_add_le f a i) (ha (a i))
    have hlast := last_block (B := B) hm
    refine ⟨σ, ?_, ?_, ?_⟩
    · rintro (i | j)
      · exact Nat.zero_le _
      · exact le_of_eq (by rw [seqRel_inr, hinr, enforcer_slot])
    · rintro (i | j)
      · have hai : (a i).1 < m := (a i).2
        have hb : (a i).1 * (B + 1) ≤ (m - 1) * (B + 1) := block_mono (by omega)
        rw [seqLen_inl, seqDl_inl, hinl]
        have := hfit i
        omega
      · have hpos : 0 < (j.1 + 1) * (B + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        rw [seqLen_inr, seqDl_inr, hinr, ← enforcer_slot]
        omega
    · refine card_running_le_one_of_pairwise_disjoint _ _ _ fun p _ q _ hpq ↦
        not_overlap_of_le ?_
      rcases p with i | j <;> rcases q with i' | j'
      · -- two item tasks
        have hi := hfit i
        have hi' := hfit i'
        simp only [seqLen_inl, hinl]
        rcases lt_trichotomy (a i).1 (a i').1 with h | h | h
        · have := block_step (B := B) h
          omega
        · -- the same bin: the prefix schedule separates them
          have hbin : a i = a i' := Fin.ext h
          have hne : i ≠ i' := fun hc ↦ hpq (by rw [hc])
          rw [h]
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have := prefixStart_add_le_of_lt f a hlt hbin
            omega
          · have := prefixStart_add_le_of_lt f a hlt hbin.symm
            omega
        · have := block_step (B := B) h
          omega
      · -- an item task and an enforcer
        have hi := hfit i
        simp only [seqLen_inl, seqLen_inr, hinl, hinr]
        rcases le_or_gt (a i).1 j'.1 with h | h
        · have := block_mono (B := B) h
          omega
        · have := block_step (B := B) h
          omega
      · -- an enforcer and an item task
        have hi := hfit i'
        simp only [seqLen_inl, seqLen_inr, hinl, hinr]
        rcases le_or_gt (a i').1 j.1 with h | h
        · have := block_mono (B := B) h
          omega
        · have := block_step (B := B) h
          omega
      · -- two enforcers
        have hne : j.1 ≠ j'.1 := fun hc ↦ hpq (by rw [Fin.ext hc])
        simp only [seqLen_inr, hinr]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := block_step (B := B) hlt
          omega
        · have := block_step (B := B) hlt
          omega
  · -- a schedule gives a packing: send each item task to the block it starts in
    rintro ⟨σ, hrel, hdl, hload⟩
    have hB1 : 0 < B + 1 := Nat.succ_pos B
    have hlast := last_block (B := B) hm
    have hdisj : ∀ p q : Fin n ⊕ Fin (m - 1), p ≠ q → ¬Overlap σ (seqLen m f) p q :=
      fun p q hpq ↦ not_overlap_of_card_running_le_one σ (seqLen m f) hload hpq
    -- the enforcers are pinned to their instants
    have henf : ∀ j : Fin (m - 1), σ (Sum.inr j) = j.1 * (B + 1) + B := by
      intro j
      have h1 := hrel (Sum.inr j)
      have h2 := hdl (Sum.inr j)
      rw [seqRel_inr, enforcer_slot] at h1
      rw [seqLen_inr, seqDl_inr] at h2
      have h3 : (j.1 + 1) * (B + 1) = j.1 * (B + 1) + B + 1 := by
        rw [Nat.succ_mul]; omega
      omega
    -- every item task lies inside one block
    have hkey : ∀ i : Fin n, ∃ k : Fin m,
        k.1 * (B + 1) ≤ σ (Sum.inl i) ∧ σ (Sum.inl i) + f i ≤ k.1 * (B + 1) + B := by
      intro i
      have hd := hdl (Sum.inl i)
      rw [seqLen_inl, seqDl_inl] at hd
      have hmpos : 0 < m * (B + 1) := Nat.mul_pos hm hB1
      have hdm := Nat.div_add_mod (σ (Sum.inl i)) (B + 1)
      have hmod : σ (Sum.inl i) % (B + 1) < B + 1 := Nat.mod_lt _ hB1
      have hcomm : (B + 1) * (σ (Sum.inl i) / (B + 1))
          = σ (Sum.inl i) / (B + 1) * (B + 1) := Nat.mul_comm _ _
      have hdle : σ (Sum.inl i) / (B + 1) * (B + 1) ≤ σ (Sum.inl i) := by omega
      have hdlt : σ (Sum.inl i) < σ (Sum.inl i) / (B + 1) * (B + 1) + (B + 1) := by omega
      have hkm : σ (Sum.inl i) / (B + 1) < m := by
        by_contra hc
        have := block_mono (B := B) (le_of_not_gt hc)
        omega
      have hstr : σ (Sum.inl i) + f i ≤ σ (Sum.inl i) / (B + 1) * (B + 1) + B := by
        by_contra hstr
        by_cases hlt : σ (Sum.inl i) / (B + 1) < m - 1
        · -- the next enforcer's instant is inside the task
          set j : Fin (m - 1) := ⟨σ (Sum.inl i) / (B + 1), hlt⟩ with hj
          have hσj : σ (Sum.inr j) = σ (Sum.inl i) / (B + 1) * (B + 1) + B := henf j
          have hocc_i : Occupies σ (seqLen m f) (Sum.inl i)
              (σ (Sum.inl i) / (B + 1) * (B + 1) + B) := by
            refine ⟨by omega, ?_⟩
            simp only [seqLen_inl]
            omega
          have hocc_j : Occupies σ (seqLen m f) (Sum.inr j)
              (σ (Sum.inl i) / (B + 1) * (B + 1) + B) := by
            refine ⟨by rw [hσj], ?_⟩
            rw [hσj, seqLen_inr]
            omega
          exact hdisj (Sum.inl i) (Sum.inr j) (by simp) ⟨_, hocc_i, hocc_j⟩
        · -- the last block: the task's own deadline forbids it
          have hk : σ (Sum.inl i) / (B + 1) = m - 1 := by omega
          rw [hk] at hstr
          omega
      exact ⟨⟨σ (Sum.inl i) / (B + 1), hkm⟩, hdle, hstr⟩
    choose kk hkk1 hkk2 using hkey
    refine ⟨kk, fun b ↦ ?_⟩
    have hsum := sum_le_of_pairwise_disjoint_Ico (fun i ↦ σ (Sum.inl i)) f
      (b.1 * (B + 1)) (b.1 * (B + 1) + B)
      (Finset.univ.filter fun i ↦ kk i = b)
      (fun i hi ↦ by
        obtain ⟨-, hib⟩ := Finset.mem_filter.mp hi
        rw [← hib]; exact hkk1 i)
      (fun i hi ↦ by
        obtain ⟨-, hib⟩ := Finset.mem_filter.mp hi
        rw [← hib]; exact hkk2 i)
      (fun i _ i' _ hne hover ↦ by
        obtain ⟨u, hu1, hu2⟩ := hover
        exact hdisj (Sum.inl i) (Sum.inl i')
          (fun hc ↦ hne (Sum.inl_injective hc)) ⟨u, hu1, hu2⟩)
    omega

/-! ## The emitted instance

The task list: the item tasks in the order of the sizes, then the enforcers in
the order of the gaps. The two blocks are laid end to end in exactly the order
the naming map `seqEnum` reads them, which is what the certificate's adequacy
will reuse. -/

/-- The tasks of the emitted instance. -/
def seqTasks (x : BinPackingInstance) : List (ℕ × ℕ × ℕ) :=
  x.sizes.map (fun a ↦ (a, 0, x.bins * (x.capacity + 1) - 1))
    ++ (List.range (x.bins - 1)).map
        fun j ↦ (1, (j + 1) * (x.capacity + 1) - 1, (j + 1) * (x.capacity + 1))

theorem seqTasks_eq (x : BinPackingInstance) :
    seqTasks x = x.sizes.map (fun a ↦ (a, 0, x.bins * (x.capacity + 1) - 1))
      ++ (List.range (x.bins - 1)).map
          fun j ↦ (1, (j + 1) * (x.capacity + 1) - 1, (j + 1) * (x.capacity + 1)) := rfl

theorem length_seqTasks (x : BinPackingInstance) :
    (seqTasks x).length = x.sizes.length + (x.bins - 1) := by
  simp [seqTasks]

/-- The tagged task names enumerate the emitted list: items first, gaps after. -/
def seqEnum (x : BinPackingInstance) :
    Fin x.sizes.length ⊕ Fin (x.bins - 1) ≃ Fin (seqTasks x).length :=
  finSumFinEquiv.trans (finCongr (length_seqTasks x).symm)

@[simp] theorem seqEnum_val_inl (x : BinPackingInstance) (i : Fin x.sizes.length) :
    ((seqEnum x (Sum.inl i)) : ℕ) = (i : ℕ) := by simp [seqEnum]

@[simp] theorem seqEnum_val_inr (x : BinPackingInstance) (j : Fin (x.bins - 1)) :
    ((seqEnum x (Sum.inr j)) : ℕ) = x.sizes.length + (j : ℕ) := by simp [seqEnum]

example (x : BinPackingInstance) (i : Fin x.sizes.length) :
    ((seqEnum x (Sum.inl i)) : ℕ) = (i : ℕ) := rfl

example (x : BinPackingInstance) (j : Fin (x.bins - 1)) :
    ((seqEnum x (Sum.inr j)) : ℕ) = x.sizes.length + (j : ℕ) := rfl

/-- The triple listed at an item task's position. -/
theorem getElem_seqTasks_left (x : BinPackingInstance) {k : ℕ}
    (h : k < x.sizes.length) (_h' : k < (seqTasks x).length) :
    (seqTasks x)[k] = (x.sizes[k], 0, x.bins * (x.capacity + 1) - 1) := by
  change (x.sizes.map (fun a ↦ (a, 0, x.bins * (x.capacity + 1) - 1)) ++ _)[k] = _
  rw [List.getElem_append_left (by simpa using h), List.getElem_map]

/-- The triple listed at an enforcer's position. -/
theorem getElem_seqTasks_right (x : BinPackingInstance) {k : ℕ}
    (_h : k < x.bins - 1) (_h' : x.sizes.length + k < (seqTasks x).length) :
    (seqTasks x)[x.sizes.length + k]
      = (1, (k + 1) * (x.capacity + 1) - 1, (k + 1) * (x.capacity + 1)) := by
  change (x.sizes.map (fun a ↦ (a, 0, x.bins * (x.capacity + 1) - 1)) ++ _)[_] = _
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map,
    List.getElem_range]

/-- The triple listed at a task's position is that task's triple. -/
theorem getElem_seqTasks_seqEnum (x : BinPackingInstance)
    (a : Fin x.sizes.length ⊕ Fin (x.bins - 1)) :
    (seqTasks x)[((seqEnum x a) : ℕ)]
      = (seqLen x.bins (fun i ↦ x.sizes[i.1]) a,
          seqRel x.sizes.length x.capacity x.bins a,
          seqDl x.sizes.length x.capacity x.bins a) := by
  cases a with
  | inl i => exact getElem_seqTasks_left x i.2 (by rw [length_seqTasks]; omega)
  | inr j => exact getElem_seqTasks_right x j.2 (by rw [length_seqTasks]; omega)

/-- The emitted instance's question, read through the tagged task names. -/
theorem sequencing_seqTasks_iff (x : BinPackingInstance) :
    SEQUENCING ⟨seqTasks x⟩ ↔
      ∃ σ, IsSequencing (seqLen x.bins fun i ↦ x.sizes[i.1])
        (seqRel x.sizes.length x.capacity x.bins)
        (seqDl x.sizes.length x.capacity x.bins) σ :=
  sequencing_iff_of_enum _ _ _ _ (seqEnum x) (getElem_seqTasks_seqEnum x)

/-! ## The reduction -/

/-- A fixed no-instance of SEQUENCING: one task of length one, due at time
zero. -/
def sequencingNoInstance : SequencingInstance := ⟨[(1, 0, 0)]⟩

theorem not_sequencing_sequencingNoInstance : ¬ SEQUENCING sequencingNoInstance := by
  rintro ⟨σ, -, hdl, -⟩
  have hpos : 0 < sequencingNoInstance.tasks.length := Nat.zero_lt_one
  have h : σ ⟨0, hpos⟩ + 1 ≤ 0 := hdl ⟨0, hpos⟩
  omega

/-- With no bins, the emitted tasks all have length one and are due at time
zero: feasible exactly when there is nothing to schedule, which is exactly when
the source can pack. -/
theorem sequencing_unitTasks_iff (x : BinPackingInstance) :
    SEQUENCING ⟨x.sizes.map fun _ ↦ (1, 0, 0)⟩ ↔ x.sizes.length = 0 := by
  have hlen : (x.sizes.map fun _ ↦ ((1 : ℕ), (0 : ℕ), (0 : ℕ))).length = x.sizes.length :=
    List.length_map _
  constructor
  · rintro ⟨σ, -, hdl, -⟩
    by_contra hn
    have hpos : 0 < (⟨x.sizes.map fun _ ↦ ((1 : ℕ), (0 : ℕ), (0 : ℕ))⟩ :
        SequencingInstance).tasks.length := by
      change 0 < (x.sizes.map fun _ ↦ ((1 : ℕ), (0 : ℕ), (0 : ℕ))).length
      omega
    have h := hdl ⟨0, hpos⟩
    simp only [List.getElem_map] at h
    omega
  · intro hn
    refine ⟨fun i ↦ 0, fun i ↦ ?_, fun i ↦ ?_, fun u ↦ ?_⟩
    · exact absurd i.2 (by change ¬ (i : ℕ) < (x.sizes.map _).length; omega)
    · exact absurd i.2 (by change ¬ (i : ℕ) < (x.sizes.map _).length; omega)
    · refine Finset.card_le_one.mpr fun i _ j _ ↦ ?_
      exact absurd i.2 (by change ¬ (i : ℕ) < (x.sizes.map _).length; omega)

/-- BIN PACKING reduces to SEQUENCING WITH RELEASE TIMES AND DEADLINES: the
items become tasks due at the horizon, and `bins - 1` unit enforcers cut the
line into blocks of the capacity. With no bins the emitted lengths are all one
against a deadline of zero, which is the same degeneracy — and the same repair —
as in `MultiprocessorScheduling/FromBinPacking.lean`. -/
def binPackingToSequencing : BIN_PACKING ⟶ᵣ SEQUENCING where
  map x :=
    if x.bins = 0 then ⟨x.sizes.map fun _ ↦ (1, 0, 0)⟩ else ⟨seqTasks x⟩
  correct x := by
    by_cases hb : x.bins = 0
    · rw [if_pos hb, sequencing_unitTasks_iff]
      have h0 : BIN_PACKING x ↔ ∃ a : Fin x.sizes.length → Fin 0,
          IsPacking (fun i ↦ x.sizes[i.1]) x.capacity 0 a :=
        exists_isPacking_congr_bins _ _ hb
      rw [h0, exists_isPacking_zero_iff]
    · rw [if_neg hb, sequencing_seqTasks_iff]
      exact exists_isPacking_iff_exists_isSequencing _ _ _ (Nat.pos_of_ne_zero hb)

end Hardness

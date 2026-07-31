import HardnessReductions.Core
import HardnessReductions.Scheduling.Defs
import HardnessReductions.Scheduling.Timing

/-!
# MULTIPROCESSOR SCHEDULING

Can the tasks be run on `m` processors so that all of them are finished by the
deadline? Garey–Johnson's [SS8], and the entry that opens their sequencing
section; Karp's JOB SEQUENCING is its neighbour.

The question is Garey–Johnson's, verbatim: a schedule is a **start time for
each task**, `σ : Fin lengths.length → ℕ`, subject to two demands — every task
finishes by the deadline, and at no instant are more than `m` tasks running.
The processors are not named anywhere. That they *could* be named is the
content of the reduction below, not part of the definition: stating the problem
as "split the tasks into `m` groups of total length at most `D`" would be
stating BIN PACKING, and would make the reduction from it true by `rfl`.

The time-line accounting the two demands are phrased with — what it means to be
running at an instant, and what a load bound does and does not force — is
`Scheduling/Timing.lean`, shared by the whole domain.

Hardness proof (in `MultiprocessorScheduling/`): from BIN PACKING
(`FromBinPacking.lean`, the schedule–packing equivalence; certified in
`FromBinPacking/Certified.lean`), and hence from PARTITION by composition.
-/

namespace Hardness

variable {α β : Type}

/-! ### Schedules -/

/-- `σ` is a schedule for the tasks of `α` with lengths `l`, on `m` processors
against the deadline `D`: every task finishes by `D`, and no instant carries
more than `m` running tasks.

Stated over an arbitrary indexed family `l : α → ℕ` so that gadget
constructions can work with tagged task names and transport to list positions
afterwards. -/
def IsSchedule [Fintype α] (l : α → ℕ) (m D : ℕ) (σ : α → ℕ) : Prop :=
  (∀ i, σ i + l i ≤ D) ∧ ∀ u, (running σ l Finset.univ u).card ≤ m

/-- MULTIPROCESSOR SCHEDULING: is there a schedule meeting the deadline? -/
def MULTIPROCESSOR_SCHEDULING : Problem MultiprocessorInstance := fun x ↦
  ∃ σ : Fin x.lengths.length → ℕ,
    IsSchedule (fun i ↦ x.lengths[i.1]) x.procs x.deadline σ

/-! ### Transport of schedules across reindexings

The renaming-invariance lemmas the entry owes its future gadgets, in the two
forms the library uses them: along an equivalence of task types, and for the
passage from an indexed family of lengths to its explicit listing. -/

/-- Renaming the tasks renames the set running at an instant. -/
theorem running_equiv [Fintype α] [Fintype β] (e : α ≃ β)
    (σ l : α → ℕ) (u : ℕ) :
    running (fun b ↦ σ (e.symm b)) (fun b ↦ l (e.symm b)) Finset.univ u
      = (running σ l Finset.univ u).map e.toEmbedding := by
  ext b
  rw [mem_running, Finset.mem_map]
  constructor
  · rintro ⟨-, hocc⟩
    exact ⟨e.symm b, mem_running.mpr ⟨Finset.mem_univ _, hocc⟩, e.apply_symm_apply b⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [Occupies, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      using (mem_running.mp ha).2

/-- A schedule transports along an equivalence of task types. -/
theorem IsSchedule.map [Fintype α] [Fintype β] (e : α ≃ β)
    {l : α → ℕ} {m D : ℕ} {σ : α → ℕ} (h : IsSchedule l m D σ) :
    IsSchedule (fun b ↦ l (e.symm b)) m D (fun b ↦ σ (e.symm b)) := by
  refine ⟨fun b ↦ h.1 (e.symm b), fun u ↦ ?_⟩
  rw [running_equiv e σ l u, Finset.card_map]
  exact h.2 u

/-- Schedulability transports along an equivalence of task types — the
renaming-invariance lemma gadget constructions and the representation pair
both consume. -/
theorem exists_isSchedule_iff_map [Fintype α] [Fintype β] (e : α ≃ β)
    (l : α → ℕ) (m D : ℕ) :
    (∃ σ, IsSchedule l m D σ) ↔
      ∃ σ, IsSchedule (fun b ↦ l (e.symm b)) m D σ := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨_, h.map e⟩
  · rintro ⟨σ, h⟩
    have := h.map e.symm
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply] at this
    exact ⟨_, this⟩

/-- Scheduling the positions of the list `List.ofFn g` is the same as scheduling
the indices of `g`: the passage from an indexed family of lengths to its
explicit listing preserves schedulability. -/
theorem exists_isSchedule_ofFn_iff {n : ℕ} (g : Fin n → ℕ) (m D : ℕ) :
    (∃ σ, IsSchedule (fun i : Fin (List.ofFn g).length ↦ (List.ofFn g)[i.1]) m D σ) ↔
      ∃ σ, IsSchedule g m D σ := by
  have hlen : (List.ofFn g).length = n := List.length_ofFn
  rw [exists_isSchedule_iff_map (finCongr hlen)]
  refine exists_congr fun σ ↦ ?_
  have : (fun i : Fin n ↦ (List.ofFn g)[((finCongr hlen).symm i).1]) = g := by
    funext i
    rw [List.getElem_ofFn]
    exact congrArg g (Fin.ext rfl)
  rw [this]

end Hardness

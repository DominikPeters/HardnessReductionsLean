import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Timing: what a set of tasks does to the time line

The accounting layer of the `Scheduling/` domain, shared by every entry in it
and stated for an arbitrary finite set of tasks with a start-time function and
a length function.

Time here is **discrete**: a start time is a natural number, a length is a
number of instants, and a task occupies the half-open run of instants
`[σ i, σ i + l i)`. Nothing in the sequencing literature depends on time being
continuous — the instances are integral — and the discrete reading makes "how
many tasks are running at once" a `Finset.card` and "how much work is there"
a sum over `Finset.range`, so the two are related by plain double counting
rather than by measure theory.

Three facts carry the domain, and all three are about the same double count:

* `sum_length_eq_sum_card_running` — total work equals the load summed over
  time, provided every task finishes by the horizon.
* `sum_le_of_pairwise_disjoint` — pairwise non-overlapping tasks that finish by
  the horizon have total length at most the horizon. (Load at most one, summed.)
* `exists_coloring` — if never more than `m` tasks run at once, the tasks can be
  painted in `m` colours so that same-coloured tasks never overlap. This is
  interval-graph colouring, and the greedy argument in its cleanest form: paint
  the *last-starting* task last, and everything it conflicts with is running at
  its own start instant, so at most `m - 1` colours are blocked.

The three together say that a schedule and an assignment of tasks to machines
are interchangeable data, which is what the reduction from BIN PACKING proves.
-/

namespace Hardness

variable {α : Type}

/-- Task `i`, starting at `σ i` and running for `l i` instants, occupies the
instant `u`. -/
def Occupies (σ l : α → ℕ) (i : α) (u : ℕ) : Prop :=
  σ i ≤ u ∧ u < σ i + l i

instance {σ l : α → ℕ} {i : α} {u : ℕ} : Decidable (Occupies σ l i u) := by
  unfold Occupies; infer_instance

/-- A task of length zero occupies no instant at all. Zero lengths are legal
here — Garey–Johnson's lengths are positive, and this domain takes `ℕ` for the
reason `Networks/Defs.lean` takes it for weights — so every counting argument
has to survive them, and this is how: they are invisible to the time line. -/
theorem not_occupies_of_length_eq_zero {σ l : α → ℕ} {i : α} (h : l i = 0) (u : ℕ) :
    ¬Occupies σ l i u := by
  rintro ⟨hle, hlt⟩
  rw [h] at hlt
  omega

/-- The tasks of `S` occupying the instant `u` — the *load* of `S` at `u` is
this set's cardinality. -/
def running (σ l : α → ℕ) (S : Finset α) (u : ℕ) : Finset α :=
  S.filter fun i ↦ Occupies σ l i u

@[simp] theorem mem_running {σ l : α → ℕ} {S : Finset α} {u : ℕ} {i : α} :
    i ∈ running σ l S u ↔ i ∈ S ∧ Occupies σ l i u := Finset.mem_filter

/-- Two tasks *overlap* when some instant belongs to both of their runs. The
notion the domain uses for "these two cannot go on the same machine"; stating
it by a shared instant rather than by an inequality between endpoints is what
makes it degenerate correctly for zero lengths. -/
def Overlap (σ l : α → ℕ) (i j : α) : Prop :=
  ∃ u, Occupies σ l i u ∧ Occupies σ l j u

theorem Overlap.symm {σ l : α → ℕ} {i j : α} (h : Overlap σ l i j) :
    Overlap σ l j i := by
  obtain ⟨u, hi, hj⟩ := h
  exact ⟨u, hj, hi⟩

/-! ## Double counting the time line -/

/-- **Total work is the load summed over time.** Every task of `S` finishing by
the horizon `D`, the sizes of `S` total the same as the loads of `S` at the
instants before `D`: each task contributes its own length, one instant at a
time. -/
theorem sum_length_eq_sum_card_running (σ l : α → ℕ) (D : ℕ) (S : Finset α)
    (hin : ∀ i ∈ S, σ i + l i ≤ D) :
    ∑ i ∈ S, l i = ∑ u ∈ Finset.range D, (running σ l S u).card := by
  have hswap : ∑ u ∈ Finset.range D, (running σ l S u).card
      = ∑ i ∈ S, ∑ u ∈ Finset.range D, if Occupies σ l i u then 1 else 0 := by
    simp only [running, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hrange : ((Finset.range D).filter fun u ↦ Occupies σ l i u)
      = Finset.Ico (σ i) (σ i + l i) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Occupies]
    have := hin i hi
    omega
  rw [← Finset.sum_filter, hrange, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  omega

/-- **Non-overlapping tasks fit in the horizon.** If the tasks of `S` finish by
`D` and no two of them overlap, their lengths total at most `D` — the load is
never more than one, and there are `D` instants to spend. -/
theorem sum_le_of_pairwise_disjoint (σ l : α → ℕ) (D : ℕ) (S : Finset α)
    (hin : ∀ i ∈ S, σ i + l i ≤ D)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬Overlap σ l i j) :
    ∑ i ∈ S, l i ≤ D := by
  rw [sum_length_eq_sum_card_running σ l D S hin]
  calc ∑ u ∈ Finset.range D, (running σ l S u).card
      ≤ ∑ _u ∈ Finset.range D, 1 := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        rw [mem_running] at hi hj
        by_contra hne
        exact hdisj i hi.1 j hj.1 hne ⟨u, hi.2, hj.2⟩
  _ = D := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]

/-! ## Colouring the tasks by machine

The converse passage: bounded load is not merely a consequence of splitting the
tasks into `m` non-overlapping groups, it is *equivalent* to it. -/

/-- **Interval colouring.** If never more than `m` tasks run at once (and there
is at least one machine), the tasks can be coloured with `m` colours so that
same-coloured tasks never overlap.

The induction removes the task `t` whose start instant is latest. Anything
still conflicting with `t` starts no later than `t` and ends after `t` begins,
so it is running at the instant `σ t` — where `t` is running too. At most `m`
tasks run there, so at most `m - 1` colours are unavailable to `t` and one is
free. A task of length zero conflicts with nothing and takes any colour. -/
theorem exists_coloring [Fintype α] (σ l : α → ℕ) {m : ℕ} (hm : 0 < m)
    (hload : ∀ u, (running σ l Finset.univ u).card ≤ m) (S : Finset α) :
    ∃ c : α → Fin m, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i = c j → ¬Overlap σ l i j := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ ⟨0, hm⟩, by simp⟩
    -- the last-starting task
    obtain ⟨t, htS, hmax⟩ := S.exists_max_image σ hne
    obtain ⟨c', hc'⟩ := ih (S.erase t) (Finset.erase_ssubset htS)
    -- a colour for `t` that none of its conflicts carries
    have hchoice : ∃ v : Fin m, ∀ i ∈ S, i ≠ t → c' i = v → ¬Overlap σ l t i := by
      by_cases hzero : l t = 0
      · -- a task of length zero conflicts with nothing
        exact ⟨⟨0, hm⟩, fun i _ _ _ ⟨u, ht, _⟩ ↦
          not_occupies_of_length_eq_zero hzero u ht⟩
      -- otherwise `t` runs at its own start instant, and so does every conflict
      have htrun : t ∈ running σ l Finset.univ (σ t) :=
        mem_running.mpr ⟨Finset.mem_univ _, le_rfl, by omega⟩
      have hconflict : ∀ i ∈ S, i ≠ t → Overlap σ l t i →
          i ∈ (running σ l Finset.univ (σ t)).erase t := by
        rintro i hiS hit ⟨u, ⟨ht1, ht2⟩, ⟨hi1, hi2⟩⟩
        exact Finset.mem_erase.mpr ⟨hit,
          mem_running.mpr ⟨Finset.mem_univ _, hmax i hiS, by omega⟩⟩
      have hcard : ((running σ l Finset.univ (σ t)).erase t).card ≤ m - 1 := by
        have := hload (σ t)
        rw [Finset.card_erase_of_mem htrun]
        omega
      have hfree : ∃ v : Fin m, v ∉ ((running σ l Finset.univ (σ t)).erase t).image c' := by
        by_contra hall
        push Not at hall
        have huniv : (Finset.univ : Finset (Fin m)).card
            ≤ (((running σ l Finset.univ (σ t)).erase t).image c').card :=
          Finset.card_le_card fun v _ ↦ hall v
        have him : (((running σ l Finset.univ (σ t)).erase t).image c').card ≤ m - 1 :=
          le_trans Finset.card_image_le hcard
        rw [Finset.card_univ, Fintype.card_fin] at huniv
        omega
      obtain ⟨v, hv⟩ := hfree
      exact ⟨v, fun i hiS hit hci hover ↦
        hv (Finset.mem_image.mpr ⟨i, hconflict i hiS hit hover, hci⟩)⟩
    obtain ⟨v, hv⟩ := hchoice
    refine ⟨fun i ↦ if i = t then v else c' i, fun i hi j hj hij hc ↦ ?_⟩
    dsimp only at hc
    by_cases hit : i = t
    · subst hit
      rw [if_pos rfl, if_neg (Ne.symm hij)] at hc
      exact hv j hj (Ne.symm hij) hc.symm
    · by_cases hjt : j = t
      · subst hjt
        rw [if_pos rfl, if_neg hit] at hc
        exact fun hover ↦ hv i hi hit hc hover.symm
      · rw [if_neg hit, if_neg hjt] at hc
        exact hc' i (Finset.mem_erase.mpr ⟨hit, hi⟩) j
          (Finset.mem_erase.mpr ⟨hjt, hj⟩) hij hc

end Hardness

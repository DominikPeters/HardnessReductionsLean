import HardnessReductions.Graph.HamiltonianCircuit.FromVertexCover.Code
import HardnessReductions.Graph.Representation

/-!
# VERTEX COVER → HAMILTONIAN CIRCUIT, certified

The adequacy half of the annex: the program of `Code.lean` computes the gadget
of `FromVertexCover.lean`, numbered positionally.

## What has to be an equality, and what only a membership

The gadget graph is read through `ofEdgeList`, so for the *edges* only
membership matters — the program may emit them in any order, and duplicates are
harmless. The *occurrence lists* are different: a chain threads a vertex's
components in occurrence order, so a program that produced the same occurrences
in a different order would build a different graph. `occCode_eval` is therefore
a list equality, and it is the one place in the annex where order is a
proof obligation rather than a convenience.
-/

namespace Hardness
namespace Cert

variable {k m : ℕ}

/-! ## The numbering

Selectors first, then six nodes per slot. -/

/-- The number of a slot: entry `j`, side `b` ↦ `2j + b`, matching the listed
order of `occSlots`. -/
def slotNum {m : ℕ} (jb : Fin m × Bool) : ℕ := 2 * jb.1.val + cond jb.2 1 0

/-- The position of a gadget node: the `k` selectors first, then six nodes per
slot. -/
def hcNum (k : ℕ) {m : ℕ} : HCNode k m → ℕ
  | .inl i => i.val
  | .inr (j, b, r) => k + 6 * slotNum (j, b) + r.val

theorem slotNum_lt {jb : Fin m × Bool} : slotNum jb < 2 * m := by
  obtain ⟨j, b⟩ := jb
  have hj : j.val < m := j.isLt
  cases b <;> simp only [slotNum, cond_true, cond_false] <;> omega

theorem slotNum_inj {jb jb' : Fin m × Bool} (h : slotNum jb = slotNum jb') : jb = jb' := by
  obtain ⟨j, b⟩ := jb
  obtain ⟨j', b'⟩ := jb'
  have hb : b = b' := by
    cases b <;> cases b' <;> simp_all only [slotNum, cond_true, cond_false] <;> omega
  subst hb
  have hj : j.val = j'.val := by
    cases b <;> simp only [slotNum, cond_true, cond_false] at h <;> omega
  rw [Fin.ext hj]

theorem hcNum_lt (u : HCNode k m) : hcNum k u < k + 12 * m := by
  match u with
  | .inl i => exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  | .inr (j, b, r) =>
    have hs : slotNum (j, b) < 2 * m := slotNum_lt
    have hr : r.val < 6 := r.isLt
    simp only [hcNum]
    omega

theorem hcNum_inj : Function.Injective (hcNum k (m := m)) := by
  rintro (i | ⟨j, b, r⟩) (i' | ⟨j', b', r'⟩) h <;> simp only [hcNum] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · exact absurd h (by have := i.isLt; omega)
  · exact absurd h (by have := i'.isLt; omega)
  · have hr : r.val < 6 := r.isLt
    have hr' : r'.val < 6 := r'.isLt
    have hslot : slotNum (j, b) = slotNum (j', b') := by omega
    have hjb : (j, b) = (j', b') := slotNum_inj hslot
    have hrr : r = r' := Fin.ext (by omega)
    simp only [Prod.mk.injEq] at hjb
    rw [hjb.1, hjb.2, hrr]

/-! ## The occurrence lists

The one order-sensitive spec of the annex. Both sides are a `flatMap` over the
entries — the program's by way of the enumeration, the gadget's by way of
`occSlots` — so the proof reduces to a single entry, where it is two `if`s. -/

/-- Filtering and mapping through a `flatMap`. -/
private theorem map_filter_flatMap {α β γ : Type*} (l : List α) (h : α → List β)
    (q : β → Bool) (f : β → γ) :
    ((l.flatMap h).filter q).map f = l.flatMap fun a ↦ ((h a).filter q).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, ih, List.flatMap_cons]

theorem occOne_eval (p : ℕ) (q : ℕ × ℕ) (j : ℕ) :
    occOne.eval (p, (q, j)) =
      (if q.1 = p then [2 * j] else []) ++ (if q.2 = p then [2 * j + 1] else []) := by
  have h : occOne.eval (p, (q, j)) =
      (if decide (q.1 = p) = true then [2 * j] else []) ++
        (if decide (q.2 = p) = true then [2 * j + 1] else []) := rfl
  simpa only [decide_eq_true_eq] using h

/-- **The occurrence list, in order.** The slots the program emits for a vertex
position are the slots of `occ`, numbered — listed in the same order, which is
what makes the two chains the same chain. -/
theorem occCode_eval (p : ℕ) (es : List (ℕ × ℕ)) :
    occCode.eval (p, es) = (occ es p).map slotNum := by
  have hL : occCode.eval (p, es)
      = (es.zipIdx.map fun x ↦ occOne.eval (p, (x.1, x.2))).flatten := rfl
  rw [hL, map_zipIdx_eq_ofFn es fun a i ↦ occOne.eval (p, (a, i)), List.ofFn_eq_map,
    ← List.flatMap_def,
    occ, occSlots, map_filter_flatMap]
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [occOne_eval]
  simp only [List.filter_cons, List.filter_nil, endpt, cond_false, cond_true]
  by_cases h₁ : (es[j.1]).1 = p <;> by_cases h₂ : (es[j.1]).2 = p <;>
    simp [h₁, h₂, slotNum]

/-! ## Chains and their ends -/

/-- **The consecutive pairs are the consecutive pairs.** The successor lookup
runs off the end of the list at its last position, where `listNth` returns the
empty list — so the program builds a chain and not a cycle, which is the whole
difference between this idiom and its cyclic cousin. -/
theorem mem_consecCode_eval {τ : Ty} {l : List τ.denote} {p : τ.denote × τ.denote} :
    p ∈ (consecCode τ).eval l ↔ p ∈ consecPairs l := by
  have hL : (consecCode τ).eval l
      = (l.zipIdx.map fun x ↦ (Code.listNth.eval (l, x.2 + 1)).map fun b ↦ (x.1, b)).flatten :=
    rfl
  rw [hL, ← List.flatMap_def, List.mem_flatMap, List.exists_mem_zipIdx',
    mem_consecPairs_iff_getElem?]
  constructor
  · rintro ⟨i, hi, hmem⟩
    by_cases hi1 : i + 1 < l.length
    · rw [listNth_eval hi1] at hmem
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hmem
      exact ⟨i, by rw [hmem]; exact List.getElem?_eq_getElem hi,
        by rw [hmem]; exact List.getElem?_eq_getElem hi1⟩
    · rw [listNth_eval_of_le (Nat.le_of_not_lt hi1)] at hmem
      simp at hmem
  · rintro ⟨n, h1, h2⟩
    have hn1 : n + 1 < l.length := by
      by_contra hc
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h2
      simp at h2
    refine ⟨n, by omega, ?_⟩
    rw [listNth_eval hn1]
    have e1 : l[n] = p.1 := by
      rw [List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    have e2 : l[n + 1] = p.2 := by
      rw [List.getElem?_eq_getElem hn1] at h2
      exact Option.some.inj h2
    simp [e1, e2]

theorem endSlotsCode_eval_nil : endSlotsCode.eval ([] : List ℕ) = [] := rfl

theorem endSlotsCode_eval_cons (a : ℕ) (t : List ℕ) :
    endSlotsCode.eval (a :: t) = [(a, 0), ((a :: t).getLast (List.cons_ne_nil a t), 5)] := by
  have hL : endSlotsCode.eval (a :: t)
      = ((Code.listNth (τ := .nat)).eval (a :: t, 0)).map (fun s ↦ (s, 0)) ++
          ((Code.listNth (τ := .nat)).eval (a :: t, (a :: t).length - 1)).map
            (fun s ↦ (s, 5)) := rfl
  rw [hL, listNth_eval (τ := .nat) (l := a :: t) (k := 0) (by simp),
    listNth_eval (τ := .nat) (l := a :: t) (k := (a :: t).length - 1) (by simp)]
  simp [List.getLast_eq_getElem]

end Cert
end Hardness

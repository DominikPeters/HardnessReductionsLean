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

/-! ## The component edges

Each family is specified at the level of *numbered nodes*: the program emits
`(hcNum a, hcNum b)` exactly when the gadget lists `(a, b)`. Stating it this way
rather than as an equality of raw number pairs lets `hcNum_inj` do the
inversion, so no case ever has to reconstruct a node from its number. -/

/-- The offset arithmetic of `compNode`: the node at rung `r` of side `b` of the
`j`-th component sits at `k + 12j + 6b + r`. -/
def compNum (k j : ℕ) (br : ℕ × ℕ) : ℕ := k + 12 * j + (6 * br.1 + br.2)

/-- A side, as a digit. -/
def boolNum (b : Bool) : ℕ := cond b 1 0

theorem boolNum_lt (b : Bool) : boolNum b < 2 := by cases b <;> simp [boolNum]

/-- Reading a side back off its digit. -/
theorem decide_boolNum {b : ℕ} (h : b < 2) : boolNum (decide (b = 1)) = b := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp [boolNum]

/-- The component offsets are the node numbering. -/
theorem compNum_eq_hcNum (k : ℕ) {m : ℕ} (j : Fin m) (b : Bool) (r : Fin 6) :
    compNum k j.val (boolNum b, r.val) = hcNum k (covNode j b r) := by
  cases b <;> simp only [compNum, hcNum, covNode, slotNum, boolNum, cond_true, cond_false] <;> omega

theorem compOne_eval (k j : ℕ) :
    compOne.eval (k, j) = compSpec.map fun e ↦ (compNum k j e.1, compNum k j e.2) := rfl

/-- The fourteen offsets, as two shapes: a rung and a cross. -/
theorem mem_compSpec {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ compSpec ↔
      (∃ b < 2, ∃ r < 5, e = ((b, r), (b, r + 1))) ∨
        (e = ((0, 0), (1, 2)) ∨ e = ((1, 0), (0, 2)) ∨
          e = ((0, 3), (1, 5)) ∨ e = ((1, 3), (0, 5))) := by
  simp only [compSpec, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨b, hb, r, hr, rfl⟩ | h)
    · refine Or.inl ⟨b, ?_, r, ?_, rfl⟩
      · rcases hb with rfl | rfl <;> norm_num
      · rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact Or.inr h
  · rintro (⟨b, hb, r, hr, rfl⟩ | h)
    · exact Or.inl ⟨b, by omega, r, by omega, rfl⟩
    · exact Or.inr h

/-- The gadget's component edges, as an existential over the family indices. -/
theorem mem_compEdges_iff {q : HCNode k m × HCNode k m} :
    q ∈ compEdges k m ↔
      (∃ (j : Fin m) (b : Bool) (r : Fin 5),
          q = (covNode j b r.castSucc, covNode j b r.succ)) ∨
      (∃ (j : Fin m) (b : Bool),
          q = (covNode j b 0, covNode j (!b) 2) ∨ q = (covNode j b 3, covNode j (!b) 5)) := by
  rw [compEdges, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨⟨j, b, r⟩, -, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨j, b, r, rfl⟩
    · obtain ⟨⟨j, b, t⟩, -, rfl⟩ := List.mem_map.mp h
      cases t
      · exact Or.inr ⟨j, b, Or.inl rfl⟩
      · exact Or.inr ⟨j, b, Or.inr rfl⟩
  · rintro (⟨j, b, r, rfl⟩ | ⟨j, b, hq | hq⟩)
    · exact Or.inl (List.mem_map.mpr ⟨(j, b, r), by simp [rungFam], rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨(j, b, false), by simp [crossFam], by rw [hq]; rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨(j, b, true), by simp [crossFam], by rw [hq]; rfl⟩)

theorem mem_compEdgesCode_eval {y : GraphTy.denote} {p : ℕ × ℕ} :
    p ∈ compEdgesCode.eval y ↔
      ∃ j < (goodEdges.eval y).length, ∃ e ∈ compSpec,
        (compNum y.2.2 j e.1, compNum y.2.2 j e.2) = p := by
  have hL : compEdgesCode.eval y
      = (List.range (goodEdges.eval y).length).flatMap fun j ↦
          compSpec.map fun e ↦ (compNum y.2.2 j e.1, compNum y.2.2 j e.2) := by
    rw [show compEdgesCode.eval y
        = ((Code.indices.eval (goodEdges.eval y)).map fun j ↦ compOne.eval (y.2.2, j)).flatten
      from rfl, indices_eval, ← List.flatMap_def]
    exact List.flatMap_congr fun j _ ↦ compOne_eval _ _
  rw [hL, List.mem_flatMap]
  simp only [List.mem_range, List.mem_map]

/-- **The component edges are the component edges, numbered.** -/
theorem mem_compEdgesCode_iff {y : GraphTy.denote}
    (a b : HCNode y.2.2 (goodEdges.eval y).length) :
    (hcNum y.2.2 a, hcNum y.2.2 b) ∈ compEdgesCode.eval y ↔ (a, b) ∈ compEdges _ _ := by
  rw [mem_compEdgesCode_eval, mem_compEdges_iff]
  constructor
  · rintro ⟨j, hj, e, he, hp⟩
    -- the two ends, read back off their numbers
    have hab : ∀ (b₁ r₁ b₂ r₂ : ℕ), b₁ < 2 → b₂ < 2 → ∀ (hr₁ : r₁ < 6) (hr₂ : r₂ < 6),
        e = ((b₁, r₁), (b₂, r₂)) →
        a = covNode ⟨j, hj⟩ (decide (b₁ = 1)) ⟨r₁, hr₁⟩ ∧
          b = covNode ⟨j, hj⟩ (decide (b₂ = 1)) ⟨r₂, hr₂⟩ := by
      rintro b₁ r₁ b₂ r₂ hb₁ hb₂ hr₁ hr₂ rfl
      have e₁ := compNum_eq_hcNum y.2.2 (⟨j, hj⟩ : Fin _) (decide (b₁ = 1)) (⟨r₁, hr₁⟩ : Fin 6)
      have e₂ := compNum_eq_hcNum y.2.2 (⟨j, hj⟩ : Fin _) (decide (b₂ = 1)) (⟨r₂, hr₂⟩ : Fin 6)
      rw [decide_boolNum hb₁] at e₁
      rw [decide_boolNum hb₂] at e₂
      dsimp only at hp
      rw [e₁, e₂] at hp
      exact ⟨(hcNum_inj (congrArg Prod.fst hp)).symm, (hcNum_inj (congrArg Prod.snd hp)).symm⟩
    rcases mem_compSpec.mp he with ⟨b', hb', r, hr, hE⟩ | (hE | hE | hE | hE)
    · obtain ⟨rfl, rfl⟩ := hab b' r b' (r + 1) hb' hb' (by omega) (by omega) hE
      exact Or.inl ⟨⟨j, hj⟩, decide (b' = 1), ⟨r, hr⟩, by simp [covNode]⟩
    · obtain ⟨rfl, rfl⟩ := hab 0 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE
      exact Or.inr ⟨⟨j, hj⟩, false, Or.inl (by simp [covNode])⟩
    · obtain ⟨rfl, rfl⟩ := hab 1 0 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE
      exact Or.inr ⟨⟨j, hj⟩, true, Or.inl (by simp [covNode])⟩
    · obtain ⟨rfl, rfl⟩ := hab 0 3 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE
      exact Or.inr ⟨⟨j, hj⟩, false, Or.inr (by simp [covNode])⟩
    · obtain ⟨rfl, rfl⟩ := hab 1 3 0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE
      exact Or.inr ⟨⟨j, hj⟩, true, Or.inr (by simp [covNode])⟩
  · rintro (⟨j, b', r, hq⟩ | ⟨j, b', hq | hq⟩) <;> simp only [Prod.mk.injEq] at hq <;>
      obtain ⟨rfl, rfl⟩ := hq
    · refine ⟨j.val, j.isLt, ((boolNum b', r.castSucc.val), (boolNum b', r.succ.val)),
        mem_compSpec.mpr (Or.inl ⟨boolNum b', boolNum_lt b', r.val, r.isLt, ?_⟩), ?_⟩
      · simp [Fin.val_succ]
      · rw [compNum_eq_hcNum, compNum_eq_hcNum]
    · refine ⟨j.val, j.isLt, ((boolNum b', 0), (boolNum (!b'), 2)),
        mem_compSpec.mpr (Or.inr (by cases b' <;> simp [boolNum])), ?_⟩
      exact Prod.ext (compNum_eq_hcNum _ j b' 0) (compNum_eq_hcNum _ j (!b') 2)
    · refine ⟨j.val, j.isLt, ((boolNum b', 3), (boolNum (!b'), 5)),
        mem_compSpec.mpr (Or.inr (by cases b' <;> simp [boolNum])), ?_⟩
      exact Prod.ext (compNum_eq_hcNum _ j b' 3) (compNum_eq_hcNum _ j (!b') 5)

/-! ## The chain links -/

theorem hcNum_slotNode (k : ℕ) {m : ℕ} (jb : Fin m × Bool) (r : Fin 6) :
    hcNum k (slotNode jb r) = k + 6 * slotNum jb + r.val := rfl

theorem linkOne_eval (k : ℕ) (es : List (ℕ × ℕ)) (p : ℕ) :
    linkOne.eval ((k, es), p)
      = ((consecCode .nat).eval (occCode.eval (p, es))).map
          fun ss ↦ (k + 6 * ss.1 + 5, k + 6 * ss.2) := rfl

theorem mem_linkEdges_eval {y : GraphTy.denote} {q : ℕ × ℕ} :
    q ∈ linkEdges.eval y ↔
      ∃ p ∈ touchedPositions.eval y, ∃ ss ∈ consecPairs (occ (goodEdges.eval y) p),
        q = (y.2.2 + 6 * slotNum ss.1 + 5, y.2.2 + 6 * slotNum ss.2) := by
  have hL : linkEdges.eval y
      = ((touchedPositions.eval y).map fun p ↦
          linkOne.eval ((y.2.2, goodEdges.eval y), p)).flatten := rfl
  rw [hL, ← List.flatMap_def, List.mem_flatMap]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  rw [linkOne_eval, occCode_eval, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_consecCode_eval, consecPairs_map, List.mem_map] at hx
    obtain ⟨ss, hss, rfl⟩ := hx
    exact ⟨ss, hss, rfl⟩
  · rintro ⟨ss, hss, rfl⟩
    refine ⟨(slotNum ss.1, slotNum ss.2), ?_, rfl⟩
    rw [mem_consecCode_eval, consecPairs_map]
    exact List.mem_map.mpr ⟨ss, hss, rfl⟩

/-- **The links are the links, numbered.** -/
theorem mem_linkEdges_iff {y : GraphTy.denote}
    (a b : HCNode y.2.2 (goodEdges.eval y).length) :
    (hcNum y.2.2 a, hcNum y.2.2 b) ∈ linkEdges.eval y ↔
      (a, b) ∈ (linkFam y.2.2 (goodEdges.eval y) (touchedPositions.eval y)).list := by
  rw [mem_linkEdges_eval]
  constructor
  · rintro ⟨p, hp, ss, hss, hq⟩
    have h1 : a = slotNode ss.1 5 :=
      hcNum_inj ((congrArg Prod.fst hq).trans (hcNum_slotNode _ ss.1 5).symm)
    have h2 : b = slotNode ss.2 0 :=
      hcNum_inj ((congrArg Prod.snd hq).trans (by rw [hcNum_slotNode]; simp))
    exact List.mem_map.mpr ⟨ss, mem_chainIdx.mpr ⟨p, hp, hss⟩, by rw [h1, h2]; rfl⟩
  · intro h
    obtain ⟨ss, hss, hab⟩ := List.mem_map.mp h
    obtain ⟨p, hp, hss'⟩ := mem_chainIdx.mp hss
    obtain ⟨rfl, rfl⟩ : a = slotNode ss.1 5 ∧ b = slotNode ss.2 0 := by
      simp only [linkFam, Prod.mk.injEq, eq_comm] at hab
      exact hab
    exact ⟨p, hp, ss, hss', by simp [hcNum_slotNode]⟩

/-! ## The selector edges

The selectors are the positions below the threshold, so there are exactly `k`
of them whenever `k ≤ n` — which the main branch guarantees. This is where the
"no length-`k` list from a binary `k`" discipline is discharged: the selectors
are *filtered out of the positions*, never counted up to. -/

theorem hcNum_selNode (k : ℕ) {m : ℕ} (i : Fin k) : hcNum k (selNode i : HCNode k m) = i.val :=
  rfl

theorem selIdx_eval (y : GraphTy.denote) :
    selIdx.eval y = (List.range y.1.length).filter fun i ↦ decide (i < y.2.2) := by
  rw [show selIdx.eval y
      = (Code.filterEnv (.comp (.pair .snd .fst) Code.natLt)).eval (y.2.2, positions.eval y)
    from rfl, filterEnv_eval, positions_eval]
  exact List.filter_congr fun i _ ↦ natLt_eval i y.2.2

theorem mem_selIdx_eval {y : GraphTy.denote} {i : ℕ} :
    i ∈ selIdx.eval y ↔ i < y.1.length ∧ i < y.2.2 := by
  rw [selIdx_eval, List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem length_selIdx_eval (y : GraphTy.denote) :
    (selIdx.eval y).length = min y.2.2 y.1.length := by
  rw [selIdx_eval, ← List.countP_eq_length_filter]
  exact countP_range_lt y.2.2 y.1.length

/-- The terminal slots of a chain, numbered. -/
theorem endSlotsCode_eval_map (es : List (ℕ × ℕ)) (p : ℕ) :
    endSlotsCode.eval ((occ es p).map slotNum)
      = (endSlots es p).map fun ar ↦ (slotNum ar.1, ar.2.val) := by
  rcases hoc : occ es p with _ | ⟨c, t⟩
  · rw [endSlots, hoc]
    exact endSlotsCode_eval_nil
  · rw [endSlots, hoc, List.map_cons, endSlotsCode_eval_cons]
    have hlast : (slotNum c :: t.map slotNum).getLast (List.cons_ne_nil _ _)
        = slotNum ((c :: t).getLast (List.cons_ne_nil c t)) :=
      List.getLast_map (f := slotNum) (l := c :: t) (List.cons_ne_nil _ _)
    simp [hlast]

theorem mem_endIdxCode_eval {y : GraphTy.denote} {sr : ℕ × ℕ} :
    sr ∈ endIdxCode.eval y ↔
      ∃ ar ∈ endIdx (goodEdges.eval y) (touchedPositions.eval y),
        (slotNum ar.1, ar.2.val) = sr := by
  have hL : endIdxCode.eval y
      = (touchedPositions.eval y).flatMap fun p ↦
          endSlotsCode.eval (occCode.eval (p, goodEdges.eval y)) := by
    rw [show endIdxCode.eval y
        = (((touchedPositions.eval y).map fun p ↦ occCode.eval (p, goodEdges.eval y)).map
            fun l ↦ endSlotsCode.eval l).flatten from rfl, List.map_map, ← List.flatMap_def]
    rfl
  rw [hL, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hsr⟩
    rw [occCode_eval, endSlotsCode_eval_map, List.mem_map] at hsr
    obtain ⟨ar, har, rfl⟩ := hsr
    exact ⟨ar, mem_endIdx.mpr ⟨p, hp, har⟩, rfl⟩
  · rintro ⟨ar, har, rfl⟩
    obtain ⟨p, hp, har'⟩ := mem_endIdx.mp har
    refine ⟨p, hp, ?_⟩
    rw [occCode_eval, endSlotsCode_eval_map]
    exact List.mem_map.mpr ⟨ar, har', rfl⟩

theorem mem_selEdges_eval {y : GraphTy.denote} {q : ℕ × ℕ} :
    q ∈ selEdges.eval y ↔
      ∃ i ∈ selIdx.eval y, ∃ sr ∈ endIdxCode.eval y, q = (i, y.2.2 + 6 * sr.1 + sr.2) := by
  have hL : selEdges.eval y
      = ((Code.cross (σ := .nat) (τ := .pair .nat .nat)).eval
          (selIdx.eval y, endIdxCode.eval y)).map
          fun x ↦ (x.1, y.2.2 + 6 * x.2.1 + x.2.2) := rfl
  rw [hL, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_cross_eval _ _ x).mp hx
    exact ⟨x.1, h1, x.2, h2, rfl⟩
  · rintro ⟨i, hi, sr, hsr, rfl⟩
    exact ⟨(i, sr), (mem_cross_eval _ _ _).mpr ⟨hi, hsr⟩, rfl⟩

/-- **The selector edges are the selector edges, numbered.** -/
theorem mem_selEdges_iff {y : GraphTy.denote} (hk : y.2.2 ≤ y.1.length)
    (a b : HCNode y.2.2 (goodEdges.eval y).length) :
    (hcNum y.2.2 a, hcNum y.2.2 b) ∈ selEdges.eval y ↔
      (a, b) ∈ (selFam y.2.2 (goodEdges.eval y) (touchedPositions.eval y)).list := by
  rw [mem_selEdges_eval]
  constructor
  · rintro ⟨i, hi, sr, hsr, hq⟩
    obtain ⟨ar, har, rfl⟩ := mem_endIdxCode_eval.mp hsr
    obtain ⟨-, hik⟩ := mem_selIdx_eval.mp hi
    have h1 : a = selNode ⟨i, hik⟩ :=
      hcNum_inj ((congrArg Prod.fst hq).trans (hcNum_selNode _ ⟨i, hik⟩).symm)
    have h2 : b = slotNode ar.1 ar.2 :=
      hcNum_inj ((congrArg Prod.snd hq).trans (hcNum_slotNode _ ar.1 ar.2).symm)
    exact List.mem_map.mpr ⟨(⟨i, hik⟩, ar), by simp [selFam, har], by rw [h1, h2]; rfl⟩
  · intro h
    obtain ⟨⟨i, ar⟩, hmem, hab⟩ := List.mem_map.mp h
    obtain ⟨-, har⟩ : (i ∈ List.finRange y.2.2) ∧
        ar ∈ endIdx (goodEdges.eval y) (touchedPositions.eval y) := by
      simpa [selFam] using hmem
    obtain ⟨rfl, rfl⟩ : a = selNode i ∧ b = slotNode ar.1 ar.2 := by
      simp only [selFam, Prod.mk.injEq, eq_comm] at hab
      exact hab
    exact ⟨i.val, mem_selIdx_eval.mpr ⟨Nat.lt_of_lt_of_le i.isLt hk, i.isLt⟩,
      (slotNum ar.1, ar.2.val), mem_endIdxCode_eval.mpr ⟨ar, har, rfl⟩,
      by rw [hcNum_selNode, hcNum_slotNode]⟩

end Cert
end Hardness

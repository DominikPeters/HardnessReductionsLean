import HardnessReductions.Networks.SteinerTree
import HardnessReductions.Sets.ExactCover3

/-!
# EXACT COVER BY 3-SETS → STEINER TREE IN GRAPHS

Garey–Johnson's [ND12]. The gadget is two levels deep: a root, a vertex for
every available 3-set, a vertex for every ground element; the root meets every
3-set, and a 3-set meets each of its three elements. Every edge weighs `1`, the
root and the ground elements are required, and the budget is `4q` for
`|Z| = 3q`.

## Why the budget forces an exact cover

Every weight is `1`, so a subtree costs one less than the number of vertices it
spans (`subtreeWeight_of_weight_one`) and the budget is a bound on that number:
a subtree within budget spans at most `4q + 1` vertices. It must span the root
and all `3q` elements, so it spans at most `q` of the 3-set vertices. And each
element is joined to nothing but the 3-sets containing it, so the 3-sets it
spans *cover* the ground set — whence at least `q` of them. The two bounds meet,
and a `q`-element family of 3-sets covering `3q` elements covers them exactly
(`isExactSetCover_of_sum_card_le`).

Both bounds are counting, not connectivity: the reflection direction never
takes a walk apart beyond its first step, which is all it needs to see that an
element vertex has a 3-set neighbour.

## Only 3-element sets get a vertex

The gadget offers a vertex per available set *of cardinality three*
(`X3CTriple`), not per available set. Sets of other sizes are unusable in the
question already, but a vertex for a large one would break the counting: the
budget bounds how many set vertices a subtree spans, and "`k` sets cover `3q`
elements implies `k ≥ q`" needs every set to have three elements. Dropping them
costs nothing, since the question ignores them.

## The budget on ill-formed instances

`|Z|` need not be a multiple of three, and no branch handles that case: with
`B = 4 * (|Z| / 3)` in truncating division, an instance with `|Z| = 3q + r`,
`r > 0` is a no-instance of both problems, and the *same* arithmetic sees it —
the covering bound then asks for `q + 1` set vertices where the budget affords
`q - r`. The threshold guards the junk, so the reduction is one branch-free
construction (`STYLE.md`, "Guard junk with the threshold").
-/

namespace Hardness

open SimpleGraph

variable {I : ExactCover3Instance}

/-! ## The gadget -/

/-- The available sets the question can use: those with exactly three
elements. -/
abbrev X3CTriple (I : ExactCover3Instance) : Type :=
  {S : Finset I.Z // S ∈ I.sets ∧ S.card = 3}

/-- The gadget's vertices: a root (`none`), one per ground element, one per
available 3-set. -/
abbrev StnVtx (I : ExactCover3Instance) : Type := Option (I.Z ⊕ X3CTriple I)

/-- The gadget's adjacency, before symmetrization: the root meets every
available 3-set, and a 3-set meets each of its elements. -/
def stnRel (I : ExactCover3Instance) : StnVtx I → StnVtx I → Prop
  | none, some (Sum.inr _) => True
  | some (Sum.inr t), some (Sum.inl z) => z ∈ (t : Finset I.Z)
  | _, _ => False

/-- The gadget graph. -/
def stnGraph (I : ExactCover3Instance) : SimpleGraph (StnVtx I) :=
  SimpleGraph.fromRel (stnRel I)

theorem stnGraph_adj {u v : StnVtx I} :
    (stnGraph I).Adj u v ↔ u ≠ v ∧ (stnRel I u v ∨ stnRel I v u) :=
  SimpleGraph.fromRel_adj _ _ _

/-- **Flat inversion of the gadget's relation** (`STYLE.md`, "Eliminating an
inductive family"): the only related pairs are root-to-3-set and
3-set-to-element. Every proof that reads an adjacency of the gadget — in this
file and in the certificate — goes through it. -/
theorem stnRel_inv {u v : StnVtx I} (h : stnRel I u v) :
    (∃ t : X3CTriple I, u = none ∧ v = some (Sum.inr t)) ∨
      ∃ (t : X3CTriple I) (z : I.Z), z ∈ (t : Finset I.Z) ∧
        u = some (Sum.inr t) ∧ v = some (Sum.inl z) := by
  match u, v, h with
  | none, some (Sum.inr t), _ => exact Or.inl ⟨t, rfl, rfl⟩
  | some (Sum.inr t), some (Sum.inl z), hz => exact Or.inr ⟨t, z, hz, rfl, rfl⟩

/-- The root meets every available 3-set. -/
theorem stnGraph_adj_root_set (t : X3CTriple I) :
    (stnGraph I).Adj none (some (Sum.inr t)) :=
  stnGraph_adj.mpr ⟨by simp, Or.inl trivial⟩

/-- A 3-set meets each of its elements. -/
theorem stnGraph_adj_set_elem {t : X3CTriple I} {z : I.Z} (hz : z ∈ (t : Finset I.Z)) :
    (stnGraph I).Adj (some (Sum.inr t)) (some (Sum.inl z)) :=
  stnGraph_adj.mpr ⟨by simp, Or.inl hz⟩

/-- **An element vertex's neighbours are 3-sets containing it.** This is the
only structural fact the reflection direction needs about the gadget. -/
theorem stnGraph_adj_elem_inv {z : I.Z} {v : StnVtx I}
    (h : (stnGraph I).Adj (some (Sum.inl z)) v) :
    ∃ t : X3CTriple I, v = some (Sum.inr t) ∧ z ∈ (t : Finset I.Z) := by
  rcases stnGraph_adj.mp h with ⟨-, hr | hr⟩
  · rcases stnRel_inv hr with ⟨s, h1, h2⟩ | ⟨s, y, hy, h1, h2⟩
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
  · rcases stnRel_inv hr with ⟨s, h1, h2⟩ | ⟨s, y, hy, h1, h2⟩
    · exact absurd h2 (by simp)
    · refine ⟨s, h1, ?_⟩
      have hzy : z = y := by simpa using h2
      rwa [hzy]

/-- The required vertices: the root and every ground element. -/
def stnRequired (I : ExactCover3Instance) : Finset (StnVtx I) :=
  insert none (Finset.univ.image fun z : I.Z ↦ (some (Sum.inl z) : StnVtx I))

theorem mem_stnRequired {v : StnVtx I} :
    v ∈ stnRequired I ↔ v = none ∨ ∃ z : I.Z, v = some (Sum.inl z) := by
  simp [stnRequired, eq_comm]

/-- **The gadget instance**: the two-level graph, unit weights, the root and
the ground elements required, budget `4 * (|Z| / 3)`. -/
def steinerInstance (I : ExactCover3Instance) : SteinerInstance where
  V := StnVtx I
  G := stnGraph I
  w := fun _ ↦ 1
  R := stnRequired I
  B := 4 * (Fintype.card I.Z / 3)

/-! ## The span of a subtree

Both directions describe a set of gadget vertices the same way — the root, some
ground elements, some 3-sets — and both need its size. -/

/-- The vertex set spanned by the root, the elements of `E` and the 3-sets of
`K`. -/
def stnSpan (E : Finset I.Z) (K : Finset (X3CTriple I)) : Finset (StnVtx I) :=
  insert none ((E.image fun z ↦ (some (Sum.inl z) : StnVtx I)) ∪
    (K.image fun t ↦ (some (Sum.inr t) : StnVtx I)))

theorem mem_stnSpan {E : Finset I.Z} {K : Finset (X3CTriple I)} {v : StnVtx I} :
    v ∈ stnSpan E K ↔
      v = none ∨ (∃ z ∈ E, v = some (Sum.inl z)) ∨ ∃ t ∈ K, v = some (Sum.inr t) := by
  simp [stnSpan, eq_comm]

theorem card_stnSpan (E : Finset I.Z) (K : Finset (X3CTriple I)) :
    (stnSpan E K).card = 1 + E.card + K.card := by
  have hdisj : Disjoint (E.image fun z ↦ (some (Sum.inl z) : StnVtx I))
      (K.image fun t ↦ (some (Sum.inr t) : StnVtx I)) := by
    refine Finset.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hv'
    simp at ht
  have hnone : (none : StnVtx I) ∉ (E.image fun z ↦ (some (Sum.inl z) : StnVtx I)) ∪
      (K.image fun t ↦ (some (Sum.inr t) : StnVtx I)) := by
    simp [Finset.mem_union, Finset.mem_image]
  rw [stnSpan, Finset.card_insert_of_notMem hnone, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ fun _ _ h ↦ Sum.inl.inj (Option.some.inj h),
    Finset.card_image_of_injective _ fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)]
  omega

/-! ## Correctness -/

/-- **From a cover to a subtree**: pick a vertex for each set of the cover, span
the root, every element and those, and take any spanning tree of the connected
graph induced there. -/
theorem steinerTree_steinerInstance_of_exactCover3 (I : ExactCover3Instance)
    (h : EXACT_COVER_3 I) : STEINER_TREE (steinerInstance I) := by
  classical
  obtain ⟨C, hCsub, hCcard, hCex⟩ := h
  set K : Finset (X3CTriple I) := Finset.univ.filter fun t ↦ (t : Finset I.Z) ∈ C with hKdef
  have himage : K.image Subtype.val = C := by
    refine Finset.ext fun S ↦ ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hS
      exact (Finset.mem_filter.mp ht).2
    · exact Finset.mem_image.mpr
        ⟨⟨S, hCsub hS, hCcard S hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
  have hKcard : K.card = C.card := by
    rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
  -- the ground set has three elements per set of the cover
  have hsum : 3 * C.card = Fintype.card I.Z := by
    rw [← hCex.sum_card, Finset.sum_congr rfl hCcard, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  set W : Finset (StnVtx I) := stnSpan Finset.univ K with hWdef
  have hWcard : W.card = 4 * K.card + 1 := by
    rw [hWdef, card_stnSpan, Finset.card_univ, ← hsum, hKcard]
    omega
  -- the induced graph on `W` is connected
  have hnoneW : (none : StnVtx I) ∈ W := mem_stnSpan.mpr (Or.inl rfl)
  set H : SimpleGraph {v // v ∈ W} := (stnGraph I).comap Subtype.val with hHdef
  have hroot : ∀ u : {v // v ∈ W}, H.Reachable u ⟨none, hnoneW⟩ := by
    rintro ⟨u, hu⟩
    rcases mem_stnSpan.mp hu with rfl | ⟨z, -, rfl⟩ | ⟨t, ht, rfl⟩
    · rfl
    · obtain ⟨S, hSC, hzS⟩ := hCex.exists_mem z
      set t : X3CTriple I := ⟨S, hCsub hSC, hCcard S hSC⟩ with htdef
      have htK : t ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSC⟩
      have htW : (some (Sum.inr t) : StnVtx I) ∈ W :=
        mem_stnSpan.mpr (Or.inr (Or.inr ⟨t, htK, rfl⟩))
      have h1 : H.Adj ⟨some (Sum.inl z), hu⟩ ⟨some (Sum.inr t), htW⟩ :=
        (stnGraph_adj_set_elem (t := t) hzS).symm
      have h2 : H.Adj (⟨some (Sum.inr t), htW⟩ : {v // v ∈ W}) ⟨none, hnoneW⟩ :=
        (stnGraph_adj_root_set t).symm
      exact h1.reachable.trans h2.reachable
    · exact SimpleGraph.Adj.reachable (stnGraph_adj_root_set t).symm
  have hne : Nonempty {v // v ∈ W} := ⟨⟨none, hnoneW⟩⟩
  have hconn : H.Connected :=
    (SimpleGraph.connected_iff H).mpr ⟨fun u v ↦ (hroot u).trans (hroot v).symm, hne⟩
  obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
  refine ⟨W, T, ?_, fun u v huv ↦ hTle huv, hTtree, ?_⟩
  · intro v hv
    rcases mem_stnRequired.mp hv with rfl | ⟨z, rfl⟩
    · exact hnoneW
    · exact mem_stnSpan.mpr (Or.inr (Or.inl ⟨z, Finset.mem_univ _, rfl⟩))
  · have hwe := subtreeWeight_of_weight_one (x := steinerInstance I) hTtree fun _ _ ↦ rfl
    have hB : (steinerInstance I).B = 4 * K.card := by
      rw [show (steinerInstance I).B = 4 * (Fintype.card I.Z / 3) from rfl, ← hsum, hKcard]
      omega
    -- term mode: the two spellings of the subtree's carrier are defeq but not
    -- syntactic, and `omega` sees two atoms (`STYLE.md`, "Instance mismatches")
    exact Nat.le_of_eq ((Nat.succ_injective (hwe.trans hWcard)).trans hB.symm)

/-- **From a subtree to a cover**: the 3-sets the subtree spans cover the
ground set, and the budget leaves room for no more than `|Z| / 3` of them. -/
theorem exactCover3_of_steinerTree_steinerInstance (I : ExactCover3Instance)
    (h : STEINER_TREE (steinerInstance I)) : EXACT_COVER_3 I := by
  classical
  obtain ⟨W, T, hRW, hTG, hTtree, hwt⟩ := h
  have hweight := subtreeWeight_of_weight_one (x := steinerInstance I) hTtree fun _ _ ↦ rfl
  have hB : (steinerInstance I).B = 4 * (Fintype.card I.Z / 3) := rfl
  have hWle : W.card ≤ 4 * (Fintype.card I.Z / 3) + 1 := by omega
  -- the required vertices lie in `W`
  have hnoneW : (none : StnVtx I) ∈ W := hRW (mem_stnRequired.mpr (Or.inl rfl))
  have helemW : ∀ z : I.Z, (some (Sum.inl z) : StnVtx I) ∈ W :=
    fun z ↦ hRW (mem_stnRequired.mpr (Or.inr ⟨z, rfl⟩))
  -- the 3-sets the subtree spans
  set K : Finset (X3CTriple I) :=
    Finset.univ.filter fun t ↦ (some (Sum.inr t) : StnVtx I) ∈ W with hKdef
  -- every element vertex has a neighbour, and it is a 3-set containing it
  have hcov : ∀ z : I.Z, ∃ t ∈ K, z ∈ (t : Finset I.Z) := by
    intro z
    obtain ⟨p⟩ := hTtree.connected.preconnected
      (⟨some (Sum.inl z), helemW z⟩ : {v // v ∈ W}) ⟨none, hnoneW⟩
    have hnil : ¬ p.Nil :=
      SimpleGraph.Walk.not_nil_of_ne fun hc ↦ by simpa using congrArg Subtype.val hc
    obtain ⟨t, hteq, hzt⟩ := stnGraph_adj_elem_inv (hTG _ _ (p.adj_snd hnil))
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hteq ▸ p.snd.2⟩, hzt⟩
  -- so `W` spans the root, every element and every set of `K`
  have hspan : stnSpan Finset.univ K ⊆ W := by
    intro v hv
    rcases mem_stnSpan.mp hv with rfl | ⟨z, -, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hnoneW
    · exact helemW z
    · exact (Finset.mem_filter.mp ht).2
  have hspancard : 1 + Fintype.card I.Z + K.card ≤ W.card := by
    rw [← Finset.card_univ (α := I.Z), ← card_stnSpan]
    exact Finset.card_le_card hspan
  -- the cover
  set C : Finset (Finset I.Z) := K.image Subtype.val with hCdef
  have hCsub : C ⊆ I.sets := by
    intro S hS
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hS
    exact t.2.1
  have hCcard : ∀ S ∈ C, S.card = 3 := by
    intro S hS
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hS
    exact t.2.2
  have hCcov : ∀ z : I.Z, ∃ S ∈ C, z ∈ S := by
    intro z
    obtain ⟨t, ht, hzt⟩ := hcov z
    exact ⟨t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, hzt⟩
  have hCsum : ∑ S ∈ C, S.card = 3 * C.card := by
    rw [Finset.sum_congr rfl hCcard, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hlower : Fintype.card I.Z ≤ 3 * C.card :=
    hCsum ▸ card_le_sum_card_of_cover hCcov
  have hCK : C.card ≤ K.card := Finset.card_image_le
  refine ⟨C, hCsub, hCcard, isExactSetCover_of_sum_card_le hCcov ?_⟩
  rw [hCsum]
  omega

/-- **EXACT COVER BY 3-SETS reduces to STEINER TREE IN GRAPHS.** -/
def exactCover3ToSteinerTree : EXACT_COVER_3 ⟶ᵣ STEINER_TREE where
  map := steinerInstance
  correct I :=
    ⟨steinerTree_steinerInstance_of_exactCover3 I,
      exactCover3_of_steinerTree_steinerInstance I⟩

end Hardness

import HardnessReductions.Sets.ExactCover3
import HardnessReductions.Sets.Matching3D
import HardnessReductions.Sets.Matching3D.FromSat

/-!
# 3-dimensional matching → exact cover by 3-sets

The reduction is the observation that a 3-dimensional matching problem *is* an
exact cover problem, once the three coordinate sets are merged: take the ground
set to be the disjoint union `W ⊕ X ⊕ Y`, and turn each available triple
`(w, x, y)` into the 3-set `{inl w, inr (inl x), inr (inr y)}`.

Everything hinges on that map being *injective* with genuine 3-sets as values,
which the disjoint union hands over for free: the three elements of
`tripleSet3 t` sit in three different summands, so they are automatically
distinct, and each coordinate of `t` is recoverable from the set as its unique
element in the corresponding summand. Consequently the chosen subfamilies on
the two sides correspond exactly, and "every element of every coordinate is
used once" becomes "every ground element is used once".

The three coordinates are treated uniformly by `isExactCover_filter`, which
abstracts a coordinate into its projection `p` together with the injection `ι`
of that coordinate into the disjoint union; the two hypotheses it needs are
that `ι (p t)` lies in `t`'s 3-set and that nothing else of the shape `ι z`
does.

Note what does *not* have to be checked: that the chosen sets have three
elements is automatic, and no cardinality side condition on `|W|`, `|X|`, `|Y|`
appears anywhere — both problems are stated promise-free
(`Sets/Matching3D.lean`, `Sets/ExactCover3.lean`).
-/

namespace Hardness

namespace Matching3dX3c

variable {W X Y : Type*} [DecidableEq W] [DecidableEq X] [DecidableEq Y]

/-- The 3-set of a triple: its three coordinates, injected into the disjoint
union of the three coordinate sets. -/
def tripleSet3 (t : W × X × Y) : Finset (W ⊕ X ⊕ Y) :=
  {.inl t.1, .inr (.inl t.2.1), .inr (.inr t.2.2)}

/-- Membership in the 3-set of a triple. -/
theorem mem_tripleSet3 (t : W × X × Y) (z : W ⊕ X ⊕ Y) :
    z ∈ tripleSet3 t ↔
      z = .inl t.1 ∨ z = .inr (.inl t.2.1) ∨ z = .inr (.inr t.2.2) := by
  simp [tripleSet3]

/-- The three coordinates land in three different summands, so the 3-set of a
triple really has three elements — the one place the "3" of the target problem
is discharged. -/
theorem card_tripleSet3 (t : W × X × Y) : (tripleSet3 t).card = 3 := by
  rw [tripleSet3, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

/-- Each coordinate is recoverable from the 3-set as its unique element in the
corresponding summand, so the construction loses nothing. -/
theorem tripleSet3_injective :
    Function.Injective (tripleSet3 : W × X × Y → Finset (W ⊕ X ⊕ Y)) := by
  intro t u h
  have h1 : (Sum.inl t.1 : W ⊕ X ⊕ Y) ∈ tripleSet3 u := by
    rw [← h, mem_tripleSet3]; exact Or.inl rfl
  have h2 : (Sum.inr (.inl t.2.1) : W ⊕ X ⊕ Y) ∈ tripleSet3 u := by
    rw [← h, mem_tripleSet3]; exact Or.inr (Or.inl rfl)
  have h3 : (Sum.inr (.inr t.2.2) : W ⊕ X ⊕ Y) ∈ tripleSet3 u := by
    rw [← h, mem_tripleSet3]; exact Or.inr (Or.inr rfl)
  rw [mem_tripleSet3] at h1 h2 h3
  simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

/-! ### The two directions

Both are driven by the correspondence `t ↦ tripleSet3 t` between the chosen
triples and the chosen sets; the backward direction recovers the triples by
filtering the available ones against membership of their 3-set. -/

/-- Forward direction, one coordinate at a time is not needed: the three exact
covers together say precisely that the images of the chosen triples cover the
disjoint union exactly. -/
theorem isExactSetCover_image {M : Finset (W × X × Y)}
    (hW : IsExactCover M (fun t ↦ t.1)) (hX : IsExactCover M (fun t ↦ t.2.1))
    (hY : IsExactCover M (fun t ↦ t.2.2)) :
    IsExactSetCover (M.image tripleSet3) := by
  rw [isExactSetCover_iff]
  refine ⟨?_, ?_⟩
  · rintro (w | u | v)
    · obtain ⟨t, ht, rfl⟩ := hW.exists_mem w
      exact ⟨tripleSet3 t, Finset.mem_image_of_mem _ ht,
        (mem_tripleSet3 t _).mpr (Or.inl rfl)⟩
    · obtain ⟨t, ht, rfl⟩ := hX.exists_mem u
      exact ⟨tripleSet3 t, Finset.mem_image_of_mem _ ht,
        (mem_tripleSet3 t _).mpr (Or.inr (Or.inl rfl))⟩
    · obtain ⟨t, ht, rfl⟩ := hY.exists_mem v
      exact ⟨tripleSet3 t, Finset.mem_image_of_mem _ ht,
        (mem_tripleSet3 t _).mpr (Or.inr (Or.inr rfl))⟩
  · rintro S₁ hS₁ S₂ hS₂ z hz₁ hz₂
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hS₂
    rw [mem_tripleSet3] at hz₁ hz₂
    refine congrArg tripleSet3 ?_
    rcases hz₁ with h₁ | h₁ | h₁ <;> rw [h₁] at hz₂ <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hz₂
    · exact hW.inj ht₁ ht₂ hz₂
    · exact hX.inj ht₁ ht₂ hz₂
    · exact hY.inj ht₁ ht₂ hz₂

/-- Backward direction, uniformly in the coordinate. `p` projects a triple to
the coordinate and `ι` injects that coordinate into the disjoint union; the
hypotheses say that `ι` picks out exactly the `p`-coordinate of a triple's
3-set. Recovering the chosen triples by filtering is what makes this work:
`tripleSet3` is injective, so the filter inverts the image. -/
theorem isExactCover_filter {Z : Type*} {T : Finset (W × X × Y)}
    {C : Finset (Finset (W ⊕ X ⊕ Y))} (hC : C ⊆ T.image tripleSet3)
    (hex : IsExactSetCover C) (p : W × X × Y → Z) (ι : Z → W ⊕ X ⊕ Y)
    (hmem : ∀ t, ι (p t) ∈ tripleSet3 t)
    (hpick : ∀ t z, ι z ∈ tripleSet3 t → p t = z) :
    IsExactCover (T.filter fun t ↦ tripleSet3 t ∈ C) p := by
  classical
  rw [isExactCover_iff]
  refine ⟨fun z ↦ ?_, fun t₁ h₁ t₂ h₂ heq ↦ ?_⟩
  · obtain ⟨S, hSC, hzS⟩ := hex.exists_mem (ι z)
    obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp (hC hSC)
    exact ⟨t, Finset.mem_filter.mpr ⟨htT, hSC⟩, hpick t z hzS⟩
  · obtain ⟨-, hC₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨-, hC₂⟩ := Finset.mem_filter.mp h₂
    refine tripleSet3_injective (hex.eq_of_mem hC₁ hC₂ (hmem t₁) ?_)
    rw [heq]
    exact hmem t₂

/-- **The mathematical content of the reduction**: the available triples admit
a 3-dimensional matching exactly when their 3-sets admit an exact cover of the
disjoint union of the three coordinate sets. -/
theorem exists_matching_iff_exists_exactCover3 (T : Finset (W × X × Y)) :
    (∃ M ⊆ T, IsExactCover M (fun t ↦ t.1) ∧ IsExactCover M (fun t ↦ t.2.1) ∧
        IsExactCover M (fun t ↦ t.2.2)) ↔
      ∃ C ⊆ T.image tripleSet3, (∀ S ∈ C, S.card = 3) ∧ IsExactSetCover C := by
  classical
  constructor
  · rintro ⟨M, hM, hW, hX, hY⟩
    refine ⟨M.image tripleSet3, Finset.image_subset_image hM, ?_,
      isExactSetCover_image hW hX hY⟩
    rintro S hS
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hS
    exact card_tripleSet3 t
  · rintro ⟨C, hC, -, hex⟩
    refine ⟨T.filter fun t ↦ tripleSet3 t ∈ C, Finset.filter_subset _ _,
      isExactCover_filter hC hex _ Sum.inl ?_ ?_,
      isExactCover_filter hC hex _ (fun u ↦ .inr (.inl u)) ?_ ?_,
      isExactCover_filter hC hex _ (fun v ↦ .inr (.inr v)) ?_ ?_⟩
    · exact fun t ↦ (mem_tripleSet3 t _).mpr (Or.inl rfl)
    · intro t z hz
      rcases (mem_tripleSet3 t _).mp hz with h | h | h
      · exact (Sum.inl_injective h).symm
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact fun t ↦ (mem_tripleSet3 t _).mpr (Or.inr (Or.inl rfl))
    · intro t z hz
      rcases (mem_tripleSet3 t _).mp hz with h | h | h
      · exact absurd h (by simp)
      · exact (Sum.inl_injective (Sum.inr_injective h)).symm
      · exact absurd h (by simp)
    · exact fun t ↦ (mem_tripleSet3 t _).mpr (Or.inr (Or.inr rfl))
    · intro t z hz
      rcases (mem_tripleSet3 t _).mp hz with h | h | h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact (Sum.inr_injective (Sum.inr_injective h)).symm

end Matching3dX3c

open Matching3dX3c in
/-- The exact-cover instance built from a 3-dimensional matching instance: the
ground set is the disjoint union of the three coordinate sets, and the
available sets are the 3-sets of the available triples. -/
def matching3DToExactCover3Instance (I : Matching3DInstance) : ExactCover3Instance where
  Z := I.W ⊕ I.X ⊕ I.Y
  sets := I.triples.image tripleSet3

/-- 3-DIMENSIONAL MATCHING reduces to EXACT COVER BY 3-SETS. -/
def matching3DToExactCover3 : MATCHING_3D ⟶ᵣ EXACT_COVER_3 where
  map := matching3DToExactCover3Instance
  correct I := Matching3dX3c.exists_matching_iff_exists_exactCover3 I.triples

/-- SAT reduces to EXACT COVER BY 3-SETS, through 3-dimensional matching. -/
def satToExactCover3 : SAT ⟶ᵣ EXACT_COVER_3 :=
  satToMatching3D.comp matching3DToExactCover3

/-- 3SAT reduces to EXACT COVER BY 3-SETS. -/
def sat3ToExactCover3 : SAT3 ⟶ᵣ EXACT_COVER_3 :=
  sat3ToMatching3D.comp matching3DToExactCover3

end Hardness

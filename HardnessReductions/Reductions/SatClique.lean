import Mathlib.Data.Fintype.Sigma
import HardnessReductions.Problems.Graph
import HardnessReductions.Problems.Sat

/-!
# SAT → Clique

The classic occurrence-graph reduction: vertices are the literal occurrences of
the formula; two occurrences are adjacent iff they lie in *different* clauses
and their literals do not conflict; the clique threshold is the number of
clauses.

The construction (and its correctness proof) works for arbitrary CNF formulas,
not just 3-CNF — clause width only matters for the *size* of the produced
graph, never for correctness. The bounded-width version will arise later by
restricting the source problem.

Fresh vertex names are literal occurrences `CNF.Occ φ`, i.e. dependent pairs
(clause index, position) — the "tagged tuple" pattern.
-/

namespace Hardness

open SimpleGraph

variable {V : Type*}

/-- The clique-reduction graph on the literal occurrences of `φ`: two
occurrences are adjacent iff they lie in different clauses and their literals
do not conflict. -/
def satCliqueGraph (φ : CNF V) : SimpleGraph (CNF.Occ φ) where
  Adj o₁ o₂ := o₁.1 ≠ o₂.1 ∧ ¬(φ.occLit o₁).Conflicts (φ.occLit o₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun c ↦ h.2 c.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance satCliqueGraph.instDecidableRelAdj [DecidableEq V] {φ : CNF V} :
    DecidableRel (satCliqueGraph φ).Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

/-- The assignment extracted from a set of occurrences: `v` is `true` iff some
occurrence in `s` carries the positive literal on `v`. -/
def assignmentOfOccs [DecidableEq V] {φ : CNF V} (s : Finset (CNF.Occ φ)) (v : V) : Bool :=
  decide (∃ o ∈ s, φ.occLit o = ⟨v, true⟩)

/-- Correctness of the SAT → CLIQUE reduction: a CNF formula is satisfiable iff
its occurrence graph has a clique with one vertex per clause. -/
theorem satisfiable_iff_exists_clique (φ : CNF V) :
    φ.Satisfiable ↔
      ∃ s : Finset (CNF.Occ φ), (satCliqueGraph φ).IsClique ↑s ∧ φ.length ≤ s.card := by
  classical
  constructor
  · -- From a satisfying assignment, pick one satisfied literal per clause.
    rintro ⟨σ, hσ⟩
    have hchoice : ∀ i : Fin φ.length, ∃ j : Fin (φ[i.1]'i.isLt).length,
        Literal.Holds σ ((φ[i.1]'i.isLt)[j.1]'j.isLt) := by
      intro i
      obtain ⟨lit, hmem, hholds⟩ := hσ (φ[i.1]'i.isLt) (List.getElem_mem _)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      exact ⟨⟨j, hj⟩, hholds⟩
    choose f hf using hchoice
    refine ⟨Finset.univ.image (fun i ↦ (⟨i, f i⟩ : CNF.Occ φ)), ?_, ?_⟩
    · -- The chosen occurrences form a clique: distinct clauses, and no
      -- conflicts since all chosen literals hold under σ.
      intro o₁ ho₁ o₂ ho₂ hne
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range] at ho₁ ho₂
      obtain ⟨i₁, rfl⟩ := ho₁
      obtain ⟨i₂, rfl⟩ := ho₂
      refine ⟨fun h ↦ hne ?_, Literal.Holds.not_conflicts (hf i₁) (hf i₂)⟩
      exact congrArg (fun i ↦ (⟨i, f i⟩ : CNF.Occ φ)) h
    · -- One vertex per clause.
      have hinj : Function.Injective (fun i ↦ (⟨i, f i⟩ : CNF.Occ φ)) :=
        fun a b hab ↦ congrArg Sigma.fst hab
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · -- From a clique with one vertex per clause, read off an assignment.
    rintro ⟨s, hclique, hcard⟩
    -- The clause-index map is injective on the clique...
    have hinj : Set.InjOn (fun o : CNF.Occ φ ↦ o.1) ↑s := by
      intro o₁ ho₁ o₂ ho₂ heq
      by_contra hne
      exact (hclique ho₁ ho₂ hne).1 heq
    have himg : (s.image (fun o : CNF.Occ φ ↦ o.1)).card = s.card :=
      Finset.card_image_of_injOn hinj
    -- ...so by cardinality it hits every clause.
    have huniv : s.image (fun o : CNF.Occ φ ↦ o.1) = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle := Finset.card_le_univ (s.image (fun o : CNF.Occ φ ↦ o.1))
      simp only [Fintype.card_fin] at hle ⊢
      omega
    -- Every literal occurring in the clique holds under the extracted
    -- assignment: positive ones by construction, negative ones because a
    -- conflicting positive occurrence would be adjacent, hence non-conflicting.
    have hholds : ∀ o ∈ s, Literal.Holds (assignmentOfOccs s) (φ.occLit o) := by
      intro o ho
      change assignmentOfOccs s (φ.occLit o).var = (φ.occLit o).polarity
      cases hpol : (φ.occLit o).polarity with
      | true =>
        apply decide_eq_true
        refine ⟨o, ho, ?_⟩
        rw [← hpol]
      | false =>
        apply decide_eq_false
        rintro ⟨o', ho', heq⟩
        have hpol' : (φ.occLit o').polarity = true := congrArg Literal.polarity heq
        have hne : o' ≠ o := by
          rintro rfl
          rw [hpol] at hpol'
          simp at hpol'
        have hadj := hclique (Finset.mem_coe.mpr ho') (Finset.mem_coe.mpr ho) hne
        have hvar : (φ.occLit o').var = (φ.occLit o).var := by rw [heq]
        have hpol2 : (φ.occLit o').polarity ≠ (φ.occLit o).polarity := by
          rw [hpol', hpol]
          simp
        exact hadj.2 ⟨hvar, hpol2⟩
    refine ⟨assignmentOfOccs s, ?_⟩
    have hclausesat : ∀ i : Fin φ.length,
        Clause.Sat (assignmentOfOccs s) (φ[i.1]'i.isLt) := by
      intro i
      have himem : i ∈ s.image (fun o : CNF.Occ φ ↦ o.1) := by
        rw [huniv]; exact Finset.mem_univ _
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp himem
      exact ⟨φ.occLit o, List.getElem_mem _, hholds o ho⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact hclausesat ⟨i, hi⟩

/-- SAT reduces to CLIQUE. -/
def satToClique : SAT ⟶ᵣ CLIQUE where
  map x := { V := CNF.Occ x.φ, G := satCliqueGraph x.φ, k := x.φ.length }
  correct x := satisfiable_iff_exists_clique x.φ

end Hardness

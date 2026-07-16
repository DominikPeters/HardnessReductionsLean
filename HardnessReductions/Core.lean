import Mathlib.Logic.Basic

/-!
# Decision problems and many-one reductions

The foundational layer of the library: a `Problem` is simply a predicate on an
instance type, and a `Reduction` is a map between instance types together with a
proof that it preserves and reflects membership.

Deliberately absent: any notion of polynomial time. Certification that a
reduction map is computationally tame will be layered on separately (as a
syntactic certificate), so that the mathematical content of reductions can be
developed independently.
-/

namespace Hardness

universe u v w

/-- A decision problem over instances of type `α`: the set of yes-instances,
given as a predicate. -/
def Problem (α : Type u) : Type u := α → Prop

/-- A many-one reduction from `P` to `Q`: a map on instances that preserves and
reflects yes-instances. No resource bound is imposed here. -/
structure Reduction {α : Type u} {β : Type v} (P : Problem α) (Q : Problem β) where
  /-- The underlying map on instances. -/
  map : α → β
  /-- The map preserves and reflects yes-instances. -/
  correct : ∀ x, P x ↔ Q (map x)

@[inherit_doc] infixr:25 " ⟶ᵣ " => Reduction

namespace Reduction

variable {α : Type u} {β : Type v} {γ : Type w}
variable {P : Problem α} {Q : Problem β} {R : Problem γ}

/-- The identity reduction. -/
def id (P : Problem α) : P ⟶ᵣ P := ⟨fun x ↦ x, fun _ ↦ Iff.rfl⟩

/-- Composition of reductions. -/
def comp (r : P ⟶ᵣ Q) (s : Q ⟶ᵣ R) : P ⟶ᵣ R :=
  ⟨fun x ↦ s.map (r.map x), fun x ↦ (r.correct x).trans (s.correct _)⟩

@[simp] theorem comp_map (r : P ⟶ᵣ Q) (s : Q ⟶ᵣ R) (x : α) :
    (r.comp s).map x = s.map (r.map x) := rfl

end Reduction

/-- Pull back a problem along an interpretation map: `P.comap f` is the
problem on `β`-instances whose meaning is given by transporting to `α` via
`f`. Used to define concrete (encoded) versions of abstract problems. -/
def Problem.comap {α : Type u} {β : Type v} (P : Problem α) (f : β → α) : Problem β :=
  fun b ↦ P (f b)

/-- `P ≤ᵣ Q`: there exists a many-one reduction from `P` to `Q`. -/
def Reducible {α : Type u} {β : Type v} (P : Problem α) (Q : Problem β) : Prop :=
  Nonempty (P ⟶ᵣ Q)

@[inherit_doc] infix:50 " ≤ᵣ " => Reducible

theorem Reducible.trans {α : Type u} {β : Type v} {γ : Type w}
    {P : Problem α} {Q : Problem β} {R : Problem γ}
    (h₁ : P ≤ᵣ Q) (h₂ : Q ≤ᵣ R) : P ≤ᵣ R :=
  h₁.elim fun r ↦ h₂.elim fun s ↦ ⟨r.comp s⟩

end Hardness

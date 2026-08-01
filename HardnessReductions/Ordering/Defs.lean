import Mathlib.Data.Fintype.Card
import Mathlib.Order.Basic

/-!
# Ordering instances

The shared instance type of the catalog's *ordering* problems — Garey–Johnson's
miscellaneous section, whose questions ask for a linear arrangement of a finite
set subject to local constraints on triples. BETWEENNESS [MS1] asks that the
middle element of each prescribed triple be arranged between the other two;
CYCLIC ORDERING [MS2] asks a cyclic version of the same data.

## The triples are not asked to be distinct

Garey–Johnson's instance has triples of *distinct* elements. The field here is
a plain list of triples, and the condition on a degenerate triple `(a, b, a)`
is simply never met — an arrangement is a one-to-one map, so nothing lies
strictly between an element and itself. Junk-tolerance is cheaper than a
well-formedness predicate, which the concrete layer would have to re-establish
for every decoded instance; and a problem stated on more instances is a
*stronger* target, so a reduction into it proves at least as much. A gadget
that means to be satisfiable still owes itself distinctness, which is why the
reduction into the entry names its triples' elements by tags that differ
(`Betweenness/FromNae3Sat.lean`).

`DecidableEq` is not a field: nothing in the question computes with equality —
the arrangement is exhibited, not searched for — and a gadget would have to
supply the instance for a type it defines by tagging.
-/

namespace Hardness

/-- An instance of the ordering problems: a finite set together with a
collection of ordered triples of its elements. -/
structure TripleSystemInstance : Type 1 where
  /-- The elements to be arranged. -/
  A : Type
  [fintypeA : Fintype A]
  /-- The prescribed ordered triples. -/
  triples : List (A × A × A)

attribute [instance] TripleSystemInstance.fintypeA

/-- The betweenness condition on one triple, read off an arrangement `f` into
any ordered codomain: the middle element lies strictly between the two others,
in either direction. Stated for an arbitrary `f` because a reduction builds its
arrangement in whatever ordered type is convenient and transports it to the
positions afterwards (`exists_btw_of_key`). -/
def Btw {A K : Type*} [LT K] (f : A → K) (t : A × A × A) : Prop :=
  (f t.1 < f t.2.1 ∧ f t.2.1 < f t.2.2) ∨ (f t.2.2 < f t.2.1 ∧ f t.2.1 < f t.1)

/-- Betweenness is preserved by a strictly monotone change of codomain — which
is how an arrangement built in a convenient ordered type becomes one into the
positions. -/
theorem Btw.comp_strictMono {A K L : Type*} [Preorder K] [Preorder L]
    {f : A → K} {g : K → L} (hg : StrictMono g) {t : A × A × A} (h : Btw f t) :
    Btw (fun a ↦ g (f a)) t :=
  h.imp (fun h ↦ ⟨hg h.1, hg h.2⟩) fun h ↦ ⟨hg h.1, hg h.2⟩

/-- A degenerate triple is never between: the condition asks for a strict
inequality of an element with itself. The lemma a gadget uses to make an
ill-formed input a no-instance without a branch. -/
theorem not_btw_self {A K : Type*} [Preorder K] (f : A → K) (a : A) :
    ¬ Btw f (a, a, a) := by
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (lt_irrefl _)

end Hardness

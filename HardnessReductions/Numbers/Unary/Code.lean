import HardnessReductions.Cert.Language
import HardnessReductions.Numbers.Unary

/-!
# Unary arithmetic, as programs

The program-level surface for unary-encoded numbers (`Numbers/Unary.lean`):
the type `Ty.unary`, derived combinators for building unary values, and one
eval lemma per combinator. Every combinator is a plain `def` over existing
constructors, so cost and size bounds come from the blanket theorem for free;
the eval lemma is the only per-combinator obligation.

## The eval-lemma discipline

Every lemma is phrased through `unaryVal`, never through list structure —
`unaryVal (unaryMul.eval (a, b)) = unaryVal a * unaryVal b` — and the
collection is a simp set. An adequacy proof simps program values down to `ℕ`
expressions and finishes with `omega`/`ring`; the list layer exists only
inside the eval lemmas' one-line proofs.

**Strict rule**: annexes build unary values *only* through this surface, so
the simp set stays complete by construction. A missing operation forces a
sugar addition here (with its `unaryVal` lemma), not an inline drop to raw
list combinators. An override is a recorded decision
(`materials/unary-design-2026-07-21.md`), not an inline workaround.

`unaryConst` is for small fixed gadget literals only — `Code.const` charges
the value's size, so an instance-dependent value must never route through it.
There is deliberately no `natToUnary` in any form: its impossibility is the
theorem `no_binary_to_unary` (`Numbers/Representation.lean`).
-/

namespace Hardness
namespace Cert

/-- Unary numbers at the type level: a unary `n` is a list of length `n`.
Deliberately an `abbrev` of an existing `Ty`, not a new constructor — a new
universe case would cost a case in every engine induction and buy only what
naming discipline already provides. -/
abbrev Ty.unary : Ty := .list .bool

/-- *Count* a list: the unary number whose value is the input's length. The
expected workhorse — gadget numbers arise as counts of input objects. -/
def unaryOfList {τ : Ty} : Code (.list τ) .unary := .listMap (.const .bool true)

/-- Unary addition is append. -/
def unaryAdd : Code (.pair .unary .unary) .unary := .listAppend

/-- Unary multiplication: one copy of the first factor per element of the
second, flattened. -/
def unaryMul : Code (.pair .unary .unary) .unary :=
  .comp (.listMapEnv .fst) .listJoin

/-- The unary `listSum` is literally flatten — the sanity check that the
encoding is right. -/
def unarySum : Code (.list .unary) .unary := .listJoin

/-- A fixed unary literal. For small gadget constants only: `Code.const`
charges the value's size, so this must never carry an instance-dependent
value. -/
def unaryConst {σ : Ty} (n : ℕ) : Code σ .unary :=
  .const .unary (List.replicate n true)

/-- The certified unary → binary direction: read off the length. The reverse
direction is not a program (`no_binary_to_unary`,
`Numbers/Representation.lean`). -/
def unaryToNat : Code .unary .nat := .listLen

/-! ## The eval simp set -/

@[simp] theorem unaryOfList_eval {τ : Ty} (l : List τ.denote) :
    unaryVal (unaryOfList.eval l) = l.length := by
  simp [unaryOfList, unaryVal, Code.eval]

@[simp] theorem unaryAdd_eval (a b : List Bool) :
    unaryVal (unaryAdd.eval (a, b)) = unaryVal a + unaryVal b :=
  List.length_append

@[simp] theorem unaryMul_eval (a b : List Bool) :
    unaryVal (unaryMul.eval (a, b)) = unaryVal a * unaryVal b := by
  simp [unaryMul, unaryVal, Code.eval, Nat.mul_comm]

@[simp] theorem unarySum_eval (L : List (List Bool)) :
    unaryVal (unarySum.eval L) = (L.map unaryVal).sum := by
  simp only [unarySum, unaryVal, Code.eval, List.length_flatten]
  rfl

@[simp] theorem unaryConst_eval {σ : Ty} (n : ℕ) (x : σ.denote) :
    unaryVal ((unaryConst n : Code σ .unary).eval x) = n := by
  simp [unaryConst, unaryVal, Code.eval]

@[simp] theorem unaryToNat_eval (u : List Bool) :
    unaryToNat.eval u = unaryVal u := rfl

/-! ## Exercising the surface -/

example : unaryVal ((unaryConst 3 : Code .nat .unary).eval 17) = 3 := rfl

example :
    unaryVal (unaryMul.eval ([true, false], [true, true, true])) = 6 := rfl

example : -- junk entries are ignored: only the length speaks
    unaryVal (unaryAdd.eval ([false], [false, false])) = 3 := rfl

example : unaryToNat.eval ((unaryOfList (τ := .nat)).eval [5, 8, 13]) = 3 := rfl

end Cert
end Hardness

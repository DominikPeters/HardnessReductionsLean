import HardnessReductions.Logic.Sat.Encoding
import HardnessReductions.Logic.MaxSat.Encoding
import HardnessReductions.Logic.Sat3.FromSat.Adequacy
import HardnessReductions.Logic.Nae3Sat.FromSat3.Adequacy
import HardnessReductions.Logic.OneInThree3Sat.FromSat3.Adequacy
import HardnessReductions.Logic.OneInThree3Sat.Monotone.FromOneInThree3Sat.Certified
import HardnessReductions.Logic.MaxSat.FromSat3.Adequacy

/-!
# Representation: the bundled SAT problems are their concrete encodings

The Logic-domain instalment of the representation theorems (the graph domain's
is `Graph/Representation.lean`, and its module docstring explains what the
triangle is and why the decode direction is definitional). Each concrete
problem is the pullback of its bundled problem along `decodeSat`; this file
supplies the other leg, so that a certified reduction between concrete SAT
problems induces the reduction between the bundled ones.

* `encodeSat` labels each variable by its position in `cnfVars` and reads the
  formula off literal by literal.
* `decodeCNF_encodeSat` is the round trip: decoding the encoding gives back the
  formula, relabeled along `satLabel`. Every invariance lemma of the domain is
  phrased about `CNF.relabel`, so each representation pair below is one
  application of one existing lemma.

## Why the injectivity is only `Set.InjOn`

`SatInstance.V` carries decidable equality but *no finiteness*: a bundled
instance may be a three-clause formula over the reals. There is therefore no
injection `x.V → ℕ` to label with. What saves the encoding is that a formula is
a finite object — only the variables in `cnfVars x.φ` are visible to it, and
those are numbered by their positions. So `satLabel` is defined on all of `x.V`
(it must be, to relabel with) but injective only on `x.φ.vars`, and the domain's
relabeling lemmas were generalized to ask exactly that much:
`CNF.satisfiable_relabel_of_injOn` and `CNF.forall_varOccs_relabel_le`.

This is the substantive difference from the graph domain, where `Fintype` is a
field of the instance and `Fintype.equivFin` numbers everything. It also makes
`encodeSat` *computable*, unlike `encodeGraph`: positions in a list are, where
a choice of bijection out of an abstract `Fintype` is not.
-/

namespace Hardness
namespace Cert

/-! ## The labelling -/

/-- The label of a variable: its position in the list of variables occurring in
the formula, or the dummy slot for a variable that does not occur. Reuses
`varSlot`, built for gadget indexing, for exactly the reason it exists there —
the labelling must be total, and a membership proof must not ride along. -/
def satLabel (x : SatInstance) (v : x.V) : ℕ :=
  (varSlot (cnfVars x.φ) v).1

/-- The labelling separates the variables that occur — all the encoding needs,
and all that is true: everything absent from the formula shares the dummy
label. -/
theorem satLabel_injOn (x : SatInstance) : Set.InjOn (satLabel x) x.φ.vars := by
  intro u hu v hv h
  exact varSlot_inj (mem_cnfVars_iff.mpr hu) (mem_cnfVars_iff.mpr hv)
    (Fin.val_injective h)

/-! ## The encoding map -/

/-- Encode a bundled SAT instance concretely: label every variable by
`satLabel`, keep polarities, keep the clause structure. -/
def encodeSat (x : SatInstance) : SatTy.denote :=
  x.φ.map (List.map fun l ↦ (satLabel x l.var, l.polarity))

/-- **The round trip**: the decoded encoding is the original formula, relabeled
along `satLabel`. This is the shape every invariance lemma of the domain
consumes. -/
theorem decodeCNF_encodeSat (x : SatInstance) :
    decodeCNF (encodeSat x) = x.φ.relabel (satLabel x) := by
  simp only [decodeCNF, encodeSat, CNF.relabel, List.map_map]
  refine List.map_congr_left fun c _ ↦ ?_
  simp [Function.comp_def, litOf, Literal.relabel]

/-- Clause widths survive the encoding: the concrete clause list has one clause
per clause of the formula, of the same length. Both restrictions of the domain
are width conditions, so this is what carries them across. -/
theorem forall_length_encodeSat {P : ℕ → Prop} (x : SatInstance) :
    (∀ c ∈ encodeSat x, P c.length) ↔ ∀ c ∈ x.φ, P c.length := by
  rw [← decodeSat_lengths_iff (P := P), decodeCNF_encodeSat,
    CNF.forall_length_relabel]

/-! ## The representation pairs

One per catalog entry of the domain. The three problems share one instance type
and one encoding — 3SAT and its bounded-occurrence version are `restrict`ions
of SAT — so the pairs differ only in the side condition each has to carry. -/

/-- SAT is faithfully represented by its concrete encoding. -/
def satToConcrete : SAT ⟶ᵣ Concrete.SAT :=
  ⟨encodeSat, fun x ↦ by
    change x.φ.Satisfiable ↔ (decodeCNF (encodeSat x)).Satisfiable
    rw [decodeCNF_encodeSat, CNF.satisfiable_relabel_of_injOn (satLabel_injOn x)]⟩

/-- Concrete SAT interprets back: definitional. -/
def concreteToSat : Concrete.SAT ⟶ᵣ SAT :=
  ⟨decodeSat, fun _ ↦ Iff.rfl⟩

/-- 3SAT is faithfully represented by its concrete encoding: the width
restriction is read off the concrete clause list, which the encoding leaves
clause for clause. -/
def sat3ToConcrete : SAT3 ⟶ᵣ Concrete.SAT3 :=
  ⟨encodeSat, fun x ↦ by
    rw [Concrete.sat3_iff]
    change ((∀ c ∈ x.φ, c.length ≤ 3) ∧ x.φ.Satisfiable) ↔ _
    refine and_congr (forall_length_encodeSat (P := (· ≤ 3)) x).symm ?_
    rw [decodeCNF_encodeSat, CNF.satisfiable_relabel_of_injOn (satLabel_injOn x)]⟩

/-- Concrete 3SAT interprets back: definitional. -/
def concreteToSat3 : Concrete.SAT3 ⟶ᵣ SAT3 :=
  ⟨decodeSat, fun _ ↦ Iff.rfl⟩

/-- Bounded-occurrence 3SAT is faithfully represented by its concrete encoding:
the width window transfers as for 3SAT, and the occurrence bound because the
labelling separates the occurring variables in both directions. -/
def sat3Occ3ToConcrete : SAT3_OCC3 ⟶ᵣ Concrete.SAT3_OCC3 :=
  ⟨encodeSat, fun x ↦ by
    rw [Concrete.sat3occ3_iff]
    change (((∀ c ∈ x.φ, 2 ≤ c.length ∧ c.length ≤ 3)
      ∧ ∀ v, x.φ.varOccs v ≤ 3) ∧ x.φ.Satisfiable) ↔ _
    refine and_congr (and_congr
      (forall_length_encodeSat (P := fun m ↦ 2 ≤ m ∧ m ≤ 3) x).symm ?_) ?_
    · rw [decodeCNF_encodeSat]
      exact (CNF.forall_varOccs_relabel_le (satLabel_injOn x) 3).symm
    · rw [decodeCNF_encodeSat,
        CNF.satisfiable_relabel_of_injOn (satLabel_injOn x)]⟩

/-- Concrete bounded-occurrence 3SAT interprets back: definitional. -/
def concreteToSat3Occ3 : Concrete.SAT3_OCC3 ⟶ᵣ SAT3_OCC3 :=
  ⟨decodeSat, fun _ ↦ Iff.rfl⟩

/-! ## NAE3SAT -/

/-- NAE3SAT is faithfully represented by its concrete encoding. The same
encode function once more, and the same labelling lemma: what changes is only
the question asked of the formula, so all that is needed is the not-all-equal
transport lemma in place of the plain one. -/
def nae3SatToConcrete : NAE_SAT3 ⟶ᵣ Concrete.NAE_SAT3 :=
  ⟨encodeSat, fun x ↦ by
    rw [Concrete.nae3Sat_iff]
    change ((∀ c ∈ x.φ, c.length = 3) ∧ x.φ.NaeSatisfiable) ↔ _
    refine and_congr (forall_length_encodeSat (P := (· = 3)) x).symm ?_
    rw [decodeCNF_encodeSat,
      CNF.naeSatisfiable_relabel_of_injOn (satLabel_injOn x)]⟩

/-- Concrete NAE3SAT interprets back: definitional. -/
def concreteToNae3Sat : Concrete.NAE_SAT3 ⟶ᵣ NAE_SAT3 :=
  ⟨decodeSat, fun _ ↦ Iff.rfl⟩

/-! ## ONE-IN-THREE 3SAT -/

/-- ONE-IN-THREE 3SAT is faithfully represented by its concrete encoding: the
third question asked of a formula, transported by the third of the domain's
relabeling lemmas. -/
def oneInThree3SatToConcrete : ONE_IN_THREE_SAT3 ⟶ᵣ Concrete.ONE_IN_THREE_SAT3 :=
  ⟨encodeSat, fun x ↦ by
    rw [Concrete.oneInThree3Sat_iff]
    change ((∀ c ∈ x.φ, c.length = 3) ∧ x.φ.OneSatisfiable) ↔ _
    refine and_congr (forall_length_encodeSat (P := (· = 3)) x).symm ?_
    rw [decodeCNF_encodeSat,
      CNF.oneSatisfiable_relabel_of_injOn (satLabel_injOn x)]⟩

/-- Concrete ONE-IN-THREE 3SAT interprets back: definitional. -/
def concreteToOneInThree3Sat : Concrete.ONE_IN_THREE_SAT3 ⟶ᵣ ONE_IN_THREE_SAT3 :=
  ⟨decodeSat, fun _ ↦ Iff.rfl⟩

/-- MONOTONE ONE-IN-THREE 3SAT is faithfully represented by its concrete
encoding: the restriction is a condition on polarities, which the encoding
copies bit for bit. -/
def monotoneOneInThree3SatToConcrete :
    MONOTONE_ONE_IN_THREE_SAT3 ⟶ᵣ Concrete.MONOTONE_ONE_IN_THREE_SAT3 :=
  ⟨encodeSat, fun x ↦ by
    rw [Concrete.monotoneOneInThree3Sat_iff]
    change (x.φ.Positive ∧ (∀ c ∈ x.φ, c.length = 3) ∧ x.φ.OneSatisfiable) ↔ _
    refine and_congr ?_ (and_congr (forall_length_encodeSat (P := (· = 3)) x).symm ?_)
    · rw [← decodeSat_positive_iff, decodeCNF_encodeSat, CNF.positive_relabel]
    · rw [decodeCNF_encodeSat,
        CNF.oneSatisfiable_relabel_of_injOn (satLabel_injOn x)]⟩

/-- Concrete MONOTONE ONE-IN-THREE 3SAT interprets back: definitional. -/
def concreteToMonotoneOneInThree3Sat :
    Concrete.MONOTONE_ONE_IN_THREE_SAT3 ⟶ᵣ MONOTONE_ONE_IN_THREE_SAT3 :=
  ⟨decodeSat, fun _ ↦ Iff.rfl⟩

/-! ## MAX 2SAT

The counting entry needs one thing the others did not: the encode direction has
to preserve a *number*, not merely the existence of a witness. It comes out the
same length, because `CNF.maxSatAtLeast_relabel_of_injOn` was proved to exactly
the shape `satLabel_injOn` supplies — the labelling separates the occurring
variables, and the count sees nothing else. -/

/-- Encode a bundled MAX SAT instance: encode the formula, keep the threshold. -/
def encodeMaxSat (x : SatThresholdInstance) : MaxSatTy.denote :=
  (encodeSat x.toSat, x.k)

/-- MAX 2SAT is faithfully represented by its concrete encoding. -/
def maxSat2ToConcrete : MAX_2SAT ⟶ᵣ Concrete.MAX_2SAT :=
  ⟨encodeMaxSat, fun x ↦ by
    rw [Concrete.maxSat2_iff]
    change ((∀ c ∈ x.toSat.φ, c.length ≤ 2) ∧ x.toSat.φ.MaxSatAtLeast x.k) ↔ _
    refine and_congr (forall_length_encodeSat (P := (· ≤ 2)) x.toSat).symm ?_
    change _ ↔ (decodeCNF (encodeSat x.toSat)).MaxSatAtLeast x.k
    rw [decodeCNF_encodeSat,
      CNF.maxSatAtLeast_relabel_of_injOn (satLabel_injOn x.toSat)]⟩

/-- Concrete MAX 2SAT interprets back: definitional. -/
def concreteToMaxSat2 : Concrete.MAX_2SAT ⟶ᵣ MAX_2SAT :=
  ⟨decodeMaxSat, fun _ ↦ Iff.rfl⟩

/-! ## The loop, closed -/

/-- The payoff of the representation pairs: the abstract SAT → 3SAT reduction,
recovered from the certified clause-splitting program by composing through the
representation — no appeal to the mathematical-layer reduction. A decoder that
collapsed instances could not support this, since encode-then-decode has to
reproduce every bundled formula up to relabeling. -/
example : SAT ⟶ᵣ SAT3 :=
  satToConcrete.comp (split3Certified.toReduction.comp concreteToSat3)

/-- The abstract 3SAT → NAE3SAT reduction, recovered from the certified
gadget program the same way. -/
example : SAT3 ⟶ᵣ NAE_SAT3 :=
  sat3ToConcrete.comp (naeCertified.toReduction.comp concreteToNae3Sat)

/-- The abstract 3SAT → ONE-IN-THREE 3SAT reduction, recovered from the
certified chain program. -/
example : SAT3 ⟶ᵣ ONE_IN_THREE_SAT3 :=
  sat3ToConcrete.comp (oneCertified.toReduction.comp concreteToOneInThree3Sat)

/-- The abstract ONE-IN-THREE 3SAT → MONOTONE ONE-IN-THREE 3SAT reduction,
recovered the same way. -/
example : ONE_IN_THREE_SAT3 ⟶ᵣ MONOTONE_ONE_IN_THREE_SAT3 :=
  oneInThree3SatToConcrete.comp
    (monoCertified.toReduction.comp concreteToMonotoneOneInThree3Sat)

/-- The abstract 3SAT → MAX 2SAT reduction, recovered the same way — here the
round trip carries a *count* rather than the existence
of a witness. -/
example : SAT3 ⟶ᵣ MAX_2SAT :=
  sat3ToConcrete.comp (sat3ToMaxSat2Certified.toReduction.comp concreteToMaxSat2)

end Cert
end Hardness

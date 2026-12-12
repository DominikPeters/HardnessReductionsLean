import HardnessReductions.Sets.SetSplitting.Uniform3
import HardnessReductions.Sets.Encoding
import HardnessReductions.Sets.Matching3D.Encoding
import HardnessReductions.Sets.ExactCover3.Encoding
import HardnessReductions.Sets.ExactCover3.FromMatching3D.Certified
import HardnessReductions.Sets.SetCover.FromVertexCover.Certified
import HardnessReductions.Sets.SetSplitting.FromNae3Sat.Adequacy
import HardnessReductions.Logic.Representation
import HardnessReductions.Graph.Representation

/-!
# Representation: the bundled set problems are their concrete encodings

The `Sets/` instalment of the representation theorems (`Graph/Representation.lean`
explains the triangle and why the decode direction is definitional). The domain
has four instance types, but three encodings:

* `encodeSetSystem`, serving SET COVER, HITTING SET and SET PACKING, which
  share one instance type and ask three questions of it — and SET SPLITTING
  too, whose thresholdless instance rides the same encoding with a junk
  threshold, forgotten again on the way back;
* `encodeMatching3D` for 3-DIMENSIONAL MATCHING;
* `encodeExactCover3` for EXACT COVER BY 3-SETS.

Each numbers the ground elements with `Fintype.equivFin` and rebuilds the
family as index data, as `encodeGraph` numbers vertices; each is noncomputable
for the same reason, and cost is charged on the concrete side only.

## The one encoding that is not onto

`encodeExactCover3` deliberately *drops* every available set whose cardinality
is not three. It has no choice — a concrete instance names an available set by
three element indices, so nothing else is expressible — and it costs nothing,
because the question asks for a cover by 3-sets and a set of any other size is
never usable. `exactCover3_iff_of_equiv_card3` is that argument, and it is the
design choice at the head of `Sets/ExactCover3.lean` (the `card = 3` condition
lives in the question, not on the instance type) collecting its interest: had
the promise been imposed on instances, this domain would need a well-formedness
predicate here instead of a theorem.
-/

namespace Hardness
namespace Cert

/-! ## Set systems

One encoding for the four questions asked of a set system. Family *positions*
are already the abstract instance's own naming, so only the ground set is
renumbered; the family list keeps its order and its length. -/

/-- Encode a bundled set system: number the ground elements by
`Fintype.equivFin`, list each family set as the list of its elements' numbers,
pass the threshold through. Element labels are irrelevant under the decoding —
only the length of the element list matters — so the list is a run of zeros. -/
noncomputable def encodeSetSystem (x : SetSystemInstance) : SetSystemTy.denote :=
  (List.replicate (Fintype.card x.U) 0,
    (x.family.map fun S ↦ S.toList.map fun u ↦ (Fintype.equivFin x.U u : ℕ),
      x.k))

theorem length_encodeSetSystem_elems (x : SetSystemInstance) :
    (encodeSetSystem x).1.length = Fintype.card x.U := by
  simp [encodeSetSystem]

/-- The ground-element bijection underlying the encoding. -/
noncomputable def setSystemEquiv (x : SetSystemInstance) :
    x.U ≃ Fin (encodeSetSystem x).1.length :=
  (Fintype.equivFin x.U).trans (finCongr (length_encodeSetSystem_elems x).symm)

@[simp] theorem setSystemEquiv_val (x : SetSystemInstance) (u : x.U) :
    (setSystemEquiv x u : ℕ) = (Fintype.equivFin x.U u : ℕ) := rfl

/-- The family keeps its length: positions are preserved on the nose, so no
reindexing of the *selection* is needed beyond `finCongr`. -/
theorem length_encodeSetSystem_family (x : SetSystemInstance) :
    x.family.length = (decodeSetSystem (encodeSetSystem x)).family.length := by
  rw [decodeSetSystem_family_length]
  simp [encodeSetSystem]

/-- **The round trip**: membership in a family set is membership in the decoded
family set at the same position, across `setSystemEquiv`. Both length proofs
are taken as arguments, so the statement applies whatever proof term the
invariance lemma happens to carry. -/
theorem mem_encodeSetSystem_family (x : SetSystemInstance) (i : ℕ)
    (hi : i < x.family.length)
    (hi' : i < (decodeSetSystem (encodeSetSystem x)).family.length) (u : x.U) :
    u ∈ x.family[i]'hi ↔
      setSystemEquiv x u ∈ (decodeSetSystem (encodeSetSystem x)).family[i]'hi' := by
  have hix : i < (encodeSetSystem x).2.1.length := by
    rw [← decodeSetSystem_family_length]; exact hi'
  -- `(decodeSetSystem _).U` is only *definitionally* `Fin _`, so the goal
  -- produced by the decoder lemma is not type-correct at the transparency
  -- `rw` unifies at; get to a plain list membership by `exact` instead.
  have hfil : setSystemEquiv x u ∈ (decodeSetSystem (encodeSetSystem x)).family[i]'hi'
      ↔ (setSystemEquiv x u : ℕ) ∈ (encodeSetSystem x).2.1[i]'hix := by
    rw [decodeSetSystem_family_getElem]
    exact mem_univ_filter_mem_list _ _
  have hget : (encodeSetSystem x).2.1[i]'hix
      = (x.family[i]'hi).toList.map fun v ↦ (Fintype.equivFin x.U v : ℕ) :=
    List.getElem_map _
  rw [hfil, hget, setSystemEquiv_val, List.mem_map]
  constructor
  · exact fun h ↦ ⟨u, Finset.mem_toList.mpr h, rfl⟩
  · rintro ⟨v, hv, hvu⟩
    have hvu' : v = u := (Fintype.equivFin x.U).injective (Fin.val_injective hvu)
    exact hvu' ▸ Finset.mem_toList.mp hv

/-! ### The representation pairs of the set-system family -/

/-- SET COVER is faithfully represented by its concrete encoding. -/
noncomputable def setCoverToConcrete : SET_COVER ⟶ᵣ Concrete.SET_COVER :=
  ⟨encodeSetSystem, fun x ↦ exists_setCover_iff_of_equiv (setSystemEquiv x)
    (length_encodeSetSystem_family x)
    (fun i hi u ↦ mem_encodeSetSystem_family x i hi _ u) x.k⟩

/-- Concrete SET COVER interprets back: definitional. -/
def concreteToSetCover : Concrete.SET_COVER ⟶ᵣ SET_COVER :=
  ⟨decodeSetSystem, fun _ ↦ Iff.rfl⟩

/-- HITTING SET is faithfully represented by its concrete encoding. -/
noncomputable def hittingSetToConcrete : HITTING_SET ⟶ᵣ Concrete.HITTING_SET :=
  ⟨encodeSetSystem, fun x ↦ exists_hittingSet_iff_of_equiv (setSystemEquiv x)
    (length_encodeSetSystem_family x)
    (fun i hi u ↦ mem_encodeSetSystem_family x i hi _ u) x.k⟩

/-- Concrete HITTING SET interprets back: definitional. -/
def concreteToHittingSet : Concrete.HITTING_SET ⟶ᵣ HITTING_SET :=
  ⟨decodeSetSystem, fun _ ↦ Iff.rfl⟩

/-- SET PACKING is faithfully represented by its concrete encoding. -/
noncomputable def setPackingToConcrete : SET_PACKING ⟶ᵣ Concrete.SET_PACKING :=
  ⟨encodeSetSystem, fun x ↦ exists_setPacking_iff_of_equiv (setSystemEquiv x)
    (length_encodeSetSystem_family x)
    (fun i hi u ↦ mem_encodeSetSystem_family x i hi _ u) x.k⟩

/-- Concrete SET PACKING interprets back: definitional. -/
def concreteToSetPacking : Concrete.SET_PACKING ⟶ᵣ SET_PACKING :=
  ⟨decodeSetSystem, fun _ ↦ Iff.rfl⟩

/-- SET SPLITTING is faithfully represented by its concrete encoding. Its
instance carries no threshold, so the encoding supplies a junk one — `0` — and
the decode direction forgets it again; that this is faithful is exactly what
the pair says. -/
noncomputable def setSplittingToConcrete : SET_SPLITTING ⟶ᵣ Concrete.SET_SPLITTING :=
  ⟨fun x ↦ encodeSetSystem (x.withThreshold 0), fun x ↦
    exists_splitting_iff_of_equiv (setSystemEquiv (x.withThreshold 0))
      (length_encodeSetSystem_family (x.withThreshold 0))
      fun i hi u ↦ mem_encodeSetSystem_family (x.withThreshold 0) i hi _ u⟩

/-- Concrete SET SPLITTING interprets back: definitional. -/
def concreteToSetSplitting : Concrete.SET_SPLITTING ⟶ᵣ SET_SPLITTING :=
  ⟨fun y ↦ (decodeSetSystem y).forgetThreshold, fun _ ↦ Iff.rfl⟩

/-- The round trip through the shared set-system representation preserves
every cardinality restriction, since it preserves the members set by set. -/
theorem forall_card_encodeSetFamily (x : SetFamilyInstance) (P : ℕ → Prop) :
    (∀ A ∈ x.family, P A.card) ↔
      ∀ A ∈ (decodeSetSystem (encodeSetSystem (x.withThreshold 0))).family, P A.card :=
  forall_family_card_iff_of_equiv (setSystemEquiv (x.withThreshold 0))
    (length_encodeSetSystem_family (x.withThreshold 0))
    (fun i hi u ↦ mem_encodeSetSystem_family (x.withThreshold 0) i hi _ u) P

/-- SET SPLITTING on triples is faithfully represented by the shared encoding. -/
noncomputable def setSplitting3ToConcrete : SET_SPLITTING3 ⟶ᵣ Concrete.SET_SPLITTING3 :=
  ⟨setSplittingToConcrete.map, fun x ↦ and_congr
    (forall_card_encodeSetFamily x (· = 3)) (setSplittingToConcrete.correct x)⟩

/-- Decoding forgets the threshold, but never the cardinality restriction. -/
def concreteToSetSplitting3 : Concrete.SET_SPLITTING3 ⟶ᵣ SET_SPLITTING3 :=
  ⟨concreteToSetSplitting.map, fun _ ↦ Iff.rfl⟩

/-- The same encoding also serves the intermediate restriction. -/
noncomputable def setSplittingLe3ToConcrete : SET_SPLITTING_LE3 ⟶ᵣ Concrete.SET_SPLITTING_LE3 :=
  ⟨setSplittingToConcrete.map, fun x ↦ and_congr
    (forall_card_encodeSetFamily x (· ≤ 3)) (setSplittingToConcrete.correct x)⟩

/-- Concrete SET SPLITTING on sets of size at most three interprets back. -/
def concreteToSetSplittingLe3 : Concrete.SET_SPLITTING_LE3 ⟶ᵣ SET_SPLITTING_LE3 :=
  ⟨concreteToSetSplitting.map, fun _ ↦ Iff.rfl⟩

/-! ## 3-dimensional matching

Three coordinate sets, so three numberings; the triples are a `Finset`, and
the encoding lists them. Every bundled instance is reached: any set of triples
is expressible as a list of index triples. -/

/-- Encode a bundled 3DM instance: number each coordinate set by
`Fintype.equivFin` and list the available triples as triples of numbers. -/
noncomputable def encodeMatching3D (I : Matching3DInstance) : Matching3DTy.denote :=
  (List.replicate (Fintype.card I.W) 0,
    (List.replicate (Fintype.card I.X) 0,
      (List.replicate (Fintype.card I.Y) 0,
        I.triples.toList.map fun t ↦
          ((Fintype.equivFin I.W t.1 : ℕ),
            ((Fintype.equivFin I.X t.2.1 : ℕ),
              (Fintype.equivFin I.Y t.2.2 : ℕ))))))

theorem length_encodeMatching3D_w (I : Matching3DInstance) :
    (encodeMatching3D I).1.length = Fintype.card I.W := by
  simp [encodeMatching3D]

theorem length_encodeMatching3D_x (I : Matching3DInstance) :
    (encodeMatching3D I).2.1.length = Fintype.card I.X := by
  simp [encodeMatching3D]

theorem length_encodeMatching3D_y (I : Matching3DInstance) :
    (encodeMatching3D I).2.2.1.length = Fintype.card I.Y := by
  simp [encodeMatching3D]

/-- The first coordinate's bijection. -/
noncomputable def m3dEquivW (I : Matching3DInstance) :
    I.W ≃ Fin (encodeMatching3D I).1.length :=
  (Fintype.equivFin I.W).trans (finCongr (length_encodeMatching3D_w I).symm)

/-- The second coordinate's bijection. -/
noncomputable def m3dEquivX (I : Matching3DInstance) :
    I.X ≃ Fin (encodeMatching3D I).2.1.length :=
  (Fintype.equivFin I.X).trans (finCongr (length_encodeMatching3D_x I).symm)

/-- The third coordinate's bijection. -/
noncomputable def m3dEquivY (I : Matching3DInstance) :
    I.Y ≃ Fin (encodeMatching3D I).2.2.1.length :=
  (Fintype.equivFin I.Y).trans (finCongr (length_encodeMatching3D_y I).symm)

/-- **The round trip**: a triple is available exactly when the triple of its
elements' numbers is available in the decoded encoding. -/
theorem mem_encodeMatching3D_triples (I : Matching3DInstance)
    (t : I.W × I.X × I.Y) :
    t ∈ I.triples ↔
      (m3dEquivW I t.1, m3dEquivX I t.2.1, m3dEquivY I t.2.2)
        ∈ (decodeMatching3D (encodeMatching3D I)).triples := by
  rw [mem_decodeMatching3D_triples]
  have hlist : (encodeMatching3D I).2.2.2 = I.triples.toList.map fun s ↦
      ((Fintype.equivFin I.W s.1 : ℕ),
        ((Fintype.equivFin I.X s.2.1 : ℕ),
          (Fintype.equivFin I.Y s.2.2 : ℕ))) := rfl
  rw [hlist, List.mem_map]
  constructor
  · exact fun h ↦ ⟨t, Finset.mem_toList.mpr h, rfl⟩
  · rintro ⟨⟨w, x, y⟩, hs, hst⟩
    simp only [Prod.mk.injEq] at hst
    obtain ⟨h1, h2, h3⟩ := hst
    obtain rfl : w = t.1 := (Fintype.equivFin I.W).injective (Fin.val_injective h1)
    obtain rfl : x = t.2.1 := (Fintype.equivFin I.X).injective (Fin.val_injective h2)
    obtain rfl : y = t.2.2 := (Fintype.equivFin I.Y).injective (Fin.val_injective h3)
    exact Finset.mem_toList.mp hs

/-- 3-DIMENSIONAL MATCHING is faithfully represented by its concrete
encoding. -/
noncomputable def matching3DToConcrete : MATCHING_3D ⟶ᵣ Concrete.MATCHING_3D :=
  ⟨encodeMatching3D, fun I ↦ matching3D_iff_of_equiv (m3dEquivW I) (m3dEquivX I)
    (m3dEquivY I) (mem_encodeMatching3D_triples I)⟩

/-- Concrete 3-DIMENSIONAL MATCHING interprets back: definitional. -/
def concreteToMatching3D : Concrete.MATCHING_3D ⟶ᵣ MATCHING_3D :=
  ⟨decodeMatching3D, fun _ ↦ Iff.rfl⟩

/-! ## Exact cover by 3-sets

The encoding that is not onto: an available set is named by three element
indices, so only the 3-element sets survive, and `exactCover3_iff_of_equiv_card3`
is what makes losing the others free. -/

/-- The first three entries of a list of labels, as a triple. Only ever applied
to lists of length three, where it loses nothing. -/
def triple3 (l : List ℕ) : ℕ × ℕ × ℕ :=
  (l.headI, l.tail.headI, l.tail.tail.headI)

/-- Encode a bundled X3C instance: number the ground elements by
`Fintype.equivFin`, and name each available *3-element* set by the three
numbers of its elements. Sets of any other size are dropped — they cannot be
named, and no cover can use them. -/
noncomputable def encodeExactCover3 (I : ExactCover3Instance) :
    ExactCover3Ty.denote :=
  (List.replicate (Fintype.card I.Z) 0,
    (I.sets.filter fun S ↦ S.card = 3).toList.map fun S ↦
      triple3 (S.toList.map fun z ↦ (Fintype.equivFin I.Z z : ℕ)))

theorem length_encodeExactCover3_elems (I : ExactCover3Instance) :
    (encodeExactCover3 I).1.length = Fintype.card I.Z := by
  simp [encodeExactCover3]

/-- The ground-element bijection underlying the encoding. -/
noncomputable def x3cEquiv (I : ExactCover3Instance) :
    I.Z ≃ Fin (encodeExactCover3 I).1.length :=
  (Fintype.equivFin I.Z).trans (finCongr (length_encodeExactCover3_elems I).symm)

@[simp] theorem x3cEquiv_val (I : ExactCover3Instance) (z : I.Z) :
    (x3cEquiv I z : ℕ) = (Fintype.equivFin I.Z z : ℕ) := rfl

/-- A 3-element set is recovered from its three numbers: decoding the triple
gives back the set, renumbered. -/
theorem decodeSet3_triple3 (I : ExactCover3Instance) {S : Finset I.Z}
    (hS : S.card = 3) :
    (decodeSet3 (triple3 (S.toList.map fun z ↦ (Fintype.equivFin I.Z z : ℕ)))
        : Finset (Fin (encodeExactCover3 I).1.length))
      = S.image (x3cEquiv I) := by
  obtain ⟨z₁, z₂, z₃, hlist⟩ :=
    List.length_eq_three.mp (by rw [Finset.length_toList, hS])
  have hmem : ∀ z : I.Z, z ∈ S ↔ z = z₁ ∨ z = z₂ ∨ z = z₃ := by
    intro z
    rw [← Finset.mem_toList, hlist]
    simp
  have htrip : triple3 (S.toList.map fun z ↦ (Fintype.equivFin I.Z z : ℕ))
      = ((Fintype.equivFin I.Z z₁ : ℕ),
          ((Fintype.equivFin I.Z z₂ : ℕ), (Fintype.equivFin I.Z z₃ : ℕ))) := by
    rw [hlist]; rfl
  ext j
  rw [mem_decodeSet3, htrip, Finset.mem_image]
  constructor
  · rintro (h | h | h)
    · exact ⟨z₁, (hmem z₁).mpr (Or.inl rfl), Fin.val_injective h.symm⟩
    · exact ⟨z₂, (hmem z₂).mpr (Or.inr (Or.inl rfl)), Fin.val_injective h.symm⟩
    · exact ⟨z₃, (hmem z₃).mpr (Or.inr (Or.inr rfl)), Fin.val_injective h.symm⟩
  · rintro ⟨z, hz, rfl⟩
    rcases (hmem z).mp hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- **The round trip**, on the sets that matter: a 3-element set is available
exactly when its renumbering is available in the decoded encoding. Nothing is
claimed of sets of other sizes, and nothing needs to be. -/
theorem mem_encodeExactCover3_sets (I : ExactCover3Instance) (S : Finset I.Z)
    (hS : S.card = 3) :
    S ∈ I.sets ↔
      S.image (x3cEquiv I) ∈ (decodeExactCover3 (encodeExactCover3 I)).sets := by
  rw [mem_decodeExactCover3_sets]
  have hlist : (encodeExactCover3 I).2
      = (I.sets.filter fun T ↦ T.card = 3).toList.map fun T ↦
          triple3 (T.toList.map fun z ↦ (Fintype.equivFin I.Z z : ℕ)) := rfl
  rw [hlist]
  constructor
  · intro h
    exact ⟨_, List.mem_map.mpr ⟨S,
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨h, hS⟩), rfl⟩,
      decodeSet3_triple3 I hS⟩
  · rintro ⟨t, ht, hdec⟩
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hTsets, hTcard⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hT)
    rw [decodeSet3_triple3 I hTcard] at hdec
    obtain rfl : T = S := Finset.image_injective (x3cEquiv I).injective hdec
    exact hTsets

/-- EXACT COVER BY 3-SETS is faithfully represented by its concrete
encoding. -/
noncomputable def exactCover3ToConcrete :
    EXACT_COVER_3 ⟶ᵣ Concrete.EXACT_COVER_3 :=
  ⟨encodeExactCover3, fun I ↦
    exactCover3_iff_of_equiv_card3 (x3cEquiv I) (mem_encodeExactCover3_sets I)⟩

/-- Concrete EXACT COVER BY 3-SETS interprets back: definitional. -/
def concreteToExactCover3 : Concrete.EXACT_COVER_3 ⟶ᵣ EXACT_COVER_3 :=
  ⟨decodeExactCover3, fun _ ↦ Iff.rfl⟩

/-! ## The loop, closed

Both payoffs of the domain's representation pairs. The first stays inside
`Sets/`; the second crosses domains, which is the point — the representation
theorems of two domains compose, so a certified reduction proves hardness of
the *bundled* target from the *bundled* source with nothing else in between. -/

/-- The abstract 3DM → X3C reduction, recovered from the certified program. -/
noncomputable example : MATCHING_3D ⟶ᵣ EXACT_COVER_3 :=
  matching3DToConcrete.comp
    (m3dToX3cCertified.toReduction.comp concreteToExactCover3)

/-- The abstract VERTEX COVER → SET COVER reduction, recovered from the
certified program by composing the graph domain's representation with this
domain's. -/
noncomputable example : VERTEX_COVER ⟶ᵣ SET_COVER :=
  vertexCoverToConcrete.comp
    (vcToSetCoverCertified.toReduction.comp concreteToSetCover)

/-- The abstract NAE3SAT → SET SPLITTING reduction, recovered the same way
across the logic domain's representation. -/
noncomputable example : NAE_SAT3 ⟶ᵣ SET_SPLITTING :=
  nae3SatToConcrete.comp
    (nae3SatToSetSplittingCertified.toReduction.comp concreteToSetSplitting)

end Cert
end Hardness

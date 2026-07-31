import HardnessReductions.Cert.Numbering
import HardnessReductions.Networks.SteinerTree.FromExactCover3.Code

/-!
# The X3C → STEINER TREE certificate

The adequacy of `steinerCode`: the decoded emitted instance is the gadget of
`Networks/SteinerTree/FromExactCover3.lean`, up to the renaming that sends a
gadget vertex to its position.

## Naming the gadget's vertices

The gadget's vertex type is `Option (Z ⊕ X3CTriple)` — a root, the ground
elements, the available 3-sets — and the emitted vertex list is laid out in
exactly that order, so the numbering is read off the kit:
`Numbering.option (Numbering.sum (Numbering.fin n) (Numbering.ofEquiv …))`.

The one block that is not a `Fin` is the 3-sets. The bijection onto positions
of the program's canonical list is the content of this file's first half:

* a canonical triple names a 3-set (`card_decodeSet3_eq_three`);
* distinct canonical triples name distinct 3-sets (`canonTriple_inj`);
* every available 3-set is named by a canonical triple — the sorted form of any
  triple naming it, which is canonical *because* the set has three elements
  (`canonical_of_card_three`, whose contrapositive is a `card ≤ 2` bound).

Sorting is what makes the middle claim true and the last one possible, and
`card ≤ 2` is the only arithmetic here that is not `omega`: it maps the decoded
set injectively into an explicit pair of numbers.

## Reading the emitted edges

Every emitted weight is `1`, so the decoder's lookup is `1` on any key it finds
and the uniqueness hypothesis of `weightOf_eq_of_mem` is free. The forward
adjacency direction and the weight agreement are then the *same* lemma —
`emitted_of_adj`, "an adjacency of the gadget is an emitted key" — read twice.
-/

namespace Hardness
namespace Cert

open SimpleGraph SteinerCode

namespace SteinerCode

/-! ## Canonical triples name 3-sets -/

variable {n : ℕ}

/-- The set named by an in-range triple, explicitly. -/
theorem decodeSet3_eq_triple {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    (decodeSet3 (a, b, c) : Finset (Fin n)) = {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} := by
  ext z
  rw [mem_decodeSet3]
  simp [Fin.ext_iff]

/-- A strictly increasing in-range triple names a 3-set. -/
theorem card_decodeSet3_eq_three {a b c : ℕ} (hab : a < b) (hbc : b < c) (hcn : c < n) :
    (decodeSet3 (a, b, c) : Finset (Fin n)).card = 3 := by
  rw [decodeSet3_eq_triple (show a < n by omega) (show b < n by omega) hcn]
  refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
    simp only [ne_eq, Fin.mk.injEq] <;> omega

/-- A triple whose decoded set is caught between two numbers names at most two
positions. The `card = 3` test of the question therefore *reflects*
canonicity. -/
theorem card_decodeSet3_le_two {t : ℕ × ℕ × ℕ} {p q : ℕ}
    (h : ∀ v : Fin n, v ∈ (decodeSet3 t : Finset (Fin n)) → (v : ℕ) = p ∨ (v : ℕ) = q) :
    (decodeSet3 t : Finset (Fin n)).card ≤ 2 := by
  refine le_trans (Finset.card_le_card_of_injOn (t := ({p, q} : Finset ℕ))
    (fun v ↦ (v : ℕ)) (fun v hv ↦ ?_) (fun a _ b _ hab ↦ Fin.val_injective hab)) ?_
  · exact Finset.mem_insert.mpr ((h v hv).imp id Finset.mem_singleton.mpr)
  · exact (Finset.card_insert_le _ _).trans (by simp)

/-- **Canonicity, reflected**: a sorted triple naming a 3-set is strictly
increasing and in range. -/
theorem canonical_of_card_three {t : ℕ × ℕ × ℕ}
    (hle : t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)
    (hcard : (decodeSet3 t : Finset (Fin n)).card = 3) :
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n := by
  obtain ⟨a, b, c⟩ := t
  simp only at hle ⊢
  have hab : a ≠ b := by
    intro hab
    have := card_decodeSet3_le_two (n := n) (t := (a, b, c)) (p := a) (q := c) fun v hv ↦ by
      rcases (mem_decodeSet3 _ v).mp hv with h | h | h
      · exact Or.inl h
      · exact Or.inl (h.trans hab.symm)
      · exact Or.inr h
    omega
  have hbc : b ≠ c := by
    intro hbc
    have := card_decodeSet3_le_two (n := n) (t := (a, b, c)) (p := a) (q := b) fun v hv ↦ by
      rcases (mem_decodeSet3 _ v).mp hv with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (h.trans hbc.symm)
    omega
  have hcn : c < n := by
    by_contra hcon
    have := card_decodeSet3_le_two (n := n) (t := (a, b, c)) (p := a) (q := b) fun v hv ↦ by
      rcases (mem_decodeSet3 _ v).mp hv with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ v.isLt) (by omega)
    omega
  exact ⟨by omega, by omega, hcn⟩

/-- **Distinct canonical triples name distinct 3-sets.** -/
theorem canonTriple_inj {t u : ℕ × ℕ × ℕ}
    (ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n)
    (hu : u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧ u.2.2 < n)
    (h : (decodeSet3 t : Finset (Fin n)) = decodeSet3 u) : t = u := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := u
  simp only at ht hu ⊢
  have key : ∀ v : ℕ, ∀ hv : v < n,
      (v = a ∨ v = b ∨ v = c) ↔ (v = a' ∨ v = b' ∨ v = c') := by
    intro v hv
    have hz := Finset.ext_iff.mp h ⟨v, hv⟩
    rw [mem_decodeSet3, mem_decodeSet3] at hz
    exact hz
  have h1 := (key a (by omega)).mp (Or.inl rfl)
  have h2 := (key b (by omega)).mp (Or.inr (Or.inl rfl))
  have h3 := (key c (by omega)).mp (Or.inr (Or.inr rfl))
  have h4 := (key a' (by omega)).mpr (Or.inl rfl)
  have h5 := (key b' (by omega)).mpr (Or.inr (Or.inl rfl))
  have h6 := (key c' (by omega)).mpr (Or.inr (Or.inr rfl))
  simp only [Prod.mk.injEq]
  omega

/-! ## The 3-set block of the numbering -/

variable (x : ExactCover3Ty.denote)

/-- The 3-set named by the `i`-th canonical triple. -/
def setOfCanon (i : Fin (canonSets x).length) : X3CTriple (decodeExactCover3 x) :=
  ⟨decodeSet3 (canonSets x)[i], by
    have hmem := (mem_canonSets x (canonSets x)[i]).mp (List.getElem_mem i.isLt)
    obtain ⟨⟨u, hu, hsu⟩, hlt⟩ := hmem
    refine ⟨(mem_decodeExactCover3_sets x _).mpr ⟨u, hu, ?_⟩, ?_⟩
    · refine Finset.ext fun z ↦ ?_
      rw [mem_decodeSet3, mem_decodeSet3, ← hsu, mem_sortTriple]
    · obtain ⟨h1, h2, h3⟩ := hlt
      exact card_decodeSet3_eq_three h1 h2 h3⟩

theorem setOfCanon_val (i : Fin (canonSets x).length) :
    (setOfCanon x i).val = decodeSet3 (canonSets x)[i] := rfl

theorem setOfCanon_bijective : Function.Bijective (setOfCanon x) := by
  constructor
  · intro i j hij
    have hi := ((mem_canonSets x (canonSets x)[i]).mp (List.getElem_mem i.isLt)).2
    have hj := ((mem_canonSets x (canonSets x)[j]).mp (List.getElem_mem j.isLt)).2
    have heq : (canonSets x)[i.val] = (canonSets x)[j.val] :=
      canonTriple_inj hi hj (congrArg Subtype.val hij)
    exact Fin.ext ((nodup_canonSets x).getElem_inj_iff.mp heq)
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨u, hu, rfl⟩ := (mem_decodeExactCover3_sets x S).mp hS
    have hsame : (decodeSet3 (sortTriple u) : Finset (Fin x.1.length)) = decodeSet3 u :=
      Finset.ext fun z ↦ by rw [mem_decodeSet3, mem_decodeSet3, mem_sortTriple]
    have hcanon : (sortTriple u).1 < (sortTriple u).2.1 ∧
        (sortTriple u).2.1 < (sortTriple u).2.2 ∧ (sortTriple u).2.2 < x.1.length :=
      canonical_of_card_three (sortTriple_le u) (by rw [hsame]; exact hcard)
    have hmem : sortTriple u ∈ canonSets x :=
      (mem_canonSets x _).mpr ⟨⟨u, hu, rfl⟩, hcanon⟩
    obtain ⟨i, hilt, hi⟩ := List.getElem_of_mem hmem
    refine ⟨⟨i, hilt⟩, Subtype.ext ?_⟩
    rw [setOfCanon_val]
    exact (congrArg decodeSet3 hi).trans hsame

/-- The available 3-sets of the decoded instance, numbered by positions of the
program's canonical list. -/
noncomputable def setEquiv : X3CTriple (decodeExactCover3 x) ≃ Fin (canonSets x).length :=
  (Equiv.ofBijective _ (setOfCanon_bijective x)).symm

theorem setEquiv_symm (i : Fin (canonSets x).length) : (setEquiv x).symm i = setOfCanon x i :=
  rfl

/-- **The layout**: the root, then the ground elements, then the 3-sets — the
order the program emits them in. -/
noncomputable def stnNum : Numbering (StnVtx (decodeExactCover3 x)) :=
  Numbering.option (Numbering.sum (Numbering.fin x.1.length) (Numbering.ofEquiv (setEquiv x)))

@[simp] theorem stnNum_none : (stnNum x).num none = 0 := rfl

@[simp] theorem stnNum_elem (z : (decodeExactCover3 x).Z) :
    (stnNum x).num (some (Sum.inl z)) = Fin.val z + 1 := rfl

@[simp] theorem stnNum_set (S : X3CTriple (decodeExactCover3 x)) :
    (stnNum x).num (some (Sum.inr S)) = x.1.length + (setEquiv x S).val + 1 := rfl

@[simp] theorem stnNum_size :
    (stnNum x).size = x.1.length + (canonSets x).length + 1 := rfl

/-! ## The emitted edges -/

theorem mem_edgesCode_eval (r : (ℕ × ℕ) × ℕ) :
    r ∈ edgesCode.eval x ↔
      ∃ q ∈ (canonSets x).zipIdx, r ∈ edgeBlockOf x.1.length q := by
  rw [edgesCode_eval, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hr⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hL
    exact ⟨q, hq, hr⟩
  · rintro ⟨q, hq, hr⟩
    exact ⟨_, List.mem_map_of_mem hq, hr⟩

/-- Every emitted weight is `1`, so the decoder's lookup never has to be
disambiguated. -/
theorem weight_of_mem_edgesCode {r : (ℕ × ℕ) × ℕ} (hr : r ∈ edgesCode.eval x) : r.2 = 1 := by
  obtain ⟨_, -, hq⟩ := (mem_edgesCode_eval x r).mp hr
  simp only [edgeBlockOf, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> rfl

/-- The emitted key of a pair of vertices carries weight `1`. -/
theorem weightOf_emitted {p : ℕ × ℕ} (hp : (p, 1) ∈ edgesCode.eval x) :
    weightOf (edgesCode.eval x) p = 1 :=
  weightOf_eq_of_mem hp fun _ hq _ ↦ weight_of_mem_edgesCode x hq

/-- The `i`-th canonical triple, paired with `i`, is an entry of the enumerated
list — the shape `mem_edgesCode_eval` asks for. -/
theorem mem_zipIdx_canonSets (i : Fin (canonSets x).length) :
    ((canonSets x)[i], i.val) ∈ (canonSets x).zipIdx := by
  have h : (canonSets x).zipIdx[i.val]'(by simp) = ((canonSets x)[i], i.val) := by
    simp [List.getElem_zipIdx]
  exact h ▸ List.getElem_mem _


/-- An entry of the enumerated canonical list is the list's entry at its
index. -/
theorem zipIdx_canonSets_eq {q : (ℕ × ℕ × ℕ) × ℕ} (hq : q ∈ (canonSets x).zipIdx) :
    ∃ h : q.2 < (canonSets x).length, (canonSets x)[q.2] = q.1 := by
  rw [List.mem_zipIdx_iff_getElem?] at hq
  exact List.getElem?_eq_some_iff.mp hq

theorem mem_edge_root (i : Fin (canonSets x).length) :
    ((0, x.1.length + i.val + 1), 1) ∈ edgesCode.eval x := by
  refine (mem_edgesCode_eval x _).mpr ⟨((canonSets x)[i], i.val), mem_zipIdx_canonSets x i, ?_⟩
  rw [show x.1.length + i.val + 1 = 1 + x.1.length + i.val from by omega]
  exact List.mem_cons_self ..

theorem mem_edge_elem (i : Fin (canonSets x).length) (c : ℕ)
    (hc : c = (canonSets x)[i].1 ∨ c = (canonSets x)[i].2.1 ∨ c = (canonSets x)[i].2.2) :
    ((c + 1, x.1.length + i.val + 1), 1) ∈ edgesCode.eval x := by
  refine (mem_edgesCode_eval x _).mpr ⟨((canonSets x)[i], i.val), mem_zipIdx_canonSets x i, ?_⟩
  rw [show c + 1 = 1 + c from by omega,
    show x.1.length + i.val + 1 = 1 + x.1.length + i.val from by omega]
  rcases hc with rfl | rfl | rfl
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-! ## The numbering against the emitted instance -/

theorem setEquiv_setOfCanon (i : Fin (canonSets x).length) :
    setEquiv x (setOfCanon x i) = i :=
  (Equiv.ofBijective _ (setOfCanon_bijective x)).symm_apply_apply i

theorem setEquiv_apply_val (S : X3CTriple (decodeExactCover3 x)) :
    S.val = decodeSet3 (canonSets x)[setEquiv x S] := by
  conv_lhs => rw [← (setEquiv x).symm_apply_apply S]
  rw [setEquiv_symm, setOfCanon_val]

/-- The components of a canonical triple are positions. -/
theorem canonSets_lt (i : Fin (canonSets x).length) :
    (canonSets x)[i].1 < x.1.length ∧ (canonSets x)[i].2.1 < x.1.length ∧
      (canonSets x)[i].2.2 < x.1.length := by
  obtain ⟨-, h1, h2, h3⟩ := (mem_canonSets x (canonSets x)[i]).mp (List.getElem_mem i.isLt)
  exact ⟨by omega, by omega, h3⟩

/-- **An adjacency of the gadget is an emitted key**, at weight `1`. Both the
forward adjacency direction and the weight agreement read this lemma. -/
theorem emitted_of_adj {a b : StnVtx (decodeExactCover3 x)}
    (h : (stnGraph (decodeExactCover3 x)).Adj a b) :
    ((min ((stnNum x).num a) ((stnNum x).num b),
      max ((stnNum x).num a) ((stnNum x).num b)), 1) ∈ edgesCode.eval x := by
  have key : ∀ u v : StnVtx (decodeExactCover3 x), stnRel (decodeExactCover3 x) u v →
      ((min ((stnNum x).num u) ((stnNum x).num v),
        max ((stnNum x).num u) ((stnNum x).num v)), 1) ∈ edgesCode.eval x := by
    intro u v huv
    rcases stnRel_inv huv with ⟨S, rfl, rfl⟩ | ⟨S, z, hzS, rfl, rfl⟩
    · have hmin : min ((stnNum x).num (none : StnVtx (decodeExactCover3 x)))
          ((stnNum x).num (some (Sum.inr S))) = 0 := by simp
      have hmax : max ((stnNum x).num (none : StnVtx (decodeExactCover3 x)))
          ((stnNum x).num (some (Sum.inr S))) = x.1.length + (setEquiv x S).val + 1 := by simp
      rw [hmin, hmax]
      exact mem_edge_root x (setEquiv x S)
    · have hz : Fin.val z < x.1.length := Fin.isLt z
      have hmin : min ((stnNum x).num (some (Sum.inr S))) ((stnNum x).num (some (Sum.inl z)))
          = Fin.val z + 1 := by simp only [stnNum_set, stnNum_elem]; omega
      have hmax : max ((stnNum x).num (some (Sum.inr S))) ((stnNum x).num (some (Sum.inl z)))
          = x.1.length + (setEquiv x S).val + 1 := by
        simp only [stnNum_set, stnNum_elem]; omega
      rw [hmin, hmax]
      refine mem_edge_elem x (setEquiv x S) (Fin.val z) ?_
      have := (mem_decodeSet3 (canonSets x)[setEquiv x S] z).mp (setEquiv_apply_val x S ▸ hzS)
      exact this
  rcases stnGraph_adj.mp h with ⟨-, hr | hr⟩
  · exact key a b hr
  · rw [Nat.min_comm, Nat.max_comm]
    exact key b a hr

/-- **An emitted key is an adjacency of the gadget**: the layout's three ranges
identify which kind of vertex each number names, and `num_inj` recovers it. -/
theorem adj_of_mem_keys {a b : StnVtx (decodeExactCover3 x)}
    (hmem : ((stnNum x).num a, (stnNum x).num b) ∈ (edgesCode.eval x).map Prod.fst) :
    (stnGraph (decodeExactCover3 x)).Adj a b := by
  obtain ⟨r, hr, hrp⟩ := List.mem_map.mp hmem
  obtain ⟨q, hq, hqb⟩ := (mem_edgesCode_eval x r).mp hr
  obtain ⟨hilt, hqi⟩ := zipIdx_canonSets_eq x hq
  set i : Fin (canonSets x).length := ⟨q.2, hilt⟩ with hidef
  have hti : (canonSets x)[i] = q.1 := hqi
  have hlt := canonSets_lt x i
  rw [hti] at hlt
  have hset : (stnNum x).num (some (Sum.inr (setOfCanon x i))) = x.1.length + q.2 + 1 := by
    rw [stnNum_set, setEquiv_setOfCanon]
  -- the second endpoint of every emitted key is the 3-set at position `q.2`
  have hb : (stnNum x).num b = 1 + x.1.length + q.2 → b = some (Sum.inr (setOfCanon x i)) :=
    fun hbv ↦ (stnNum x).num_inj (by rw [hbv, hset]; omega)
  -- an element endpoint names the position it is numbered by
  have helem : ∀ c : ℕ, (c = q.1.1 ∨ c = q.1.2.1 ∨ c = q.1.2.2) →
      (stnNum x).num a = 1 + c → (stnNum x).num b = 1 + x.1.length + q.2 →
      (stnGraph (decodeExactCover3 x)).Adj a b := by
    intro c hc hva hvb
    have hcn : c < x.1.length := by rcases hc with rfl | rfl | rfl
                                    · exact hlt.1
                                    · exact hlt.2.1
                                    · exact hlt.2.2
    obtain ⟨z, hzv⟩ : ∃ z : (decodeExactCover3 x).Z, Fin.val z = c := ⟨⟨c, hcn⟩, rfl⟩
    have ha : a = some (Sum.inl z) :=
      (stnNum x).num_inj (by rw [hva, stnNum_elem, hzv]; omega)
    rw [ha, hb hvb]
    refine (stnGraph_adj_set_elem (t := setOfCanon x i) (z := z) ?_).symm
    rw [setOfCanon_val]
    exact (mem_decodeSet3 _ z).mpr (by rw [hzv, hti]; exact hc)
  simp only [edgeBlockOf, List.mem_cons, List.not_mem_nil, or_false] at hqb
  rcases hqb with rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq] at hrp <;> obtain ⟨hva, hvb⟩ := hrp
  · have ha : a = none := (stnNum x).num_inj (by rw [stnNum_none]; omega)
    rw [ha, hb hvb.symm]
    exact stnGraph_adj_root_set _
  · exact helem q.1.1 (Or.inl rfl) hva.symm hvb.symm
  · exact helem q.1.2.1 (Or.inr (Or.inl rfl)) hva.symm hvb.symm
  · exact helem q.1.2.2 (Or.inr (Or.inr rfl)) hva.symm hvb.symm

/-! ## Adequacy -/

/-- The gadget's vertices, as positions of the emitted vertex list. -/
noncomputable def stnEquiv :
    StnVtx (decodeExactCover3 x) ≃ Fin (steinerCode.eval x).1.length :=
  (stnNum x).equivFin.trans
    (finCongr ((stnNum_size x).trans (length_verticesCode_eval x).symm))

@[simp] theorem stnEquiv_val (v : StnVtx (decodeExactCover3 x)) :
    ((stnEquiv x v : Fin (steinerCode.eval x).1.length) : ℕ) = (stnNum x).num v := rfl

theorem adj_correspondence (a b : StnVtx (decodeExactCover3 x)) :
    (stnGraph (decodeExactCover3 x)).Adj a b ↔
      (decodeSteiner (steinerCode.eval x)).G.Adj (stnEquiv x a) (stnEquiv x b) := by
  rw [decodeSteiner_adj]
  constructor
  · intro h
    refine ⟨fun hc ↦ h.ne ((stnEquiv x).injective hc), ?_⟩
    have hkey := List.mem_map_of_mem (f := Prod.fst) (emitted_of_adj x h)
    rcases le_total ((stnNum x).num a) ((stnNum x).num b) with hle | hle
    · exact Or.inl (by rwa [Nat.min_eq_left hle, Nat.max_eq_right hle] at hkey)
    · exact Or.inr (by rwa [Nat.min_eq_right hle, Nat.max_eq_left hle] at hkey)
  · rintro ⟨-, hm | hm⟩
    · exact adj_of_mem_keys x hm
    · exact (adj_of_mem_keys x hm).symm

theorem w_correspondence (s : Sym2 (StnVtx (decodeExactCover3 x)))
    (hs : s ∈ (stnGraph (decodeExactCover3 x)).edgeSet) :
    (steinerInstance (decodeExactCover3 x)).w s
      = (decodeSteiner (steinerCode.eval x)).w (Sym2.map (stnEquiv x) s) := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, decodeSteiner_w]
    exact (weightOf_emitted x (emitted_of_adj x hs)).symm

theorem R_correspondence (v : StnVtx (decodeExactCover3 x)) :
    v ∈ (steinerInstance (decodeExactCover3 x)).R ↔
      stnEquiv x v ∈ (decodeSteiner (steinerCode.eval x)).R := by
  rw [mem_decodeSteiner_R, show (steinerCode.eval x).2.2.1 =
    0 :: (List.range x.1.length).map (fun j ↦ 1 + j) from requiredCode_eval x, stnEquiv_val]
  have hR : v ∈ (steinerInstance (decodeExactCover3 x)).R ↔
      (v = none ∨ ∃ z : (decodeExactCover3 x).Z, v = some (Sum.inl z)) := mem_stnRequired
  rw [hR]
  constructor
  · rintro (rfl | ⟨z, rfl⟩)
    · exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨Fin.val z, List.mem_range.mpr (Fin.isLt z), ?_⟩)
      rw [stnNum_elem]
      omega
  · intro h
    rcases List.mem_cons.mp h with h0 | h1
    · exact Or.inl ((stnNum x).num_inj (h0.trans (stnNum_none x).symm))
    · obtain ⟨j, hj, hjv⟩ := List.mem_map.mp h1
      refine Or.inr ⟨⟨j, List.mem_range.mp hj⟩, (stnNum x).num_inj ?_⟩
      rw [stnNum_elem]
      change (stnNum x).num v = j + 1
      omega

theorem B_correspondence :
    (steinerInstance (decodeExactCover3 x)).B = (decodeSteiner (steinerCode.eval x)).B := by
  change 4 * (Fintype.card (decodeExactCover3 x).Z / 3) = (steinerCode.eval x).2.2.2
  rw [show Fintype.card (decodeExactCover3 x).Z = x.1.length from Fintype.card_fin _]
  exact (budgetCode_eval x).symm

end SteinerCode

/-- **The certificate is adequate**: the decoded emitted instance is the gadget
of `FromExactCover3.lean`, renamed along the layout. -/
theorem steinerCode_correct (x : ExactCover3Ty.denote) :
    Concrete.EXACT_COVER_3 x ↔ Concrete.STEINER_TREE (steinerCode.eval x) :=
  Iff.trans
    ⟨steinerTree_steinerInstance_of_exactCover3 _, exactCover3_of_steinerTree_steinerInstance _⟩
    (steinerTree_iff_of_equiv (stnEquiv x) (adj_correspondence x) (w_correspondence x)
      (R_correspondence x) (B_correspondence x))

/-- **EXACT COVER BY 3-SETS reduces to STEINER TREE IN GRAPHS, certifiedly.** -/
def exactCover3ToSteinerTreeCertified :
    CertifiedReduction Concrete.EXACT_COVER_3 Concrete.STEINER_TREE where
  code := steinerCode
  correct := steinerCode_correct

example : Concrete.EXACT_COVER_3 ⟶ᵣ Concrete.STEINER_TREE :=
  exactCover3ToSteinerTreeCertified.toReduction

end Cert
end Hardness

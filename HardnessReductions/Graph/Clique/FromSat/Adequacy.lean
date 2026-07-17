import Mathlib.Algebra.BigOperators.Fin
import HardnessReductions.Cert.Bridge
import HardnessReductions.Graph.Clique.FromSat
import HardnessReductions.Graph.Clique.FromSat.Code

/-!
# Adequacy of the SAT → Clique program

The certified reduction `Concrete.SAT ⟶ Concrete.CLIQUE`: the program
`satToCliqueCode` is a correct reduction with respect to the decoded semantics.
The proof transfers the abstract theorem `satisfiable_iff_exists_clique` across
the bijection between literal occurrences `CNF.Occ φ` and positions of the
occurrence list the program produces (`finSigmaFinEquiv`).
-/

namespace Hardness
namespace Cert

open SatCliqueCode

/-! ## Spec lemmas: the program's evaluation as plain list operations -/

/-- The clause blocks of the occurrence list: for each clause (in order), its
literals tagged with the clause index. -/
def occsBlocks (x : SatTy.denote) : List (List OccTy.denote) :=
  x.zipIdx.map fun p ↦ p.1.map fun l ↦ (p.2, l)

/-- The occurrence list produced by `occs`: the literals of each clause tagged
with the clause index, in clause-by-clause order. -/
def occsList (x : SatTy.denote) : List OccTy.denote :=
  (occsBlocks x).flatten

theorem occs_eval (x : SatTy.denote) : occs.eval x = occsList x := rfl

theorem edges_eval (l : List OccTy.denote) :
    edges.eval l =
      (((Code.cross (σ := EOccTy) (τ := EOccTy)).eval (l.zipIdx, l.zipIdx)).filter
        fun q ↦ adjacent.eval q).map fun q ↦ (q.1.2, q.2.2) := rfl

theorem satToCliqueCode_eval (x : SatTy.denote) :
    satToCliqueCode.eval x =
      ((occsList x).map fun _ ↦ 0, (edges.eval (occsList x), x.length)) := rfl

/-! ## Membership characterizations -/

theorem boolNe_eval_true (a b : Bool) : Code.boolNe.eval (a, b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> simp [Code.boolNe, Code.eval]

/-- The adjacency test, decoded to a proposition: different clause indices and
non-conflicting literals. -/
theorem adjacent_eval_true (p q : EOccTy.denote) :
    adjacent.eval (p, q) = true ↔
      p.1.1 ≠ q.1.1 ∧ ¬(p.1.2.1 = q.1.2.1 ∧ p.1.2.2 ≠ q.1.2.2) := by
  have h : adjacent.eval (p, q) =
      ((!decide (p.1.1 = q.1.1)) &&
        !(decide (p.1.2.1 = q.1.2.1) && Code.boolNe.eval (p.1.2.2, q.1.2.2))) := rfl
  rw [h]
  rcases Bool.eq_false_or_eq_true (Code.boolNe.eval (p.1.2.2, q.1.2.2)) with hb | hb <;>
    · have hbiff := boolNe_eval_true p.1.2.2 q.1.2.2
      rw [hb] at hbiff ⊢
      simp [← hbiff]

/-- Membership in the derived Cartesian-product combinator. -/
theorem mem_cross_eval {σ τ : Ty} (l₁ : List σ.denote) (l₂ : List τ.denote)
    (q : (Ty.pair σ τ).denote) :
    q ∈ (Code.cross (σ := σ) (τ := τ)).eval (l₁, l₂) ↔ q.1 ∈ l₁ ∧ q.2 ∈ l₂ := by
  have h : (Code.cross (σ := σ) (τ := τ)).eval (l₁, l₂) =
      (l₁.map fun a ↦ l₂.map fun b ↦ (a, b)).flatten := rfl
  rw [h, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hq⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hL
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact ⟨ha, hb⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨l₂.map fun b ↦ (q.1, b), List.mem_map_of_mem h₁,
      List.mem_map_of_mem h₂⟩

/-- Membership in the produced edge list: `(a, b)` is an edge iff positions
`a` and `b` of the occurrence list hold occurrences of distinct clauses whose
literals do not conflict. -/
theorem mem_edges_eval {l : List OccTy.denote} {a b : ℕ} :
    (a, b) ∈ edges.eval l ↔
      ∃ o₁ o₂ : OccTy.denote, l[a]? = some o₁ ∧ l[b]? = some o₂ ∧
        o₁.1 ≠ o₂.1 ∧ ¬(o₁.2.1 = o₂.2.1 ∧ o₁.2.2 ≠ o₂.2.2) := by
  rw [edges_eval, List.mem_map]
  constructor
  · rintro ⟨q, hq, heq⟩
    rw [List.mem_filter] at hq
    obtain ⟨hmem, hadj⟩ := hq
    rw [mem_cross_eval] at hmem
    obtain ⟨h₁, h₂⟩ := hmem
    rw [List.mem_zipIdx_iff_getElem?] at h₁ h₂
    have ha : q.1.2 = a := congrArg Prod.fst heq
    have hb : q.2.2 = b := congrArg Prod.snd heq
    have hadj' := (adjacent_eval_true q.1 q.2).mp hadj
    exact ⟨q.1.1, q.2.1, ha ▸ h₁, hb ▸ h₂, hadj'⟩
  · rintro ⟨o₁, o₂, h₁, h₂, hcond⟩
    refine ⟨((o₁, a), (o₂, b)), ?_, rfl⟩
    rw [List.mem_filter, mem_cross_eval]
    refine ⟨⟨?_, ?_⟩, (adjacent_eval_true (o₁, a) (o₂, b)).mpr hcond⟩
    · rw [List.mem_zipIdx_iff_getElem?]; exact h₁
    · rw [List.mem_zipIdx_iff_getElem?]; exact h₂

/-! ## Indexing a flattened list of lists -/

/-- Position `(∑ lengths before i) + j` of a flattened list of lists holds the
`j`-th element of the `i`-th block. -/
theorem flatten_getElem?_sum_take {α : Type*} :
    ∀ (L : List (List α)) (i : ℕ) (hi : i < L.length) (j : ℕ)
      (hj : j < (L[i]'hi).length),
      L.flatten[((L.map List.length).take i).sum + j]? = some ((L[i]'hi)[j]'hj) := by
  intro L
  induction L with
  | nil => intro i hi; exact absurd hi (by simp)
  | cons c L ih =>
    intro i hi j hj
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hj ⊢
      simp only [List.map_cons, List.take_zero, List.sum_nil, Nat.zero_add,
        List.flatten_cons]
      rw [List.getElem?_append_left hj]
      exact List.getElem?_eq_getElem hj
    | succ i' =>
      simp only [List.getElem_cons_succ] at hj ⊢
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatten_cons]
      rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ih i' (Nat.lt_of_succ_lt_succ (by simpa using hi)) j hj

/-- The sum of an initial segment of a list of naturals, as a `Fin` sum (the
shape produced by `finSigmaFinEquiv_apply`). -/
theorem sum_take_eq_sum_fin :
    ∀ (n : ℕ) (l : List ℕ) (hn : n ≤ l.length),
      (l.take n).sum = ∑ k : Fin n, l[k.val]'(Nat.lt_of_lt_of_le k.isLt hn) := by
  intro n
  induction n with
  | zero => intro l _; simp
  | succ n ih =>
    intro l hn
    cases l with
    | nil => simp at hn
    | cons a l =>
      rw [List.take_succ_cons, List.sum_cons, ih l (Nat.le_of_succ_le_succ hn),
        Fin.sum_univ_succ]
      congr 1

/-! ## The occurrence list, block by block -/

/-- Blockwise lengths of the occurrence list agree with the clause lengths. -/
theorem occsBlocks_map_length (x : SatTy.denote) :
    (occsBlocks x).map List.length = x.map List.length := by
  apply List.ext_getElem <;> simp [occsBlocks]

theorem length_occsList (x : SatTy.denote) :
    (occsList x).length = (x.map List.length).sum := by
  rw [occsList, List.length_flatten, occsBlocks_map_length]

theorem length_decodeSat_φ (x : SatTy.denote) :
    (decodeSat x).φ.length = x.length := by
  simp [decodeSat]

/-- **The key indexing lemma**: position `finSigmaFinEquiv o` of the occurrence
list holds the clause index and literal of the occurrence `o`. -/
theorem occsList_getElem?_finSigma (x : SatTy.denote) (o : CNF.Occ (decodeSat x).φ) :
    (occsList x)[(finSigmaFinEquiv o : ℕ)]? =
      some (o.1.val, (((decodeSat x).φ.occLit o).var,
        ((decodeSat x).φ.occLit o).polarity)) := by
  obtain ⟨i, j⟩ := o
  have hix : i.val < x.length := length_decodeSat_φ x ▸ i.isLt
  have hjx : j.val < (x[i.val]'hix).length := by
    simpa [decodeSat] using j.isLt
  have hLlen : i.val < (occsBlocks x).length := by
    simpa [occsBlocks] using hix
  have hblock : (occsBlocks x)[i.val]'hLlen
      = (x[i.val]'hix).map fun l ↦ (i.val, l) := by
    simp [occsBlocks]
  have hj' : j.val < ((occsBlocks x)[i.val]'hLlen).length := by
    rw [hblock]; simpa using hjx
  have hkey := flatten_getElem?_sum_take (occsBlocks x) i.val hLlen j.val hj'
  have hidx : (finSigmaFinEquiv (⟨i, j⟩ : CNF.Occ (decodeSat x).φ) : ℕ)
      = (((occsBlocks x).map List.length).take i.val).sum + j.val := by
    rw [finSigmaFinEquiv_apply]
    congr 1
    rw [occsBlocks_map_length,
      sum_take_eq_sum_fin i.val (x.map List.length) (by simpa using hix.le)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [decodeSat]
  have hvar : ((decodeSat x).φ.occLit (⟨i, j⟩ : CNF.Occ (decodeSat x).φ)).var
      = ((x[i.val]'hix)[j.val]'hjx).1 := by
    simp [CNF.occLit, decodeSat]
  have hpol : ((decodeSat x).φ.occLit (⟨i, j⟩ : CNF.Occ (decodeSat x).φ)).polarity
      = ((x[i.val]'hix)[j.val]'hjx).2 := by
    simp [CNF.occLit, decodeSat]
  rw [hidx, hvar, hpol, occsList, hkey]
  simp only [hblock, List.getElem_map]
  rfl

/-- The number of occurrences equals the number of vertices of the produced
graph, in the exact `Finset.sum` shape of `finSigmaFinEquiv`'s target. -/
theorem sum_clauseLengths (x : SatTy.denote) :
    (∑ i : Fin (decodeSat x).φ.length, ((decodeSat x).φ[i.1]'i.isLt).length)
      = ((occsList x).map fun _ ↦ (0 : ℕ)).length := by
  have hn : (decodeSat x).φ.length ≤ (x.map List.length).length := by
    simp [length_decodeSat_φ]
  have h := sum_take_eq_sum_fin ((decodeSat x).φ.length) (x.map List.length) hn
  rw [List.take_of_length_le (by simp [length_decodeSat_φ])] at h
  rw [List.length_map, length_occsList, h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [decodeSat]

/-! ## Transferring cliques across a bijection -/

/-- Existence of an `m`-clique transfers across a bijection that matches the
two adjacency relations. -/
theorem exists_clique_iff_of_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (hadj : ∀ a b : V, G.Adj a b ↔ H.Adj (e a) (e b)) (m : ℕ) :
    (∃ s : Finset V, G.IsClique ↑s ∧ m ≤ s.card) ↔
      ∃ t : Finset W, H.IsClique ↑t ∧ m ≤ t.card := by
  constructor
  · rintro ⟨s, hs, hm⟩
    refine ⟨s.map e.toEmbedding, ?_, by rwa [Finset.card_map]⟩
    rw [Finset.coe_map]
    rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩ hab
    exact (hadj a' b').mp (hs ha' hb' fun h ↦ hab (congrArg _ h))
  · rintro ⟨t, ht, hm⟩
    refine ⟨t.map e.symm.toEmbedding, ?_, by rwa [Finset.card_map]⟩
    rw [Finset.coe_map]
    rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩ hab
    rw [hadj]
    have h := ht ha' hb' fun h ↦ hab (congrArg _ h)
    simpa using h

/-- Adjacency in the abstract occurrence graph matches adjacency in the decoded
output graph, along any bijection that realizes `finSigmaFinEquiv` on indices. -/
theorem satCliqueGraph_adj_iff_fromRel {x : SatTy.denote} {M : ℕ}
    (E : CNF.Occ (decodeSat x).φ ≃ Fin M)
    (hval : ∀ o : CNF.Occ (decodeSat x).φ, ((E o : Fin M) : ℕ) = (finSigmaFinEquiv o : ℕ))
    (o₁ o₂ : CNF.Occ (decodeSat x).φ) :
    (satCliqueGraph (decodeSat x).φ).Adj o₁ o₂ ↔
      (SimpleGraph.fromRel fun a b : Fin M ↦
        (a.val, b.val) ∈ edges.eval (occsList x)).Adj (E o₁) (E o₂) := by
  have h₁ := occsList_getElem?_finSigma x o₁
  have h₂ := occsList_getElem?_finSigma x o₂
  simp only [SimpleGraph.fromRel_adj, hval]
  constructor
  · rintro ⟨hne, hnc⟩
    refine ⟨fun h ↦ hne (congrArg Sigma.fst (E.injective h)), Or.inl ?_⟩
    rw [mem_edges_eval]
    exact ⟨_, _, h₁, h₂, fun h ↦ hne (Fin.val_injective h), hnc⟩
  · rintro ⟨-, hor⟩
    rcases hor with hmem | hmem <;> rw [mem_edges_eval] at hmem
    · obtain ⟨p₁, p₂, hp₁, hp₂, hcne, hncf⟩ := hmem
      have e₁ := Option.some_injective _ (hp₁.symm.trans h₁)
      have e₂ := Option.some_injective _ (hp₂.symm.trans h₂)
      subst e₁ e₂
      exact ⟨fun h ↦ hcne (congrArg Fin.val h), hncf⟩
    · obtain ⟨p₁, p₂, hp₁, hp₂, hcne, hncf⟩ := hmem
      have e₁ := Option.some_injective _ (hp₁.symm.trans h₂)
      have e₂ := Option.some_injective _ (hp₂.symm.trans h₁)
      subst e₁ e₂
      exact ⟨fun h ↦ hcne (congrArg Fin.val h.symm),
        fun hc ↦ hncf ⟨hc.1.symm, hc.2.symm⟩⟩

/-! ## The certified reduction -/

/-- **The bridged reduction**: the program `satToCliqueCode` is a correct
SAT → CLIQUE reduction on concrete instances. Its polynomial cost and size
bounds come from the generic theorem; its correctness reuses the abstract
lemma `satisfiable_iff_exists_clique`, transferred across the occurrence
bijection `finSigmaFinEquiv`. -/
def satToCliqueCertified : CertifiedReduction Concrete.SAT Concrete.CLIQUE where
  code := satToCliqueCode
  correct := by
    intro x
    have habs := satisfiable_iff_exists_clique (decodeSat x).φ
    rw [length_decodeSat_φ] at habs
    have htrans := exists_clique_iff_of_equiv
      (finSigmaFinEquiv.trans (finCongr (sum_clauseLengths x)))
      (satCliqueGraph_adj_iff_fromRel _ fun o ↦ rfl) x.length
    exact habs.trans htrans

/-- Sanity check: the certified reduction projects to a plain reduction. -/
example : Concrete.SAT ⟶ᵣ Concrete.CLIQUE :=
  satToCliqueCertified.toReduction

end Cert
end Hardness

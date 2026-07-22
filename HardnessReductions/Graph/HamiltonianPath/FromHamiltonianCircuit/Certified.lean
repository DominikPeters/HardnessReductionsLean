import HardnessReductions.Cert.Numbering
import HardnessReductions.Graph.Encoding
import HardnessReductions.Graph.HamiltonianPath.FromHamiltonianCircuit

/-!
# The HAMILTONIAN CIRCUIT → HAMILTONIAN PATH certificate

The certificate annex of `Graph/HamiltonianPath/FromHamiltonianCircuit.lean`,
and the cheapest branching certificate in the catalog: the program keeps the
input's vertex list and sanitized edges and appends three vertices and a
handful of edges.

## The numbering

The gadget's vertices are `Fin n ⊕ Fin 3`, and the program's vertex list is the
input's followed by three entries, so the layout is the block numbering
`fin n ▸ fin 3` and nothing else — the *layout-as-definition* wiring of
`Cert/Numbering.lean`: the numbering is the definition of `hpNum`, and the four
faces below (`n` for the duplicate, `n + 1` and `n + 2` for the pendants) are
`rfl`.

## The distinguished vertex

`v₀` is position `0`, which exists because the program only takes this branch
when there are at least three vertices. The neighbours of position `0` are read
off the sanitized edge list in both orientations — the same list the decoded
input graph's adjacency is read from, which is what makes the duplicate a
faithful copy.
-/

namespace Hardness
namespace Cert

open SimpleGraph

/-! ## The program -/

/-- The gadget's vertex list: the input's, plus the duplicate and the two
pendants. Entries are labels; only the length is read. -/
def hpVerts : Code GraphTy (.list .nat) :=
  Code.append gVertices (.const (.list .nat) [0, 0, 0])

/-- The duplicate's edges contributed by one sanitized edge, the duplicate's
number riding in the environment: the far endpoint whenever the near one is
position `0`. A sanitized edge is off the diagonal, so at most one side
fires. -/
def dupOne : Code (.pair .nat (.pair .nat .nat)) (.list (.pair .nat .nat)) :=
  Code.append
    (.branch (.comp (.pair (.comp .snd .fst) (.const .nat 0)) .natEq)
      (.comp (.pair (.comp .snd .snd) .fst) .listSingle)
      (.const (.list (.pair .nat .nat)) []))
    (.branch (.comp (.pair (.comp .snd .snd) (.const .nat 0)) .natEq)
      (.comp (.pair (.comp .snd .fst) .fst) .listSingle)
      (.const (.list (.pair .nat .nat)) []))

/-- The duplicate joined to every neighbour of position `0`. -/
def dupEdges : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp (.pair gNumVertices goodEdges) (.comp (.listMapEnv dupOne) .listJoin)

/-- The two pendant edges: position `0` to the first pendant, the duplicate to
the second. -/
def tipEdges : Code GraphTy (.list (.pair .nat .nat)) :=
  .comp gNumVertices
    (Code.append
      (.comp (.pair (.const .nat 0) (Code.add .id (.const .nat 1))) .listSingle)
      (.comp (.pair .id (Code.add .id (.const .nat 2))) .listSingle))

/-- The main branch: the input's graph, the duplicate, the pendants, and a junk
threshold (HAMILTONIAN PATH reads none). -/
def hpMain : Code GraphTy GraphTy :=
  .pair hpVerts (.pair (Code.append goodEdges (Code.append dupEdges tipEdges)) (.const .nat 0))

/-- A fixed no-instance: the empty graph, which has no vertex for a path to
start at. -/
def emptyConcrete : GraphTy.denote := ([], ([], 0))

/-- **The instance map.** Under three vertices HAMILTONIAN CIRCUIT is
uniformly false, and the gadget would not be correct there anyway, so that
range goes to the empty graph. -/
def hpCode : Code GraphTy GraphTy :=
  .branch (.comp (.pair (.const .nat 3) gNumVertices) .natLe)
    hpMain
    (.const GraphTy emptyConcrete)

/-- A triangle: three original edges, the duplicate joined to both neighbours
of position `0`, and the two pendants. -/
example : hpCode.eval ([0, 0, 0], ([(0, 1), (1, 2), (0, 2)], 0)) =
    ([0, 0, 0, 0, 0, 0], ([(0, 1), (1, 2), (0, 2), (1, 3), (2, 3), (0, 4), (3, 5)], 0)) := by
  rfl

/-- Two vertices: the degenerate branch. -/
example : hpCode.eval ([0, 0], ([(0, 1)], 0)) = emptyConcrete := by rfl

/-! ## Decoding the output -/

theorem length_hpVerts_eval (x : GraphTy.denote) :
    (hpVerts.eval x).length = x.1.length + 3 := by
  have h : hpVerts.eval x = x.1 ++ [0, 0, 0] := append_eval _ _ _
  rw [h]
  simp

/-- Membership in the duplicate's edge list: the second endpoint is the
duplicate, and the first is a neighbour of position `0`. -/
theorem mem_dupEdges_eval (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ dupEdges.eval x ↔
      b = x.1.length ∧ ((0, a) ∈ goodEdges.eval x ∨ (a, 0) ∈ goodEdges.eval x) := by
  have h : dupEdges.eval x =
      ((goodEdges.eval x).map fun q ↦ dupOne.eval (x.1.length, q)).flatten := rfl
  rw [h, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hq⟩
    obtain ⟨q, hqmem, rfl⟩ := List.mem_map.mp hL
    have hq' : (a, b) ∈
        (if q.1 = 0 then [(q.2, x.1.length)] else []) ++
          (if q.2 = 0 then [(q.1, x.1.length)] else []) := by
      have : dupOne.eval (x.1.length, q) =
          (if (decide (q.1 = 0) = true) then [(q.2, x.1.length)] else []) ++
            (if (decide (q.2 = 0) = true) then [(q.1, x.1.length)] else []) := rfl
      simpa [this] using hq
    rcases List.mem_append.mp hq' with hmem | hmem
    · by_cases h1 : q.1 = 0
      · rw [if_pos h1, List.mem_singleton] at hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Prod.ext_iff.mp hmem
        exact ⟨rfl, Or.inl (by rw [← h1]; exact hqmem)⟩
      · rw [if_neg h1] at hmem; simp at hmem
    · by_cases h2 : q.2 = 0
      · rw [if_pos h2, List.mem_singleton] at hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Prod.ext_iff.mp hmem
        exact ⟨rfl, Or.inr (by rw [← h2]; exact hqmem)⟩
      · rw [if_neg h2] at hmem; simp at hmem
  · rintro ⟨rfl, hor⟩
    have hstep : ∀ q ∈ goodEdges.eval x, (a, x.1.length) ∈ dupOne.eval (x.1.length, q) →
        ∃ L ∈ (goodEdges.eval x).map fun q ↦ dupOne.eval (x.1.length, q),
          (a, x.1.length) ∈ L :=
      fun q hq hmem ↦ ⟨_, List.mem_map_of_mem hq, hmem⟩
    rcases hor with hm | hm
    · refine hstep _ hm ?_
      have hval : dupOne.eval (x.1.length, (0, a)) =
          [(a, x.1.length)] ++ (if (decide (a = 0) = true) then [(0, x.1.length)] else []) := rfl
      rw [hval]
      exact List.mem_append_left _ (List.mem_singleton_self _)
    · refine hstep _ hm ?_
      obtain ⟨-, -, -, hne⟩ := goodEdges_spec x hm
      have : dupOne.eval (x.1.length, (a, 0)) =
          (if (decide (a = 0) = true) then [(0, x.1.length)] else []) ++ [(a, x.1.length)] := rfl
      rw [this, if_neg (by simpa using hne)]
      exact List.mem_singleton_self _

/-- Membership in the pendant edge list. -/
theorem mem_tipEdges_eval (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ tipEdges.eval x ↔
      (a, b) = (0, x.1.length + 1) ∨ (a, b) = (x.1.length, x.1.length + 2) := by
  have h : tipEdges.eval x = [(0, x.1.length + 1), (x.1.length, x.1.length + 2)] := rfl
  rw [h]
  simp

/-- Membership in the gadget's edge list, family by family. -/
theorem mem_hpMain_edges (x : GraphTy.denote) (a b : ℕ) :
    (a, b) ∈ (hpMain.eval x).2.1 ↔
      (a, b) ∈ goodEdges.eval x ∨
        (b = x.1.length ∧ ((0, a) ∈ goodEdges.eval x ∨ (a, 0) ∈ goodEdges.eval x)) ∨
        (a = 0 ∧ b = x.1.length + 1) ∨ (a = x.1.length ∧ b = x.1.length + 2) := by
  have h : (hpMain.eval x).2.1 =
      goodEdges.eval x ++ (dupEdges.eval x ++ tipEdges.eval x) := by
    rw [show (hpMain.eval x).2.1 =
      (Code.append goodEdges (Code.append dupEdges tipEdges)).eval x from rfl,
      append_eval, append_eval]
  rw [h, List.mem_append, List.mem_append, mem_dupEdges_eval, mem_tipEdges_eval, Prod.mk.injEq,
    Prod.mk.injEq]

/-- A sanitized edge stays below the vertex count, so nothing the program
appends can be mistaken for one. -/
theorem lt_of_mem_goodEdges (x : GraphTy.denote) {a b : ℕ} (h : (a, b) ∈ goodEdges.eval x) :
    a < x.1.length ∧ b < x.1.length :=
  ⟨(goodEdges_spec x h).2.1, (goodEdges_spec x h).2.2.1⟩

/-- Adjacency of the decoded input, read off the sanitized edge list in both
orientations. -/
theorem mem_goodEdges_or_iff (x : GraphTy.denote) (i j : Fin x.1.length) :
    ((i.val, j.val) ∈ goodEdges.eval x ∨ (j.val, i.val) ∈ goodEdges.eval x) ↔
      (decodeGraph x).G.Adj i j := by
  rw [mem_goodEdges_eval, mem_goodEdges_eval, decodeGraph_adj]
  constructor
  · rintro (⟨hm, -, -, hne⟩ | ⟨hm, -, -, hne⟩)
    · exact ⟨fun hc ↦ hne (congrArg Fin.val hc), Or.inl hm⟩
    · exact ⟨fun hc ↦ hne (congrArg Fin.val hc).symm, Or.inr hm⟩
  · rintro ⟨hne, hm | hm⟩
    · exact Or.inl ⟨hm, i.isLt, j.isLt, fun hc ↦ hne (Fin.val_injective hc)⟩
    · exact Or.inr ⟨hm, j.isLt, i.isLt, fun hc ↦ hne (Fin.val_injective hc).symm⟩

/-! ## The numbering

The layout is one block per shape: the original vertices, then the three new
ones in the order the vertex list appends them. -/

/-- The gadget's block numbering: the `n` original positions, then the
duplicate and the two pendants. -/
def hpNumbering (n : ℕ) : Numbering (HPVtx (Fin n)) := (Numbering.fin n).sum (Numbering.fin 3)

/-- The position of a gadget vertex. -/
def hpNum {n : ℕ} (u : HPVtx (Fin n)) : ℕ := (hpNumbering n).num u

@[simp] theorem hpNum_orig {n : ℕ} (i : Fin n) : hpNum (hpOrig i) = i.val := rfl
@[simp] theorem hpNum_dup {n : ℕ} : hpNum (hpDup : HPVtx (Fin n)) = n := rfl
@[simp] theorem hpNum_tipV {n : ℕ} : hpNum (hpTipV : HPVtx (Fin n)) = n + 1 := rfl
@[simp] theorem hpNum_tipDup {n : ℕ} : hpNum (hpTipDup : HPVtx (Fin n)) = n + 2 := rfl

theorem hpNum_inj {n : ℕ} : Function.Injective (hpNum (n := n)) := (hpNumbering n).num_inj

/-- The gadget's vertices, numbered onto the positions of the emitted vertex
list. -/
noncomputable def hpEquivDecode (x : GraphTy.denote) :
    HPVtx (Fin x.1.length) ≃ Fin (hpMain.eval x).1.length :=
  (hpNumbering x.1.length).equivFin.trans
    (finCongr (by rw [show (hpMain.eval x).1 = hpVerts.eval x from rfl, length_hpVerts_eval]; simp
      [hpNumbering]))

@[simp] theorem hpEquivDecode_val (x : GraphTy.denote) (u : HPVtx (Fin x.1.length)) :
    ((hpEquivDecode x u : Fin _) : ℕ) = hpNum u := rfl

/-- Distinct gadget vertices get distinct positions. -/
theorem hpEquivDecode_ne (x : GraphTy.denote) {u v : HPVtx (Fin x.1.length)} (h : u ≠ v) :
    ¬ hpEquivDecode x u = hpEquivDecode x v := fun hc ↦ h ((hpEquivDecode x).injective hc)

/-! ## The emitted edges, shape by shape

Each lemma reads the *symmetrized* membership `fromRel` asks for, at one pair of
shapes. The junk disjuncts all die on `lt_of_mem_goodEdges`: a sanitized edge
stays below the vertex count, and the three new numbers do not. -/

/-- Between two original vertices: exactly the sanitized edges. -/
theorem hpSym_of_lt (x : GraphTy.denote) {a b : ℕ} (ha : a < x.1.length) (hb : b < x.1.length) :
    ((a, b) ∈ (hpMain.eval x).2.1 ∨ (b, a) ∈ (hpMain.eval x).2.1) ↔
      ((a, b) ∈ goodEdges.eval x ∨ (b, a) ∈ goodEdges.eval x) := by
  rw [mem_hpMain_edges, mem_hpMain_edges]
  refine ⟨?_, fun h ↦ h.imp Or.inl Or.inl⟩
  rintro ((h | ⟨h, -⟩ | h | h) | (h | ⟨h, -⟩ | h | h))
  · exact Or.inl h
  · omega
  · omega
  · omega
  · exact Or.inr h
  · omega
  · omega
  · omega

/-- Between an original vertex and the duplicate: the neighbours of position
`0`. -/
theorem hpSym_dup (x : GraphTy.denote) {a : ℕ} (ha : a < x.1.length) :
    ((a, x.1.length) ∈ (hpMain.eval x).2.1 ∨ (x.1.length, a) ∈ (hpMain.eval x).2.1) ↔
      ((0, a) ∈ goodEdges.eval x ∨ (a, 0) ∈ goodEdges.eval x) := by
  rw [mem_hpMain_edges, mem_hpMain_edges]
  refine ⟨?_, fun h ↦ Or.inl (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  rintro ((h | ⟨-, h⟩ | h | h) | (h | ⟨h, -⟩ | h | h))
  · have := lt_of_mem_goodEdges x h; omega
  · exact h
  · omega
  · omega
  · have := lt_of_mem_goodEdges x h; omega
  · omega
  · omega
  · omega

/-- Between an original vertex and the first pendant: position `0` only. -/
theorem hpSym_tipV (x : GraphTy.denote) {a : ℕ} (ha : a < x.1.length) :
    ((a, x.1.length + 1) ∈ (hpMain.eval x).2.1 ∨
      (x.1.length + 1, a) ∈ (hpMain.eval x).2.1) ↔ a = 0 := by
  rw [mem_hpMain_edges, mem_hpMain_edges]
  refine ⟨?_, ?_⟩
  · rintro ((h | ⟨h, -⟩ | h | h) | (h | ⟨h, -⟩ | h | h)) <;>
      first
        | omega
        | (have := lt_of_mem_goodEdges x h; omega)
  · rintro rfl
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- An original vertex and the second pendant are never joined. -/
theorem hpSym_tipDup (x : GraphTy.denote) {a : ℕ} (ha : a < x.1.length) :
    ¬ ((a, x.1.length + 2) ∈ (hpMain.eval x).2.1 ∨
      (x.1.length + 2, a) ∈ (hpMain.eval x).2.1) := by
  rw [mem_hpMain_edges, mem_hpMain_edges]
  rintro ((h | ⟨h, -⟩ | h | h) | (h | ⟨h, -⟩ | h | h)) <;>
    first
      | omega
      | (have := lt_of_mem_goodEdges x h; omega)

/-- The duplicate and the first pendant are never joined — the pendant at
position `0` is not the duplicate's, which is where the three-vertex guard is
spent. -/
theorem hpSym_dup_tipV (x : GraphTy.denote) (h3 : 3 ≤ x.1.length) :
    ¬ ((x.1.length, x.1.length + 1) ∈ (hpMain.eval x).2.1 ∨
      (x.1.length + 1, x.1.length) ∈ (hpMain.eval x).2.1) := by
  rw [mem_hpMain_edges, mem_hpMain_edges]
  rintro ((h | ⟨h, h'⟩ | h | h) | (h | ⟨h, h'⟩ | h | h)) <;>
    first
      | omega
      | (have := lt_of_mem_goodEdges x h; omega)
      | (rcases h' with h' | h' <;> (have := lt_of_mem_goodEdges x h'; omega))

/-- The duplicate carries the second pendant. -/
theorem hpSym_dup_tipDup (x : GraphTy.denote) :
    (x.1.length, x.1.length + 2) ∈ (hpMain.eval x).2.1 := by
  rw [mem_hpMain_edges]
  exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- The two pendants are never joined. -/
theorem hpSym_tipV_tipDup (x : GraphTy.denote) :
    ¬ ((x.1.length + 1, x.1.length + 2) ∈ (hpMain.eval x).2.1 ∨
      (x.1.length + 2, x.1.length + 1) ∈ (hpMain.eval x).2.1) := by
  rw [mem_hpMain_edges, mem_hpMain_edges]
  rintro ((h | ⟨h, -⟩ | h | h) | (h | ⟨h, -⟩ | h | h)) <;>
    first
      | omega
      | (have := lt_of_mem_goodEdges x h; omega)

/-! ## The adjacency correspondence -/

/-- **The emitted graph is the gadget**, shape by shape: sixteen cases, each one
an edge family of the program against an adjacency face of the gadget. -/
theorem hpMain_adj (x : GraphTy.denote) (h3 : 3 ≤ x.1.length)
    (u v : HPVtx (Fin x.1.length)) :
    (decodeGraph (hpMain.eval x)).G.Adj (hpEquivDecode x u) (hpEquivDecode x v) ↔
      (hpGraph (decodeGraph x).G ⟨0, by omega⟩).Adj u v := by
  rw [decodeGraph_adj]
  simp only [ne_eq]
  induction u using hpVtx_cases with
  | orig i => induction v using hpVtx_cases with
    | orig j =>
      refine ⟨fun h ↦ (hpGraph_adj_orig_orig i j).mpr ?_, fun h ↦ ⟨hpEquivDecode_ne x h.ne, ?_⟩⟩
      · exact (mem_goodEdges_or_iff x i j).mp ((hpSym_of_lt x i.isLt j.isLt).mp h.2)
      · exact (hpSym_of_lt x i.isLt j.isLt).mpr
          ((mem_goodEdges_or_iff x i j).mpr ((hpGraph_adj_orig_orig i j).mp h))
    | dup =>
      refine ⟨fun h ↦ (hpGraph_adj_orig_dup i).mpr ?_,
        fun h ↦ ⟨hpEquivDecode_ne x (hpOrig_ne_dup i), ?_⟩⟩
      · exact (mem_goodEdges_or_iff x ⟨0, by omega⟩ i).mp ((hpSym_dup x i.isLt).mp h.2)
      · exact (hpSym_dup x i.isLt).mpr
          ((mem_goodEdges_or_iff x ⟨0, by omega⟩ i).mpr ((hpGraph_adj_orig_dup i).mp h))
    | tipV =>
      refine ⟨fun h ↦ (hpGraph_adj_orig_tipV i).mpr ?_,
        fun h ↦ ⟨hpEquivDecode_ne x (hpOrig_ne_tipV i), ?_⟩⟩
      · exact Fin.val_injective ((hpSym_tipV x i.isLt).mp h.2)
      · exact (hpSym_tipV x i.isLt).mpr (congrArg Fin.val ((hpGraph_adj_orig_tipV i).mp h))
    | tipDup =>
      exact iff_of_false (fun h ↦ hpSym_tipDup x i.isLt h.2) (hpGraph_adj_orig_tipDup i)
  | dup => induction v using hpVtx_cases with
    | orig j =>
      refine ⟨fun h ↦ ((hpGraph_adj_orig_dup j).mpr ?_).symm,
        fun h ↦ ⟨hpEquivDecode_ne x (hpOrig_ne_dup j).symm, ?_⟩⟩
      · exact (mem_goodEdges_or_iff x ⟨0, by omega⟩ j).mp ((hpSym_dup x j.isLt).mp h.2.symm)
      · exact ((hpSym_dup x j.isLt).mpr ((mem_goodEdges_or_iff x ⟨0, by omega⟩ j).mpr
          ((hpGraph_adj_orig_dup j).mp h.symm))).symm
    | dup => exact iff_of_false (fun h ↦ h.1 rfl) (fun h ↦ h.ne rfl)
    | tipV => exact iff_of_false (fun h ↦ hpSym_dup_tipV x h3 h.2) hpGraph_adj_dup_tipV
    | tipDup =>
      exact iff_of_true ⟨hpEquivDecode_ne x hpDup_ne_tipDup, Or.inl (hpSym_dup_tipDup x)⟩
        hpGraph_adj_dup_tipDup
  | tipV => induction v using hpVtx_cases with
    | orig j =>
      refine ⟨fun h ↦ ((hpGraph_adj_orig_tipV j).mpr ?_).symm,
        fun h ↦ ⟨hpEquivDecode_ne x (hpOrig_ne_tipV j).symm, ?_⟩⟩
      · exact Fin.val_injective ((hpSym_tipV x j.isLt).mp h.2.symm)
      · exact ((hpSym_tipV x j.isLt).mpr
          (congrArg Fin.val ((hpGraph_adj_orig_tipV j).mp h.symm))).symm
    | dup =>
      exact iff_of_false (fun h ↦ hpSym_dup_tipV x h3 h.2.symm)
        fun h ↦ hpGraph_adj_dup_tipV h.symm
    | tipV => exact iff_of_false (fun h ↦ h.1 rfl) (fun h ↦ h.ne rfl)
    | tipDup => exact iff_of_false (fun h ↦ hpSym_tipV_tipDup x h.2) hpGraph_adj_tipV_tipDup
  | tipDup => induction v using hpVtx_cases with
    | orig j =>
      exact iff_of_false (fun h ↦ hpSym_tipDup x j.isLt h.2.symm)
        fun h ↦ hpGraph_adj_orig_tipDup j h.symm
    | dup =>
      exact iff_of_true ⟨hpEquivDecode_ne x hpDup_ne_tipDup.symm, Or.inr (hpSym_dup_tipDup x)⟩
        hpGraph_adj_dup_tipDup.symm
    | tipV =>
      exact iff_of_false (fun h ↦ hpSym_tipV_tipDup x h.2.symm)
        fun h ↦ hpGraph_adj_tipV_tipDup h.symm
    | tipDup => exact iff_of_false (fun h ↦ h.1 rfl) (fun h ↦ h.ne rfl)

/-! ## Adequacy -/

/-- The main branch is correct: three vertices or more, and the emitted graph
has a Hamiltonian path exactly when the input has a Hamiltonian circuit. -/
theorem hpMain_correct (x : GraphTy.denote) (h3 : 3 ≤ x.1.length) :
    Concrete.HAMILTONIAN_PATH (hpMain.eval x) ↔ Concrete.HAMILTONIAN_CIRCUIT x := by
  have hcard : 3 ≤ Fintype.card (Fin x.1.length) := by
    rw [Fintype.card_fin]; omega
  refine Iff.trans ?_ (exists_isHamiltonian_hpGraph_iff (G := (decodeGraph x).G)
    (v₀ := ⟨0, by omega⟩) hcard)
  exact (exists_isHamiltonian_iff_of_equiv (hpEquivDecode x)
    fun a b ↦ (hpMain_adj x h3 a b).symm).symm

/-- The degenerate branch answers no: the empty graph has no vertex for a path
to start at. -/
theorem not_hamiltonianPath_emptyConcrete : ¬ Concrete.HAMILTONIAN_PATH emptyConcrete := by
  rintro ⟨a, -, -, -⟩
  exact absurd a.isLt (by simp [emptyConcrete])

/-- The program's branch, read. -/
theorem hpCode_eval_main {x : GraphTy.denote} (h : 3 ≤ x.1.length) :
    hpCode.eval x = hpMain.eval x := by
  have hb : ((3 ≤ x.1.length : Bool) = true) := by simpa using h
  rw [show hpCode.eval x =
    if (decide (3 ≤ x.1.length) = true) then hpMain.eval x else emptyConcrete from rfl,
    if_pos (by simpa using hb)]

theorem hpCode_eval_empty {x : GraphTy.denote} (h : ¬ 3 ≤ x.1.length) :
    hpCode.eval x = emptyConcrete := by
  rw [show hpCode.eval x =
    if (decide (3 ≤ x.1.length) = true) then hpMain.eval x else emptyConcrete from rfl,
    if_neg (by simpa using h)]

/-- **HAMILTONIAN CIRCUIT reduces to HAMILTONIAN PATH, certifiedly.** The
program branches on the three-vertex guard: below it HAMILTONIAN CIRCUIT is
uniformly false and the answer is the empty graph; above it the gadget runs and
`hpMain_adj` says the emitted graph *is* the gadget. -/
def hamiltonianCircuitToHamiltonianPathCertified :
    CertifiedReduction Concrete.HAMILTONIAN_CIRCUIT Concrete.HAMILTONIAN_PATH where
  code := hpCode
  correct x := by
    by_cases h : 3 ≤ x.1.length
    · rw [hpCode_eval_main h]
      exact (hpMain_correct x h).symm
    · rw [hpCode_eval_empty h]
      refine iff_of_false (fun hc ↦ ?_) not_hamiltonianPath_emptyConcrete
      have hlt : Fintype.card (decodeGraph x).forgetThreshold.V < 3 := by
        change Fintype.card (Fin x.1.length) < 3
        rw [Fintype.card_fin]
        omega
      exact not_hamiltonianCircuit_of_card_lt_three hlt hc

end Cert
end Hardness

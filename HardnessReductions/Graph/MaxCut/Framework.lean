import HardnessReductions.Graph.MaxCut
import HardnessReductions.Logic.Sat

/-!
# The Garey–Johnson–Stockmeyer cut framework

The graph half of Theorem 1.2, stated at exactly the paper's hypotheses. The
input is a list of literal *pairs* over `Fin m` — "label them `(a₁ ∨ b₁), …,
(a_q ∨ b_q)`" — so that "each clause contains exactly two literals" is carried
by the type, and "no two clauses are identical" is the single hypothesis
`(cs.map fun p ↦ s(p.1, p.2)).Nodup`, which is literally the faithfulness
input the edge-list bridge (`cutSize_ofEdgeList`) asks for.

## The graph

With `q = cs.length` and `R = 3q + 1`, three rectangles of vertices:

* **rails** `T_j`/`F_j` (`railNode b j`, `R` nodes each), joined completely
  bipartitely;
* **ladders** `t_wj`/`f_wj` (`ladNode b w j`), forming `R` vertex-disjoint
  3-edge paths `x_w — f_wj — t_wj — x̄_w` per variable;
* **literal nodes** `x_w`/`x̄_w` (`litNode b w`).

The ladders and literal nodes range over *all* of `Fin m`, with no occurrence
filtering: a variable that occurs in no pair gets a free ladder that no clause
edge touches, so a caller may pass a variable index with junk positions (the
`Fin (n + 1)` of `varSlot`) and nothing notices. `|A₁|` is the closed form
`frameCount m q = R² + 3mR`.

The clause edges come in one block per pair: the pair edge `{a_i, b_i}`,
guarded on the two literal nodes being distinct — the guard GJS write as
`aᵢ ≠ bᵢ`, and it is load-bearing: a pair whose literals coincide (the split
image of an empty clause) would emit a loop — plus the two rail attachments
`{a_i, F_{2i+1}}` and `{b_i, F_{2i+2}}`, parity-separated so no two blocks
share an attachment.

## How the counting is organized

Edge families are grouped by the *proof* that consumes them, not flat as in
the paper: rail edges in columns (all edges at `T_k` — a split rail pair makes
every column pay), ladder edges in 3-paths (a co-sided literal pair makes
every rung pay), clause edges in blocks (the unit of the exact count). Every
family joins two vertices of different shapes, so every `Nodup` and
disjointness obligation of the faithfulness proof reduces to constructor
discrimination under `Sym2.eq_iff` — except the pair edges, both endpoints
literal nodes, which is exactly where the input's `Nodup` is spent.

The central lemma is `countP_clauseEdges`: for any partition in which the
`F`-rail is aligned and each literal pair is anti-aligned, the clause edges
crossing the cut number *exactly* `2 · numSatPairs` — including the guarded
blocks, whose two rail attachments are both good or both bad. Both directions
of the export run through it: the constructed partition `framePart` is aligned
by definition, and a partition reaching `frameCount + 2t` must be aligned,
because misalignment costs a column or a rung family (`R = 3q + 1` bad edges)
that the at most `3q` clause edges cannot repay.

The single export is `cutAtLeast_iff`:
`(∃ χ, frameCount m q + 2t ≤ cutSize) ↔ (∃ τ, t ≤ numSatPairs τ cs)`.
-/

namespace Hardness

variable {V : Type*}

/-! ## Pairs of literals -/

/-- A pair of literals, read as the two-literal clause `p.1 ∨ p.2`. -/
def PairSat (σ : V → Bool) (p : Literal V × Literal V) : Prop :=
  p.1.Holds σ ∨ p.2.Holds σ

instance {σ : V → Bool} {p : Literal V × Literal V} : Decidable (PairSat σ p) := by
  unfold PairSat
  infer_instance

/-- How many pairs an assignment satisfies — `CNF.numSat`, at the pair shape
the framework consumes. -/
def numSatPairs (σ : V → Bool) (cs : List (Literal V × Literal V)) : ℕ :=
  cs.countP fun p ↦ decide (PairSat σ p)

/-! ## The vertices -/

/-- A vertex of the framework graph over variables `Fin m` with `q` clause
pairs: a rail node `T_j`/`F_j`, a ladder node `t_wj`/`f_wj`, or a literal node
`x_w`/`x̄_w`. An `abbrev`, so `DecidableEq` and `Fintype` are found
structurally. -/
abbrev CutNode (m q : ℕ) : Type :=
  (Bool × Fin (3 * q + 1)) ⊕ ((Bool × Fin m × Fin (3 * q + 1)) ⊕ (Bool × Fin m))

variable {m q : ℕ}

/-- The rail node: GJS's `T_j` (`b = true`) and `F_j` (`b = false`). -/
def railNode (b : Bool) (j : Fin (3 * q + 1)) : CutNode m q := Sum.inl (b, j)

/-- The ladder node: GJS's `t_wj` (`b = true`) and `f_wj` (`b = false`). -/
def ladNode (b : Bool) (w : Fin m) (j : Fin (3 * q + 1)) : CutNode m q :=
  Sum.inr (Sum.inl (b, w, j))

/-- The literal node: GJS's `x_w` (`b = true`) and `x̄_w` (`b = false`). -/
def litNode (b : Bool) (w : Fin m) : CutNode m q := Sum.inr (Sum.inr (b, w))

/-- The node of a literal: its polarity's node at its variable. -/
def litNodeOf (l : Literal (Fin m)) : CutNode m q := litNode l.polarity l.var

@[simp] theorem railNode_inj {b b' : Bool} {j j' : Fin (3 * q + 1)} :
    (railNode b j : CutNode m q) = railNode b' j' ↔ b = b' ∧ j = j' := by
  simp [railNode, Prod.ext_iff]

@[simp] theorem ladNode_inj {b b' : Bool} {w w' : Fin m} {j j' : Fin (3 * q + 1)} :
    (ladNode b w j : CutNode m q) = ladNode b' w' j' ↔ b = b' ∧ w = w' ∧ j = j' := by
  simp [ladNode, Prod.ext_iff]

@[simp] theorem litNode_inj {b b' : Bool} {w w' : Fin m} :
    (litNode b w : CutNode m q) = litNode b' w' ↔ b = b' ∧ w = w' := by
  simp [litNode, Prod.ext_iff]

@[simp] theorem railNode_ne_ladNode {b b' : Bool} {w : Fin m} {j j' : Fin (3 * q + 1)} :
    (railNode b j : CutNode m q) ≠ ladNode b' w j' := by simp [railNode, ladNode]

@[simp] theorem railNode_ne_litNode {b b' : Bool} {w : Fin m} {j : Fin (3 * q + 1)} :
    (railNode b j : CutNode m q) ≠ litNode b' w := by simp [railNode, litNode]

@[simp] theorem ladNode_ne_railNode {b b' : Bool} {w : Fin m} {j j' : Fin (3 * q + 1)} :
    (ladNode b w j : CutNode m q) ≠ railNode b' j' := by simp [railNode, ladNode]

@[simp] theorem ladNode_ne_litNode {b b' : Bool} {w w' : Fin m} {j : Fin (3 * q + 1)} :
    (ladNode b w j : CutNode m q) ≠ litNode b' w' := by simp [ladNode, litNode]

@[simp] theorem litNode_ne_railNode {b b' : Bool} {w : Fin m} {j : Fin (3 * q + 1)} :
    (litNode b w : CutNode m q) ≠ railNode b' j := by simp [railNode, litNode]

@[simp] theorem litNode_ne_ladNode {b b' : Bool} {w w' : Fin m} {j : Fin (3 * q + 1)} :
    (litNode b w : CutNode m q) ≠ ladNode b' w' j := by simp [ladNode, litNode]

@[simp] theorem litNodeOf_inj {l l' : Literal (Fin m)} :
    (litNodeOf l : CutNode m q) = litNodeOf l' ↔ l = l' := by
  obtain ⟨w, b⟩ := l
  obtain ⟨w', b'⟩ := l'
  rw [litNodeOf, litNodeOf]
  simp [Literal.mk.injEq, and_comm]

/-! ## The edges -/

/-- Column `k` of the rail biclique: `T_k` joined to every `F_j`. The column is
the amplification unit — if two `F`-nodes sit on opposite sides, every column
contains a bad edge. -/
def railColumn (m q : ℕ) (k : Fin (3 * q + 1)) : List (CutNode m q × CutNode m q) :=
  (List.finRange (3 * q + 1)).map fun j ↦ (railNode true k, railNode false j)

/-- The rail biclique, column by column: GJS's `{{T_i, F_j}}`. -/
def railEdges (m q : ℕ) : List (CutNode m q × CutNode m q) :=
  (List.finRange (3 * q + 1)).flatMap (railColumn m q)

/-- The 3-edge path `x_w — f_wj — t_wj — x̄_w` — the other amplification unit:
if `x_w` and `x̄_w` sit on the same side, every path between them contains a
bad edge. -/
def ladderPath (m q : ℕ) (w : Fin m) (j : Fin (3 * q + 1)) :
    List (CutNode m q × CutNode m q) :=
  [(litNode true w, ladNode false w j),
   (ladNode false w j, ladNode true w j),
   (litNode false w, ladNode true w j)]

/-- The ladder of variable `w`: its `R` vertex-disjoint 3-edge paths. -/
def ladderBlock (m q : ℕ) (w : Fin m) : List (CutNode m q × CutNode m q) :=
  (List.finRange (3 * q + 1)).flatMap (ladderPath m q w)

/-- All the ladders: GJS's `{{t_wj, f_wj}} ∪ {{x_w, f_wj}} ∪ {{x̄_w, t_wj}}`,
regrouped by path. -/
def ladderEdges (m q : ℕ) : List (CutNode m q × CutNode m q) :=
  (List.finRange m).flatMap (ladderBlock m q)

/-- The clause block of pair `p` at index `i`: the pair edge — guarded on the
two literal nodes being distinct, GJS's `aᵢ ≠ bᵢ`, which fires exactly on the
split image of an empty clause — and the two rail attachments, at rail indices
`2i + 1` and `2i + 2`, odd and even, so no two blocks share one. -/
def clauseBlock (p : Literal (Fin m) × Literal (Fin m)) (i : Fin q) :
    List (CutNode m q × CutNode m q) :=
  (if (litNodeOf p.1 : CutNode m q) = litNodeOf p.2 then []
   else [(litNodeOf p.1, litNodeOf p.2)]) ++
  [(litNodeOf p.1, railNode false ⟨2 * i.1 + 1, by have := i.isLt; omega⟩),
   (litNodeOf p.2, railNode false ⟨2 * i.1 + 2, by have := i.isLt; omega⟩)]

/-- The clause edges: one block per pair. -/
def clauseEdges (cs : List (Literal (Fin m) × Literal (Fin m))) :
    List (CutNode m cs.length × CutNode m cs.length) :=
  (List.finRange cs.length).flatMap fun i ↦ clauseBlock (cs[i.1]'i.isLt) i

/-- The whole edge list. -/
def cutEdges (m : ℕ) (cs : List (Literal (Fin m) × Literal (Fin m))) :
    List (CutNode m cs.length × CutNode m cs.length) :=
  railEdges m cs.length ++ ladderEdges m cs.length ++ clauseEdges cs

/-- The framework graph. -/
def cutGraph (m : ℕ) (cs : List (Literal (Fin m) × Literal (Fin m))) :
    SimpleGraph (CutNode m cs.length) :=
  ofEdgeList (cutEdges m cs)

/-- Named, per the instance-budget rule: search must not rediscover the
equality of a three-way sum of products at every use. -/
instance instDecEqCutNode (m q : ℕ) : DecidableEq (CutNode m q) :=
  inferInstance

instance instFintypeCutNode (m q : ℕ) : Fintype (CutNode m q) :=
  inferInstance

instance (m : ℕ) (cs : List (Literal (Fin m) × Literal (Fin m))) :
    DecidableRel (cutGraph m cs).Adj := by
  unfold cutGraph
  infer_instance

/-- `|A₁|`: the rail biclique and the ladders, in closed form —
`R² + 3mR` with `R = 3q + 1`. -/
def frameCount (m q : ℕ) : ℕ :=
  (3 * q + 1) * (3 * q + 1) + m * ((3 * q + 1) * 3)

/-! ## Lengths -/

theorem length_railEdges (m q : ℕ) :
    (railEdges m q).length = (3 * q + 1) * (3 * q + 1) := by
  rw [railEdges, List.length_flatMap,
    sum_map_const (g := fun k ↦ (railColumn m q k).length) (m := 3 * q + 1)
      (fun k _ ↦ by rw [railColumn, List.length_map, List.length_finRange]),
    List.length_finRange]

theorem length_ladderBlock (m q : ℕ) (w : Fin m) :
    (ladderBlock m q w).length = (3 * q + 1) * 3 := by
  rw [ladderBlock, List.length_flatMap,
    sum_map_const (g := fun j ↦ (ladderPath m q w j).length) (m := 3) (fun j _ ↦ rfl),
    List.length_finRange]

theorem length_ladderEdges (m q : ℕ) :
    (ladderEdges m q).length = m * ((3 * q + 1) * 3) := by
  rw [ladderEdges, List.length_flatMap,
    sum_map_const (g := fun w ↦ (ladderBlock m q w).length) (m := (3 * q + 1) * 3)
      (fun w _ ↦ length_ladderBlock m q w),
    List.length_finRange]

theorem length_clauseBlock_le (p : Literal (Fin m) × Literal (Fin m)) (i : Fin q) :
    (clauseBlock p i).length ≤ 3 := by
  rw [clauseBlock, List.length_append]
  split <;> simp

theorem length_clauseEdges_le (cs : List (Literal (Fin m) × Literal (Fin m))) :
    (clauseEdges cs).length ≤ 3 * cs.length := by
  rw [clauseEdges, List.length_flatMap]
  refine le_trans (sum_map_le_mul_length fun i _ ↦ length_clauseBlock_le _ i) ?_
  rw [List.length_finRange]
  omega

theorem length_cutEdges (cs : List (Literal (Fin m) × Literal (Fin m))) :
    (cutEdges m cs).length = frameCount m cs.length + (clauseEdges cs).length := by
  rw [cutEdges, List.length_append, List.length_append, length_railEdges,
    length_ladderEdges, frameCount]

/-! ## Loop-freeness -/

theorem loopless_cutEdges (cs : List (Literal (Fin m) × Literal (Fin m))) :
    ∀ e ∈ cutEdges m cs, e.1 ≠ e.2 := by
  intro e he
  rw [cutEdges, List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · simp only [railEdges, railColumn, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at he
    obtain ⟨k, j, rfl⟩ := he
    simp
  · simp only [ladderEdges, ladderBlock, ladderPath, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and] at he
    obtain ⟨w, j, rfl | rfl | rfl⟩ := he <;> simp
  · simp only [clauseEdges, List.mem_flatMap, List.mem_finRange, true_and] at he
    obtain ⟨i, hi⟩ := he
    rw [clauseBlock, List.mem_append] at hi
    rcases hi with hi | hi
    · split at hi
      · exact absurd hi List.not_mem_nil
      · next hne =>
        rw [List.mem_singleton] at hi
        subst hi
        exact hne
    · rw [List.mem_cons, List.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [litNodeOf]

/-! ## Faithfulness

The `Nodup` of the symmetrized edge list — the counting half of what
`cutSize_ofEdgeList` asks. Every family joins two vertex shapes no other
family joins, so the obligations close by constructor discrimination under
`Sym2.eq_iff` — except the pair edges, which spend the input's `Nodup`. -/

theorem nodup_railSyms (m q : ℕ) :
    ((railEdges m q).map fun e ↦ s(e.1, e.2)).Nodup := by
  rw [railEdges, List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun k _ ↦ ?_, ?_⟩
  · rw [railColumn, List.map_map]
    refine (List.nodup_finRange _).map fun j j' h ↦ ?_
    simpa [Sym2.eq_iff] using h
  · refine (List.nodup_finRange _).imp_of_mem fun _ _ hne ↦ ?_
    simp only [Function.onFun, railColumn, List.map_map, List.disjoint_left,
      List.mem_map, List.mem_finRange, true_and, Function.comp_apply]
    rintro _ ⟨j, rfl⟩ ⟨j', hc⟩
    simp only [Sym2.eq_iff, railNode_inj] at hc
    rcases hc with ⟨⟨-, hk⟩, -⟩ | ⟨⟨h, -⟩, -⟩
    · exact hne hk.symm
    · exact absurd h (by simp)

theorem nodup_ladderBlockSyms (w : Fin m) :
    ((ladderBlock m q w).map fun e ↦ s(e.1, e.2)).Nodup := by
  rw [ladderBlock, List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun j _ ↦ ?_, ?_⟩
  · simp [ladderPath]
  · refine (List.nodup_finRange _).imp_of_mem fun _ _ hne ↦ ?_
    simp only [Function.onFun, ladderPath, List.map_cons, List.map_nil,
      List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl | rfl) (hc | hc | hc) <;>
      simp only [Sym2.eq_iff, ladNode_inj, litNode_inj, litNode_ne_ladNode,
        ladNode_ne_litNode, Bool.true_eq_false, Bool.false_eq_true, false_and,
        and_false, or_false] at hc <;>
      first
        | exact hne hc.1.2.2
        | exact hne hc.2.2.2

theorem nodup_ladderSyms (m q : ℕ) :
    ((ladderEdges m q).map fun e ↦ s(e.1, e.2)).Nodup := by
  rw [ladderEdges, List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun w _ ↦ nodup_ladderBlockSyms w, ?_⟩
  refine (List.nodup_finRange _).imp_of_mem fun _ _ hne ↦ ?_
  simp only [Function.onFun, ladderBlock, ladderPath, List.map_flatMap,
    List.map_cons, List.map_nil, List.disjoint_left, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and]
  rintro s ⟨j, rfl | rfl | rfl⟩ ⟨j', hc | hc | hc⟩ <;>
    simp only [Sym2.eq_iff, ladNode_inj, litNode_inj, litNode_ne_ladNode,
      ladNode_ne_litNode, Bool.true_eq_false, Bool.false_eq_true, false_and,
      and_false, or_false] at hc <;>
    first
      | exact hne hc.1.2
      | exact hne hc.2.2.1

/-- The `Sym2` of two rail attachments determines the literal and the rail
index — the attachment's shape (literal node, `F`-rail node) never matches
swapped. -/
theorem attachSym_inj {a b : Literal (Fin m)} {j j' : Fin (3 * q + 1)}
    (h : s((litNodeOf a : CutNode m q), railNode false j) = s(litNodeOf b, railNode false j')) :
    a = b ∧ j = j' := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨litNodeOf_inj.mp h1, by simpa using h2⟩
  · exact absurd h1 (by simp [litNodeOf])

/-- A pair edge's `Sym2` never equals an attachment's: one is
literal–literal, the other literal–rail. -/
theorem pairSym_ne_attachSym {a b c : Literal (Fin m)} {j : Fin (3 * q + 1)} :
    s((litNodeOf a : CutNode m q), litNodeOf b) ≠ s(litNodeOf c, railNode false j) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact absurd h2 (by simp [litNodeOf])
  · exact absurd h1 (by simp [litNodeOf])

/-- The `Sym2` of a pair edge is the input pair's `Sym2`, read through the
injective `litNodeOf` — how faithfulness hands the pair edges back to the
input's `Nodup`. -/
theorem pairSym_inj {a b a' b' : Literal (Fin m)}
    (h : s((litNodeOf a : CutNode m q), litNodeOf b) = s(litNodeOf a', litNodeOf b')) :
    s(a, b) = s(a', b') := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [litNodeOf_inj.mp h1, litNodeOf_inj.mp h2]
  · rw [litNodeOf_inj.mp h1, litNodeOf_inj.mp h2]
    exact Sym2.eq_swap

/-- Everything a clause block's entry can be — the one-directional
characterization the disjointness arguments consume. -/
theorem mem_clauseBlock {p : Literal (Fin m) × Literal (Fin m)} {i : Fin q}
    {e : CutNode m q × CutNode m q} (he : e ∈ clauseBlock p i) :
    e = (litNodeOf p.1, litNodeOf p.2) ∨
      e = (litNodeOf p.1, railNode false ⟨2 * i.1 + 1, by have := i.isLt; omega⟩) ∨
      e = (litNodeOf p.2, railNode false ⟨2 * i.1 + 2, by have := i.isLt; omega⟩) := by
  rw [clauseBlock, List.mem_append] at he
  rcases he with he | he
  · split at he
    · exact absurd he List.not_mem_nil
    · rw [List.mem_singleton] at he
      exact Or.inl he
  · rw [List.mem_cons, List.mem_singleton] at he
    exact Or.inr he

theorem nodup_clauseBlockSyms (p : Literal (Fin m) × Literal (Fin m)) (i : Fin q) :
    ((clauseBlock p i).map fun e ↦ s(e.1, e.2)).Nodup := by
  have hne : ∀ j j' : Fin (3 * q + 1), j ≠ j' →
      s((litNodeOf p.1 : CutNode m q), railNode false j) ≠ s(litNodeOf p.2, railNode false j') :=
    fun j j' hjj h ↦ hjj (attachSym_inj h).2
  rw [clauseBlock]
  split
  · simp only [List.nil_append, List.map_cons, List.map_nil, List.nodup_cons,
      List.mem_singleton, List.not_mem_nil, not_false_iff, List.nodup_nil, and_true]
    exact hne _ _ (by simp [Fin.ext_iff])
  · simp only [List.singleton_append, List.map_cons, List.map_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, not_false_iff,
      List.nodup_nil, and_true, not_or]
    exact ⟨⟨pairSym_ne_attachSym, pairSym_ne_attachSym⟩,
      hne _ _ (by simp [Fin.ext_iff])⟩

theorem nodup_clauseSyms {cs : List (Literal (Fin m) × Literal (Fin m))}
    (hcs : (cs.map fun p ↦ s(p.1, p.2)).Nodup) :
    ((clauseEdges cs).map fun e ↦ s(e.1, e.2)).Nodup := by
  rw [clauseEdges, List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ nodup_clauseBlockSyms _ i, ?_⟩
  refine (List.nodup_finRange _).imp_of_mem fun _ _ hne ↦ ?_
  simp only [Function.onFun]
  intro s hs hs'
  rw [List.mem_map] at hs hs'
  obtain ⟨e, he, rfl⟩ := hs
  obtain ⟨e', he', hc⟩ := hs'
  rename_i i i' _ _
  have hii : i.1 ≠ i'.1 := fun h ↦ hne (Fin.ext h)
  rcases mem_clauseBlock he with rfl | rfl | rfl <;>
    rcases mem_clauseBlock he' with rfl | rfl | rfl <;>
    simp only at hc
  · -- pair vs pair: the input's `Nodup`, spent here
    have hsym := pairSym_inj hc.symm
    have hmap : (cs.map fun p ↦ s(p.1, p.2))[i.1]'(by rw [List.length_map]; exact i.isLt)
        = (cs.map fun p ↦ s(p.1, p.2))[i'.1]'(by rw [List.length_map]; exact i'.isLt) := by
      rw [List.getElem_map, List.getElem_map]
      exact hsym
    exact hii (hcs.getElem_inj_iff.mp hmap)
  · exact pairSym_ne_attachSym hc.symm
  · exact pairSym_ne_attachSym hc.symm
  · exact pairSym_ne_attachSym hc
  · have := (attachSym_inj hc.symm).2
    simp only [Fin.mk.injEq] at this
    omega
  · have := (attachSym_inj hc.symm).2
    simp only [Fin.mk.injEq] at this
    omega
  · exact pairSym_ne_attachSym hc
  · have := (attachSym_inj hc.symm).2
    simp only [Fin.mk.injEq] at this
    omega
  · have := (attachSym_inj hc.symm).2
    simp only [Fin.mk.injEq] at this
    omega

/-- **Faithfulness of the whole list**: with distinct input pairs, the edge
list names each edge of the graph exactly once. -/
theorem nodup_cutEdgeSyms {cs : List (Literal (Fin m) × Literal (Fin m))}
    (hcs : (cs.map fun p ↦ s(p.1, p.2)).Nodup) :
    (edgeSyms (cutEdges m cs)).Nodup := by
  have hrail_lad : ∀ s ∈ (railEdges m cs.length).map fun e ↦ s(e.1, e.2),
      s ∉ (ladderEdges m cs.length).map fun e ↦ s(e.1, e.2) := by
    intro s hs hs'
    simp only [railEdges, railColumn, ladderEdges, ladderBlock, ladderPath,
      List.map_flatMap, List.map_map, List.map_cons, List.map_nil,
      List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_finRange, true_and, Function.comp_apply] at hs hs'
    obtain ⟨k, j, rfl⟩ := hs
    obtain ⟨w, j', hc | hc | hc⟩ := hs' <;>
      rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨-, h1⟩ <;> exact absurd h1 (by simp)
  have hrail_clause : ∀ s ∈ (railEdges m cs.length).map fun e ↦ s(e.1, e.2),
      s ∉ (clauseEdges cs).map fun e ↦ s(e.1, e.2) := by
    intro s hs hs'
    simp only [railEdges, railColumn, List.map_flatMap, List.map_map,
      List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply] at hs
    obtain ⟨k, j, rfl⟩ := hs
    simp only [clauseEdges, List.map_flatMap, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at hs'
    obtain ⟨i, e, he, hc⟩ := hs'
    rcases mem_clauseBlock he with rfl | rfl | rfl <;>
      rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨-, h1⟩ <;>
      exact absurd h1 (by simp [litNodeOf])
  have hlad_clause : ∀ s ∈ (ladderEdges m cs.length).map fun e ↦ s(e.1, e.2),
      s ∉ (clauseEdges cs).map fun e ↦ s(e.1, e.2) := by
    intro s hs hs'
    simp only [ladderEdges, ladderBlock, ladderPath, List.map_flatMap,
      List.map_cons, List.map_nil, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_finRange, true_and] at hs
    simp only [clauseEdges, List.map_flatMap, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at hs'
    obtain ⟨i, e, he, hc⟩ := hs'
    obtain ⟨w, j, rfl | rfl | rfl⟩ := hs <;>
      rcases mem_clauseBlock he with rfl | rfl | rfl <;>
      · rcases Sym2.eq_iff.mp hc with ⟨-, h2⟩ | ⟨h2, -⟩ <;>
          exact absurd h2 (by simp [litNodeOf])
  rw [edgeSyms, cutEdges, List.map_append, List.map_append, List.nodup_append,
    List.nodup_append]
  refine ⟨⟨nodup_railSyms m cs.length, nodup_ladderSyms m cs.length,
    fun a ha b hb hab ↦ hrail_lad a ha (hab ▸ hb)⟩, nodup_clauseSyms hcs,
    fun a ha b hb hab ↦ ?_⟩
  subst hab
  rw [List.mem_append] at ha
  rcases ha with ha | ha
  · exact hrail_clause a ha hb
  · exact hlad_clause a ha hb

/-- The bridge, spent once: with distinct input pairs the cut is a `countP`
over the edge list. Stated as its own lemma because `rw` cannot unfold
`cutGraph` under `cutSize`'s instance argument, while term-mode defeq can. -/
theorem cutSize_cutGraph {cs : List (Literal (Fin m) × Literal (Fin m))}
    (hcs : (cs.map fun p ↦ s(p.1, p.2)).Nodup) (χ : CutNode m cs.length → Bool) :
    cutSize (cutGraph m cs) χ = (cutEdges m cs).countP fun e ↦ χ e.1 != χ e.2 :=
  cutSize_ofEdgeList (loopless_cutEdges cs) (nodup_cutEdgeSyms hcs) χ

/-! ## The clause count under an aligned partition -/

/-- **A block's crossing count, exactly**: with the `F`-rail aligned at `c`,
each block contributes twice its "some side bit is off `c`" indicator —
whether or not the pair edge is present. The guarded case is where the empty
clause's image lands: both attachments read the same literal node, so they are
both good or both bad, and the count is still `2 · indicator`. -/
theorem countP_clauseBlock {χ : CutNode m q → Bool} {c : Bool}
    (hF : ∀ j, χ (railNode false j) = c)
    (p : Literal (Fin m) × Literal (Fin m)) (i : Fin q) :
    (clauseBlock p i).countP (fun e ↦ χ e.1 != χ e.2)
      = 2 * (if (χ (litNodeOf p.1) != c) || (χ (litNodeOf p.2) != c) then 1 else 0) := by
  rw [clauseBlock]
  by_cases hpq : (litNodeOf p.1 : CutNode m q) = litNodeOf p.2
  · rw [if_pos hpq, List.nil_append]
    simp only [List.countP_cons, List.countP_nil, hF, hpq]
    cases χ (litNodeOf p.2) <;> cases c <;> simp
  · rw [if_neg hpq, List.singleton_append]
    simp only [List.countP_cons, List.countP_nil, hF]
    cases hA : χ (litNodeOf p.1) <;> cases hB : χ (litNodeOf p.2) <;> cases c <;> simp

/-- Reading the partition at a literal's node computes the literal under the
read-off assignment — the bridge between a block's side bits and `PairSat`.
This is where the ladder anti-alignment is spent: a negative literal's node
must be the positive node's complement. -/
theorem litSide_eq {χ : CutNode m q → Bool} {c : Bool}
    (hlit : ∀ w, χ (litNode false w) = !χ (litNode true w)) (l : Literal (Fin m)) :
    (χ (litNodeOf l) != c) = decide (l.Holds fun w ↦ χ (litNode (q := q) true w) != c) := by
  obtain ⟨w, b⟩ := l
  cases b
  · change (χ (litNode false w) != c) = decide ((χ (litNode true w) != c) = false)
    rw [hlit w]
    cases χ (litNode true w) <;> cases c <;> rfl
  · change (χ (litNode true w) != c) = decide ((χ (litNode true w) != c) = true)
    cases χ (litNode true w) <;> cases c <;> rfl

/-- **The clause count under an aligned partition**: `F`-rail aligned at `c`,
every literal pair anti-aligned — the crossing clause edges number exactly
twice the pairs the read-off assignment satisfies. Both directions of the
export consume this lemma. -/
theorem countP_clauseEdges {cs : List (Literal (Fin m) × Literal (Fin m))}
    {χ : CutNode m cs.length → Bool} {c : Bool}
    (hF : ∀ j, χ (railNode false j) = c)
    (hlit : ∀ w, χ (litNode false w) = !χ (litNode true w)) :
    (clauseEdges cs).countP (fun e ↦ χ e.1 != χ e.2)
      = 2 * numSatPairs (fun w ↦ χ (litNode true w) != c) cs := by
  have hcond : ∀ i : Fin cs.length,
      ((χ (litNodeOf (cs[i.1]'i.isLt).1) != c) || (χ (litNodeOf (cs[i.1]'i.isLt).2) != c))
        = decide (PairSat (fun w ↦ χ (litNode true w) != c) (cs[i.1]'i.isLt)) := by
    intro i
    rw [litSide_eq hlit, litSide_eq hlit]
    by_cases h1 : (cs[i.1]'i.isLt).1.Holds (fun w ↦ χ (litNode true w) != c) <;>
      by_cases h2 : (cs[i.1]'i.isLt).2.Holds (fun w ↦ χ (litNode true w) != c) <;>
      simp [PairSat, h1, h2]
  have hblock : ∀ i ∈ List.finRange cs.length,
      (clauseBlock (cs[i.1]'i.isLt) i).countP (fun e ↦ χ e.1 != χ e.2)
        = 2 * (if decide (PairSat (fun w ↦ χ (litNode true w) != c) (cs[i.1]'i.isLt)) = true
            then 1 else 0) := by
    intro i _
    rw [countP_clauseBlock hF (cs[i.1]'i.isLt) i, hcond i]
  rw [clauseEdges, countP_flatMap, List.map_congr_left hblock, sum_map_two_mul]
  congr 1
  rw [numSatPairs, countP_eq_sum_map, ← map_finRange_getElem cs fun p ↦
    if decide (PairSat (fun w ↦ χ (litNode true w) != c) p) = true then 1 else 0]

/-! ## The constructed partition -/

/-- The partition built from an assignment: the `T`-rail on the true side, the
`F`-rail on the false side, each variable's literal nodes and ladder split by
its truth value. -/
def framePart (τ : Fin m → Bool) : CutNode m q → Bool
  | Sum.inl (b, _) => b
  | Sum.inr (Sum.inl (b, w, _)) => τ w == b
  | Sum.inr (Sum.inr (b, w)) => τ w == b

@[simp] theorem framePart_railNode (τ : Fin m → Bool) (b : Bool) (j : Fin (3 * q + 1)) :
    framePart τ (railNode (m := m) b j) = b := rfl

@[simp] theorem framePart_ladNode (τ : Fin m → Bool) (b : Bool) (w : Fin m)
    (j : Fin (3 * q + 1)) : framePart τ (ladNode b w j) = (τ w == b) := rfl

@[simp] theorem framePart_litNode (τ : Fin m → Bool) (b : Bool) (w : Fin m) :
    framePart (q := q) τ (litNode b w) = (τ w == b) := rfl

/-- **The forward count**: the constructed partition cuts the frame entirely
and each clause block twice per satisfied pair. -/
theorem cutSize_framePart {cs : List (Literal (Fin m) × Literal (Fin m))}
    (hcs : (cs.map fun p ↦ s(p.1, p.2)).Nodup) (τ : Fin m → Bool) :
    cutSize (cutGraph m cs) (framePart τ)
      = frameCount m cs.length + 2 * numSatPairs τ cs := by
  rw [cutSize_cutGraph hcs, cutEdges, List.countP_append, List.countP_append]
  have hrail : (railEdges m cs.length).countP
      (fun e ↦ framePart τ e.1 != framePart τ e.2)
      = (3 * cs.length + 1) * (3 * cs.length + 1) := by
    rw [← length_railEdges m cs.length, List.countP_eq_length]
    intro e he
    simp only [railEdges, railColumn, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at he
    obtain ⟨k, j, rfl⟩ := he
    simp
  have hlad : (ladderEdges m cs.length).countP
      (fun e ↦ framePart τ e.1 != framePart τ e.2)
      = m * ((3 * cs.length + 1) * 3) := by
    rw [← length_ladderEdges m cs.length, List.countP_eq_length]
    intro e he
    simp only [ladderEdges, ladderBlock, ladderPath, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and] at he
    obtain ⟨w, j, rfl | rfl | rfl⟩ := he <;> cases hw : τ w <;> simp [hw]
  have hclause := countP_clauseEdges (cs := cs) (χ := framePart τ) (c := false)
    (fun j ↦ rfl) (fun w ↦ by simp)
  have hτ : (fun w ↦ framePart (q := cs.length) τ (litNode true w) != false) = τ := by
    funext w
    simp
  rw [hτ] at hclause
  rw [hrail, hlad, hclause, frameCount]

/-! ## The amplification: misalignment overwhelms the budget

A split `F`-rail pair makes every column pay one bad edge; a co-sided literal
pair makes every rung of its ladder pay one. Either way `R = 3q + 1` bad
edges, which the at most `3q` clause edges cannot repay — so a partition
within budget is aligned, and the aligned count applies. -/

theorem le_countP_railEdges_of_split {χ : CutNode m q → Bool}
    {j₁ j₂ : Fin (3 * q + 1)}
    (hne : χ (railNode (m := m) false j₁) ≠ χ (railNode false j₂)) :
    3 * q + 1 ≤ (railEdges m q).countP fun e ↦ !(χ e.1 != χ e.2) := by
  rw [railEdges, countP_flatMap]
  have h1 : ∀ k ∈ List.finRange (3 * q + 1),
      1 ≤ (railColumn m q k).countP fun e ↦ !(χ e.1 != χ e.2) := by
    intro k _
    have hpos : 0 < (railColumn m q k).countP fun e ↦ !(χ e.1 != χ e.2) := by
      refine List.countP_pos_iff.mpr ?_
      by_cases hk : χ (railNode true k) = χ (railNode false j₁)
      · exact ⟨(railNode true k, railNode false j₁),
          List.mem_map_of_mem (List.mem_finRange _), by simp [hk]⟩
      · have hk2 : χ (railNode true k) = χ (railNode false j₂) := by
          cases h1 : χ (railNode false j₁) <;> cases h2 : χ (railNode false j₂) <;>
            cases h3 : χ (railNode true k) <;> simp_all
        exact ⟨(railNode true k, railNode false j₂),
          List.mem_map_of_mem (List.mem_finRange _), by simp [hk2]⟩
    omega
  calc 3 * q + 1
      = ((List.finRange (3 * q + 1)).map fun _ ↦ 1).sum := by
        rw [sum_map_const (g := fun _ ↦ 1) (m := 1) fun _ _ ↦ rfl,
          List.length_finRange, Nat.mul_one]
    _ ≤ _ := sum_map_le_sum_map h1

theorem le_countP_ladderEdges_of_cosided {χ : CutNode m q → Bool} {w : Fin m}
    (hw : χ (litNode (q := q) false w) = χ (litNode true w)) :
    3 * q + 1 ≤ (ladderEdges m q).countP fun e ↦ !(χ e.1 != χ e.2) := by
  have hblock : 3 * q + 1 ≤ (ladderBlock m q w).countP fun e ↦ !(χ e.1 != χ e.2) := by
    rw [ladderBlock, countP_flatMap]
    have h1 : ∀ j ∈ List.finRange (3 * q + 1),
        1 ≤ (ladderPath m q w j).countP fun e ↦ !(χ e.1 != χ e.2) := by
      intro j _
      rw [ladderPath]
      simp only [List.countP_cons, List.countP_nil]
      rw [hw]
      cases h1 : χ (litNode true w) <;> cases h2 : χ (ladNode false w j) <;>
        cases h3 : χ (ladNode true w j) <;> simp
    calc 3 * q + 1
        = ((List.finRange (3 * q + 1)).map fun _ ↦ 1).sum := by
          rw [sum_map_const (g := fun _ ↦ 1) (m := 1) fun _ _ ↦ rfl,
            List.length_finRange, Nat.mul_one]
      _ ≤ _ := sum_map_le_sum_map h1
  rw [ladderEdges, countP_flatMap]
  exact le_trans hblock
    (le_sum_map_of_mem (g := fun w' ↦ (ladderBlock m q w').countP fun e ↦ !(χ e.1 != χ e.2))
      (List.mem_finRange w))

/-! ## The two directions -/

/-- **The backward direction**: a partition reaching the aligned threshold
must itself be aligned, and then the aligned count reads off an assignment
reaching the pair threshold. -/
theorem exists_le_numSatPairs {cs : List (Literal (Fin m) × Literal (Fin m))}
    (hcs : (cs.map fun p ↦ s(p.1, p.2)).Nodup) {χ : CutNode m cs.length → Bool} {t : ℕ}
    (h : frameCount m cs.length + 2 * t ≤ cutSize (cutGraph m cs) χ) :
    ∃ τ : Fin m → Bool, t ≤ numSatPairs τ cs := by
  rw [cutSize_cutGraph hcs] at h
  have hsplit : (cutEdges m cs).countP (fun e ↦ χ e.1 != χ e.2)
      = (railEdges m cs.length).countP (fun e ↦ χ e.1 != χ e.2)
        + (ladderEdges m cs.length).countP (fun e ↦ χ e.1 != χ e.2)
        + (clauseEdges cs).countP (fun e ↦ χ e.1 != χ e.2) := by
    rw [cutEdges, List.countP_append, List.countP_append]
  have hsplitBad : (cutEdges m cs).countP (fun e ↦ !(χ e.1 != χ e.2))
      = (railEdges m cs.length).countP (fun e ↦ !(χ e.1 != χ e.2))
        + (ladderEdges m cs.length).countP (fun e ↦ !(χ e.1 != χ e.2))
        + (clauseEdges cs).countP (fun e ↦ !(χ e.1 != χ e.2)) := by
    rw [cutEdges, List.countP_append, List.countP_append]
  have hgoodbad := countP_add_countP_not (cutEdges m cs) (fun e ↦ χ e.1 != χ e.2)
  have hlen := length_cutEdges (m := m) cs
  have hclen := length_clauseEdges_le cs
  have hfc : frameCount m cs.length
      = (3 * cs.length + 1) * (3 * cs.length + 1) + m * ((3 * cs.length + 1) * 3) := rfl
  -- the bad budget
  have hbad : (cutEdges m cs).countP (fun e ↦ !(χ e.1 != χ e.2)) ≤ 3 * cs.length := by
    omega
  -- alignment
  let j0 : Fin (3 * cs.length + 1) := ⟨0, by omega⟩
  have hF : ∀ j, χ (railNode false j) = χ (railNode false j0) := by
    intro j
    by_contra hne
    have := le_countP_railEdges_of_split (χ := χ) hne
    omega
  have hlit : ∀ w, χ (litNode false w) = !χ (litNode true w) := by
    intro w
    by_contra hne
    have hco : χ (litNode false w) = χ (litNode true w) := by
      cases h1 : χ (litNode false w) <;> cases h2 : χ (litNode true w) <;> simp_all
    have := le_countP_ladderEdges_of_cosided (χ := χ) hco
    omega
  -- the aligned count
  have hclause := countP_clauseEdges (cs := cs) (χ := χ) (c := χ (railNode false j0))
    hF hlit
  have hgr : (railEdges m cs.length).countP (fun e ↦ χ e.1 != χ e.2)
      ≤ (3 * cs.length + 1) * (3 * cs.length + 1) :=
    le_trans List.countP_le_length (le_of_eq (length_railEdges m cs.length))
  have hgl : (ladderEdges m cs.length).countP (fun e ↦ χ e.1 != χ e.2)
      ≤ m * ((3 * cs.length + 1) * 3) :=
    le_trans List.countP_le_length (le_of_eq (length_ladderEdges m cs.length))
  exact ⟨fun w ↦ χ (litNode true w) != χ (railNode false j0), by omega⟩

/-- **The export**: the framework graph has a cut of `frameCount + 2t` exactly
when some assignment satisfies `t` of the pairs. The whole reduction below
consumes only this statement. -/
theorem cutAtLeast_iff {cs : List (Literal (Fin m) × Literal (Fin m))}
    (hcs : (cs.map fun p ↦ s(p.1, p.2)).Nodup) (t : ℕ) :
    (∃ χ : CutNode m cs.length → Bool,
        frameCount m cs.length + 2 * t ≤ cutSize (cutGraph m cs) χ)
      ↔ ∃ τ : Fin m → Bool, t ≤ numSatPairs τ cs := by
  constructor
  · rintro ⟨χ, hχ⟩
    exact exists_le_numSatPairs hcs hχ
  · rintro ⟨τ, hτ⟩
    refine ⟨framePart τ, ?_⟩
    rw [cutSize_framePart hcs]
    omega

end Hardness

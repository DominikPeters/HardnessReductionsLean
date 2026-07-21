import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import HardnessReductions.Graph.EdgeFamily
import HardnessReductions.Graph.HamiltonianCircuit
import HardnessReductions.Graph.VertexCover

/-!
# VERTEX COVER → HAMILTONIAN CIRCUIT

Garey–Johnson's Theorem 3.4. Each edge of the input graph becomes a twelve-node
*cover-testing component*; the components at a vertex `v` are strung into a
*chain*; `k` *selector* nodes are joined to both ends of every chain. A
Hamiltonian circuit must run through each chain either not at all or from end to
end, and the selectors ration the chains it may enter to `k` of them — so the
circuits correspond to the covers of size `k`.

## The component

Component `j` (the `j`-th listed edge, endpoints `endpt (j, false)` and
`endpt (j, true)`) has nodes `covNode j b r` for `b : Bool`, `r : Fin 6`:
Garey–Johnson's `(v, e, i)` with `i = r + 1`. Its fourteen edges are the two
five-rung ladders `covNode j b r — covNode j b (r + 1)` and the four crosses

```
(j, b, 0) — (j, !b, 2)        (j, b, 3) — (j, !b, 5)
```

for both `b`. The *ports* are `r = 0` and `r = 5`; every other node's
neighbours all lie inside the component, which is what makes the component
analysis local (see the mode lemma).

## Orientation

Every family is emitted in ascending order of

```
hcRank (selNode i) = 0            hcRank (covNode j b r) = 1 + 12 * j + 2 * r + b
```

so that all four faithfulness obligations discharge through `symInjOn_of_rank`.
The rank is why the crosses are written `(j, b, 0) — (j, !b, 2)` rather than
Garey–Johnson's `(j, b, 2) — (j, !b, 0)`: no rank at all can orient the latter
form, since it would have to place both `(F,2) < (T,0)` and `(T,2) < (F,0)`.
For the same reason a chain's link edges run from port `5` to port `0` of a
*later* component — occurrence lists are in listed order, and a listed edge
never joins a vertex to itself.
-/

namespace Hardness

variable {V : Type*}

variable [DecidableEq V]

/-! ## The nodes -/

/-- A node of the gadget graph: one of `k` selectors, or one of the twelve nodes
of one of the `m` cover-testing components. An `abbrev`, so `DecidableEq` and
`Fintype` are found structurally. -/
abbrev HCNode (k m : ℕ) : Type := Fin k ⊕ (Fin m × Bool × Fin 6)

variable {k m : ℕ}

/-- The selector node: Garey–Johnson's `a_i`. -/
def selNode (i : Fin k) : HCNode k m := Sum.inl i

/-- The component node: Garey–Johnson's `(v, e, i)`, with `e` the `j`-th listed
edge, `v` its `b`-side endpoint, and `i = r + 1`. -/
def covNode (j : Fin m) (b : Bool) (r : Fin 6) : HCNode k m := Sum.inr (j, b, r)

/-- The component node a slot's `r`-th rung names. -/
def slotNode (jb : Fin m × Bool) (r : Fin 6) : HCNode k m := covNode jb.1 jb.2 r

@[simp] theorem selNode_inj {i i' : Fin k} : (selNode i : HCNode k m) = selNode i' ↔ i = i' := by
  simp [selNode]

@[simp] theorem covNode_inj {j j' : Fin m} {b b' : Bool} {r r' : Fin 6} :
    (covNode j b r : HCNode k m) = covNode j' b' r' ↔ j = j' ∧ b = b' ∧ r = r' := by
  simp [covNode, Prod.ext_iff]

@[simp] theorem selNode_ne_covNode {i : Fin k} {j : Fin m} {b : Bool} {r : Fin 6} :
    (selNode i : HCNode k m) ≠ covNode j b r := by simp [selNode, covNode]

@[simp] theorem covNode_ne_selNode {i : Fin k} {j : Fin m} {b : Bool} {r : Fin 6} :
    (covNode j b r : HCNode k m) ≠ selNode i := by simp [selNode, covNode]

/-- The orientation rank: selectors below every component node, components in
listed order, and inside a component the rungs in order with the `true` side
above the `false` one. Every family emits ascending pairs. -/
def hcRank : HCNode k m → ℕ
  | Sum.inl _ => 0
  | Sum.inr (j, b, r) => 1 + 12 * j.1 + 2 * r.1 + (if b then 1 else 0)

@[simp] theorem hcRank_selNode (i : Fin k) : hcRank (selNode i : HCNode k m) = 0 := rfl

@[simp] theorem hcRank_covNode (j : Fin m) (b : Bool) (r : Fin 6) :
    hcRank (covNode j b r : HCNode k m) = 1 + 12 * j.1 + 2 * r.1 + (if b then 1 else 0) := rfl

/-! ## The component families

The two families inside a component. Both are indexed by the component together
with a side and a slot number, and both ascend `hcRank`. -/

/-- The rungs: `covNode j b r — covNode j b (r + 1)` for `r < 5`, both sides. -/
def rungFam (k m : ℕ) : EdgeFamily (Fin m × Bool × Fin 5) (HCNode k m) where
  idx := List.finRange m ×ˢ ([false, true] ×ˢ List.finRange 5)
  edge := fun jbr ↦ (covNode jbr.1 jbr.2.1 jbr.2.2.castSucc, covNode jbr.1 jbr.2.1 jbr.2.2.succ)

/-- The crosses: `covNode j b 0 — covNode j !b 2` and `covNode j b 3 —
covNode j !b 5`, both sides. Garey–Johnson write the first as
`{(u, e, 3), (v, e, 1)}`; ours is the same unoriented edge, named from its
lower end so that the family ascends `hcRank`. -/
def crossFam (k m : ℕ) : EdgeFamily (Fin m × Bool × Bool) (HCNode k m) where
  idx := List.finRange m ×ˢ ([false, true] ×ˢ [false, true])
  edge := fun jbt ↦
    cond jbt.2.2 (covNode jbt.1 jbt.2.1 3, covNode jbt.1 (!jbt.2.1) 5)
      (covNode jbt.1 jbt.2.1 0, covNode jbt.1 (!jbt.2.1) 2)

theorem symInjOn_rungFam : (rungFam k m).SymInjOn := by
  refine (rungFam k m).symInjOn_of_rank hcRank (fun ⟨j, b, r⟩ _ ↦ ?_) ?_
  · simp only [rungFam, hcRank_covNode, Fin.val_castSucc, Fin.val_succ]
    omega
  · rintro ⟨j, b, r⟩ - ⟨j', b', r'⟩ - h
    simpa [rungFam, Prod.ext_iff, Fin.castSucc_inj] using h

theorem symInjOn_crossFam : (crossFam k m).SymInjOn := by
  refine (crossFam k m).symInjOn_of_rank hcRank (fun ⟨j, b, t⟩ _ ↦ ?_) ?_
  · cases b <;> cases t <;> simp [crossFam]
  · rintro ⟨j, b, t⟩ - ⟨j', b', t'⟩ - h
    cases t <;> cases t' <;> simp_all [crossFam, Prod.ext_iff]

/-! ## Consecutive pairs

A chain threads the components of one vertex in occurrence order, so its edges
are named by the *consecutive pairs* of the occurrence list. The three facts a
faithful family needs — that the entries are `Nodup`, that their components come
from the list, and how many entries a given element heads or tails — are all
proved by the same two-step induction. -/

variable {α : Type*}

/-- The consecutive pairs of a list: `[a, b, c] ↦ [(a, b), (b, c)]`. -/
def consecPairs : List α → List (α × α)
  | a :: b :: t => (a, b) :: consecPairs (b :: t)
  | _ => []

@[simp] theorem consecPairs_nil : consecPairs ([] : List α) = [] := rfl

@[simp] theorem consecPairs_singleton (a : α) : consecPairs [a] = [] := rfl

@[simp] theorem consecPairs_cons_cons (a b : α) (t : List α) :
    consecPairs (a :: b :: t) = (a, b) :: consecPairs (b :: t) := rfl

theorem mem_of_mem_consecPairs {p : α × α} :
    ∀ {l : List α}, p ∈ consecPairs l → p.1 ∈ l ∧ p.2 ∈ l := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      intro hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · exact ⟨List.mem_cons_of_mem _ (ih hp).1, List.mem_cons_of_mem _ (ih hp).2⟩

/-- **Propagation along a list.** A property carried by every consecutive pair
and holding at the head holds throughout. This is what walks a chain: the
forward direction reaches the head of a chain from its selector, then every
later component by one link at a time. -/
theorem forall_of_head_of_consecPairs {P : α → Prop} :
    ∀ {l : List α}, (∀ p ∈ consecPairs l, P p.1 → P p.2) →
      (∀ a, l.head? = some a → P a) → ∀ x ∈ l, P x := by
  intro l
  induction l with
  | nil => intro _ _ x hx; simp at hx
  | cons a t ih =>
    intro hstep hhead x hx
    have ha : P a := hhead a rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · cases t with
      | nil => simp at hx
      | cons c t' =>
        refine ih (fun p hp ↦ hstep p (List.mem_cons_of_mem _ hp)) ?_ x hx
        intro a' ha'
        obtain rfl : a' = c := by simpa using ha'.symm
        exact hstep (a, a') List.mem_cons_self ha

/-- Consecutive pairs commute with a relabelling. The certificate reads a
chain through a numbering of the slots, so it needs to know that numbering the
occurrences and then pairing them gives the same chain as pairing and then
numbering. -/
theorem consecPairs_map {β : Type*} (f : α → β) : ∀ l : List α,
    consecPairs (l.map f) = (consecPairs l).map fun p ↦ (f p.1, f p.2) := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [List.map_cons, List.map_cons, consecPairs_cons_cons, consecPairs_cons_cons,
        List.map_cons, ← List.map_cons (f := f) (a := b) (l := t'), ih]

theorem nodup_consecPairs : ∀ {l : List α}, l.Nodup → (consecPairs l).Nodup := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      intro hnd
      refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih hnd.of_cons⟩
      exact (List.nodup_cons.mp hnd).1 (mem_of_mem_consecPairs hmem).1

/-- **Consecutive pairs are pairs of consecutive positions.** The form the chain
propagation reads: with the list duplicate-free, a slot's position determines
both its predecessor and its successor, and the propagation becomes an induction
on the position rather than a search along the list. -/
theorem mem_consecPairs_iff_getElem? {a d : α} : ∀ {l : List α},
    (a, d) ∈ consecPairs l ↔ ∃ n, l[n]? = some a ∧ l[n + 1]? = some d := by
  intro l
  induction l with
  | nil => simp
  | cons x r ih =>
    cases r with
    | nil =>
      simp only [consecPairs_singleton, List.not_mem_nil, false_iff]
      rintro ⟨n, -, h2⟩
      simp at h2
    | cons y r' =>
      rw [consecPairs_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (heq | ⟨n, h1, h2⟩)
        · simp only [Prod.mk.injEq] at heq
          exact ⟨0, by simp [heq.1], by simp [heq.2]⟩
        · exact ⟨n + 1, by simpa using h1, by simpa using h2⟩
      · rintro ⟨n, h1, h2⟩
        cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h1 h2
          exact Or.inl (by rw [h1, h2])
        | succ m => exact Or.inr ⟨m, by simpa using h1, by simpa using h2⟩

/-- A duplicate-free list is at each of its elements only once. -/
theorem getElem?_inj_of_nodup {l : List α} (hnd : l.Nodup) {n n' : ℕ} {a : α}
    (h : l[n]? = some a) (h' : l[n']? = some a) : n = n' := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hn', he⟩ := List.getElem?_eq_some_iff.mp h'
  exact (hnd.getElem_inj_iff.mp he).symm

/-- A slot has at most one predecessor along a duplicate-free chain. -/
theorem eq_of_mem_consecPairs_right {l : List α} (hnd : l.Nodup) {a a' d : α}
    (h : (a, d) ∈ consecPairs l) (h' : (a', d) ∈ consecPairs l) : a = a' := by
  obtain ⟨n, hn, hn1⟩ := mem_consecPairs_iff_getElem?.mp h
  obtain ⟨n', hn', hn1'⟩ := mem_consecPairs_iff_getElem?.mp h'
  have hne : n = n' := by
    have := getElem?_inj_of_nodup hnd hn1 hn1'
    omega
  subst hne
  exact Option.some_injective _ (hn.symm.trans hn')

/-- And at most one successor. -/
theorem eq_of_mem_consecPairs_left {l : List α} (hnd : l.Nodup) {a d d' : α}
    (h : (a, d) ∈ consecPairs l) (h' : (a, d') ∈ consecPairs l) : d = d' := by
  obtain ⟨n, hn, hn1⟩ := mem_consecPairs_iff_getElem?.mp h
  obtain ⟨n', hn', hn1'⟩ := mem_consecPairs_iff_getElem?.mp h'
  obtain rfl : n = n' := getElem?_inj_of_nodup hnd hn hn'
  exact Option.some_injective _ (hn1.symm.trans hn1')

/-- **A slot has a predecessor exactly when it does not head its chain.** The
dichotomy the forward direction's port count turns on: at port `0` the chosen
edge going out of the component is the link back to the predecessor, or, for the
first occurrence, the edge to a selector. -/
theorem exists_mem_consecPairs_right_iff {l : List α} (hnd : l.Nodup) {d : α} (hd : d ∈ l) :
    (∃ a, (a, d) ∈ consecPairs l) ↔ l.head? ≠ some d := by
  constructor
  · rintro ⟨a, h⟩ hhead
    obtain ⟨n, -, hn1⟩ := mem_consecPairs_iff_getElem?.mp h
    rw [List.head?_eq_getElem?] at hhead
    have := getElem?_inj_of_nodup hnd hhead hn1
    omega
  · intro hhead
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hd
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hn
    cases n with
    | zero => exact absurd (by rw [List.head?_eq_getElem?]; exact hn) hhead
    | succ p =>
      exact ⟨l[p], mem_consecPairs_iff_getElem?.mpr
        ⟨p, List.getElem?_eq_getElem (by omega), hn⟩⟩

/-- Dually: a slot has a successor exactly when it does not end its chain. -/
theorem exists_mem_consecPairs_left_iff {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l) :
    (∃ d, (a, d) ∈ consecPairs l) ↔ l.getLast? ≠ some a := by
  constructor
  · rintro ⟨d, h⟩ hlast
    obtain ⟨n, hn, hn1⟩ := mem_consecPairs_iff_getElem?.mp h
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hn1
    rw [List.getLast?_eq_getElem?] at hlast
    have := getElem?_inj_of_nodup hnd hlast hn
    omega
  · intro hlast
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hn
    have hne : n + 1 ≠ l.length := by
      rintro heq
      rw [List.getLast?_eq_getElem?, show l.length - 1 = n by omega] at hlast
      exact hlast hn
    exact ⟨l[n + 1], mem_consecPairs_iff_getElem?.mpr
      ⟨n, hn, List.getElem?_eq_getElem (by omega)⟩⟩

/-! ## The chain families

The two families that leave a component. A chain runs through the occurrence
list of one vertex, so its links are the consecutive pairs of that list, joining
port `5` of one component to port `0` of the next; the two *terminal* slots of a
chain are joined to every selector. Both families range over a list `vs` of the
vertices carrying a chain — supplied by the caller, and required only to be
`Nodup` (a vertex with no occurrence contributes nothing, so `vs` may safely
list isolated vertices as well). -/

variable {es : List (V × V)} {vs : List V}

/-- The steps of the chains: consecutive occurrences of a listed vertex. Named,
because the backward direction reads it as a relation on slots — `(a, c)` is in
it exactly when `c` follows `a` along some chain. -/
def chainIdx (es : List (V × V)) (vs : List V) :
    List ((Fin es.length × Bool) × (Fin es.length × Bool)) :=
  vs.flatMap fun v ↦ consecPairs (occ es v)

/-- The links of the chains: port `5` of each occurrence to port `0` of the
next. A chain, not a cycle — there is no wraparound edge, and that is what makes
a Hamiltonian circuit enter a chain at one end and leave at the other. -/
def linkFam (k : ℕ) (es : List (V × V)) (vs : List V) :
    EdgeFamily ((Fin es.length × Bool) × (Fin es.length × Bool)) (HCNode k es.length) where
  idx := chainIdx es vs
  edge := fun ac ↦ (slotNode ac.1 5, slotNode ac.2 0)

/-- The two terminal slots of a vertex's chain, each tagged with the port a
selector attaches to: the first occurrence at port `0`, the last at port `5`. A
vertex occurring once contributes both ports of its single component; a vertex
with no occurrence contributes nothing. -/
def endSlots (es : List (V × V)) (v : V) : List ((Fin es.length × Bool) × Fin 6) :=
  match occ es v with
  | [] => []
  | a :: t => [(a, 0), ((a :: t).getLast (List.cons_ne_nil a t), 5)]

/-- The terminal slots of all the chains, each tagged with its port. -/
def endIdx (es : List (V × V)) (vs : List V) : List ((Fin es.length × Bool) × Fin 6) :=
  vs.flatMap (endSlots es)

/-- The selector edges: every selector to both ends of every chain. The
attachment is deliberately complete bipartite — it is what lets the backward
direction count chains against selectors. -/
def selFam (k : ℕ) (es : List (V × V)) (vs : List V) :
    EdgeFamily (Fin k × ((Fin es.length × Bool) × Fin 6)) (HCNode k es.length) where
  idx := List.finRange k ×ˢ endIdx es vs
  edge := fun iar ↦ (selNode iar.1, slotNode iar.2.1 iar.2.2)

theorem mem_chainIdx {ac : (Fin es.length × Bool) × (Fin es.length × Bool)} :
    ac ∈ chainIdx es vs ↔ ∃ v ∈ vs, ac ∈ consecPairs (occ es v) :=
  List.mem_flatMap

theorem mem_endIdx {p : (Fin es.length × Bool) × Fin 6} :
    p ∈ endIdx es vs ↔ ∃ v ∈ vs, p ∈ endSlots es v :=
  List.mem_flatMap

theorem mem_occ_of_mem_endSlots {v : V} {p : (Fin es.length × Bool) × Fin 6}
    (h : p ∈ endSlots es v) : p.1 ∈ occ es v := by
  rcases hoc : occ es v with _ | ⟨a, t⟩
  · rw [endSlots, hoc] at h; simp at h
  · rw [endSlots, hoc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hp | hp
    · rw [hp]; exact List.mem_cons_self
    · rw [hp]; exact List.getLast_mem _

theorem nodup_endSlots (es : List (V × V)) (v : V) : (endSlots es v).Nodup := by
  rcases hoc : occ es v with _ | ⟨a, t⟩
  · rw [endSlots, hoc]; simp
  · rw [endSlots, hoc]; simp

/-- The terminal slot at port `0` is the head of the chain. -/
theorem mem_endSlots_zero_iff {v : V} {a : Fin es.length × Bool} :
    (a, (0 : Fin 6)) ∈ endSlots es v ↔ (occ es v).head? = some a := by
  rcases hoc : occ es v with _ | ⟨x, t⟩
  · rw [endSlots, hoc]; simp
  · rw [endSlots, hoc]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.head?_cons,
      Option.some.injEq]
    constructor
    · rintro (⟨rfl, -⟩ | ⟨-, h⟩)
      · rfl
      · exact absurd h (by decide)
    · rintro rfl
      exact Or.inl ⟨rfl, trivial⟩

/-- The terminal slot at port `5` is the last of the chain. -/
theorem mem_endSlots_five_iff {v : V} {a : Fin es.length × Bool} :
    (a, (5 : Fin 6)) ∈ endSlots es v ↔ (occ es v).getLast? = some a := by
  rcases hoc : occ es v with _ | ⟨x, t⟩
  · rw [endSlots, hoc]; simp
  · rw [endSlots, hoc, @List.getLast?_eq_some_getLast _ _ (List.cons_ne_nil x t)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Option.some.injEq]
    constructor
    · rintro (⟨-, h⟩ | ⟨rfl, -⟩)
      · exact absurd h (by decide)
      · rfl
    · rintro rfl
      exact Or.inr ⟨rfl, trivial⟩

/-- The two chain families are indexed by slots, and a slot names its vertex, so
`Nodup` across the vertex list is free. -/
theorem nodup_flatMap_slots {β : Type*} (f : V → List β) (g : β → Fin es.length × Bool)
    (hvs : vs.Nodup) (hnd : ∀ v ∈ vs, (f v).Nodup)
    (hg : ∀ v : V, ∀ p ∈ f v, g p ∈ occ es v) :
    (vs.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨hnd, hvs.imp_of_mem fun _ _ hne p hp hp' ↦ ?_⟩
  exact hne ((mem_occ.mp (hg _ p hp)).symm.trans (mem_occ.mp (hg _ p hp')))

theorem nodup_linkFam_idx (k : ℕ) (hvs : vs.Nodup) : (linkFam k es vs).idx.Nodup :=
  nodup_flatMap_slots _ Prod.fst hvs (fun v _ ↦ nodup_consecPairs (nodup_occ es v))
    fun _ _ hp ↦ (mem_of_mem_consecPairs hp).1

theorem nodup_selFam_idx (k : ℕ) (hvs : vs.Nodup) : (selFam k es vs).idx.Nodup :=
  (List.nodup_finRange k).product
    (nodup_flatMap_slots _ Prod.fst hvs (fun v _ ↦ nodup_endSlots es v)
      fun _ _ hp ↦ mem_occ_of_mem_endSlots hp)

/-- The link family joins two component nodes, so it is the one family whose
`SymInjOn` cannot go through the rank — see `Graph/EdgeFamily.lean`. It needs no
input hypothesis either: the two ports `5` and `0` differ, so the swapped case
of `Sym2.eq_iff` is impossible outright. -/
theorem symInjOn_linkFam (k : ℕ) : (linkFam k es vs).SymInjOn := by
  rintro ⟨a, c⟩ - ⟨a', c'⟩ - h
  simp only [EdgeFamily.sym, linkFam, slotNode] at h
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · simp only [covNode_inj] at h₁ h₂
    simp [Prod.ext_iff, h₁.1, h₁.2.1, h₂.1, h₂.2.1]
  · simp at h₁

theorem symInjOn_selFam (k : ℕ) : (selFam k es vs).SymInjOn := by
  refine (selFam k es vs).symInjOn_of_rank hcRank (fun ⟨i, a, r⟩ _ ↦ ?_) ?_
  · simp only [selFam, slotNode, hcRank_selNode, hcRank_covNode]
    omega
  · rintro ⟨i, a, r⟩ - ⟨i', a', r'⟩ - h
    simpa [selFam, slotNode, Prod.ext_iff, and_assoc] using h

/-! ## The gadget graph

The four families concatenated. Faithfulness — no loop, no edge named twice —
is the input to every counting argument, and the six cross-family obligations
all fall to the *ports*: as unordered pairs of rung numbers the families use
`{r, r+1}`, `{0, 2}` and `{3, 5}`, `{5, 0}`, and a selector edge is not a pair
of component nodes at all. -/

/-- The fourteen edges of every cover-testing component: the rungs and the
crosses. Kept as its own list because the backward direction's analysis of a
component is entirely local — an interior node's neighbours are exactly its
neighbours here. -/
def compEdges (k m : ℕ) : List (HCNode k m × HCNode k m) :=
  (rungFam k m).list ++ (crossFam k m).list

/-- The gadget's edge list. -/
def hcEdges (k : ℕ) (es : List (V × V)) (vs : List V) :
    List (HCNode k es.length × HCNode k es.length) :=
  compEdges k es.length ++ (linkFam k es vs).list ++ (selFam k es vs).list

/-- The gadget graph: `k` selectors and a cover-testing component per listed
edge, the components at a vertex chained in occurrence order. -/
def hcGraph (k : ℕ) (es : List (V × V)) (vs : List V) : SimpleGraph (HCNode k es.length) :=
  ofEdgeList (hcEdges k es vs)

/-- Named, per the instance-budget rule: search must not rediscover the equality
of a sum of products at every use, nor unfold `hcGraph` to find its adjacency
decidable. -/
instance instDecEqHCNode (k m : ℕ) : DecidableEq (HCNode k m) := inferInstance

instance instFintypeHCNode (k m : ℕ) : Fintype (HCNode k m) := inferInstance

instance instDecAdjHcGraph (k : ℕ) (es : List (V × V)) (vs : List V) :
    DecidableRel (hcGraph k es vs).Adj := by
  unfold hcGraph
  infer_instance

theorem loopless_hcEdges (k : ℕ) (es : List (V × V)) (vs : List V) :
    ∀ e ∈ hcEdges k es vs, e.1 ≠ e.2 := by
  have hrung : ∀ e ∈ (rungFam k es.length).list, e.1 ≠ e.2 := by
    refine EdgeFamily.loopless_list _ fun ⟨j, b, r⟩ _ ↦ ?_
    simp [rungFam, Fin.ext_iff]
  have hcross : ∀ e ∈ (crossFam k es.length).list, e.1 ≠ e.2 := by
    refine EdgeFamily.loopless_list _ fun ⟨j, b, t⟩ _ ↦ ?_
    cases t <;> simp [crossFam]
  have hlink : ∀ e ∈ (linkFam k es vs).list, e.1 ≠ e.2 := by
    refine EdgeFamily.loopless_list _ fun ⟨a, c⟩ _ ↦ ?_
    simp [linkFam, slotNode]
  have hsel : ∀ e ∈ (selFam k es vs).list, e.1 ≠ e.2 := by
    refine EdgeFamily.loopless_list _ fun ⟨i, a, r⟩ _ ↦ ?_
    simp [selFam, slotNode]
  intro e he
  simp only [hcEdges, compEdges, List.mem_append] at he
  rcases he with ((he | he) | he) | he
  exacts [hrung e he, hcross e he, hlink e he, hsel e he]

theorem nodup_hcEdgeSyms (k : ℕ) (es : List (V × V)) {vs : List V} (hvs : vs.Nodup) :
    (edgeSyms (hcEdges k es vs)).Nodup := by
  have hrc : ∀ s ∈ edgeSyms (rungFam k es.length).list,
      s ∉ edgeSyms (crossFam k es.length).list := by
    refine EdgeFamily.disjoint_edgeSyms _ _ ?_
    rintro ⟨j, b, r⟩ - ⟨j', b', t⟩ -
    cases t <;> fin_cases r <;> simp [EdgeFamily.sym, rungFam, crossFam]
  have hrl : ∀ s ∈ edgeSyms (rungFam k es.length).list,
      s ∉ edgeSyms (linkFam k es vs).list := by
    refine EdgeFamily.disjoint_edgeSyms _ _ ?_
    rintro ⟨j, b, r⟩ - ⟨a, c⟩ -
    fin_cases r <;> simp [EdgeFamily.sym, rungFam, linkFam, slotNode]
  have hcl : ∀ s ∈ edgeSyms (crossFam k es.length).list,
      s ∉ edgeSyms (linkFam k es vs).list := by
    refine EdgeFamily.disjoint_edgeSyms _ _ ?_
    rintro ⟨j, b, t⟩ - ⟨a, c⟩ -
    cases t <;> simp [EdgeFamily.sym, crossFam, linkFam, slotNode]
  have hsel : ∀ s ∈ edgeSyms (compEdges k es.length ++ (linkFam k es vs).list),
      s ∉ edgeSyms (selFam k es vs).list := by
    intro s hs hs'
    rw [EdgeFamily.edgeSyms_list, List.mem_map] at hs'
    obtain ⟨⟨i, a, r⟩, -, rfl⟩ := hs'
    simp only [compEdges, edgeSyms_append, List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · rw [EdgeFamily.edgeSyms_list, List.mem_map] at hs
      obtain ⟨⟨j, b, r'⟩, -, h⟩ := hs
      simp [EdgeFamily.sym, rungFam, selFam, slotNode] at h
    · rw [EdgeFamily.edgeSyms_list, List.mem_map] at hs
      obtain ⟨⟨j, b, t⟩, -, h⟩ := hs
      cases t <;> simp [EdgeFamily.sym, crossFam, selFam, slotNode] at h
    · rw [EdgeFamily.edgeSyms_list, List.mem_map] at hs
      obtain ⟨⟨a', c'⟩, -, h⟩ := hs
      simp [EdgeFamily.sym, linkFam, selFam, slotNode] at h
  have hbool : ([false, true] : List Bool).Nodup := by decide
  rw [hcEdges]
  refine nodup_edgeSyms_append (nodup_edgeSyms_append (nodup_edgeSyms_append
    ((rungFam k es.length).nodup_edgeSyms_list
      ((List.nodup_finRange _).product (hbool.product (List.nodup_finRange _)))
      symInjOn_rungFam)
    ((crossFam k es.length).nodup_edgeSyms_list
      ((List.nodup_finRange _).product (hbool.product hbool)) symInjOn_crossFam) hrc)
    ((linkFam k es vs).nodup_edgeSyms_list (nodup_linkFam_idx k hvs) (symInjOn_linkFam k)) ?_)
    ((selFam k es vs).nodup_edgeSyms_list (nodup_selFam_idx k hvs) (symInjOn_selFam k)) hsel
  intro s hs
  rw [compEdges, edgeSyms_append, List.mem_append] at hs
  rcases hs with hs | hs
  · exact hrl s hs
  · exact hcl s hs

/-! ## The neighbourhood inventory

The table of who is adjacent to whom, and the fact that makes the backward
direction *local*: outside its two ports, a component node's neighbours all lie
inside its own component. The chain families touch a component only at ports `0`
and `5`, so an interior node of a component sees nothing else. -/

/-- Adjacency inside a component, as a table on side-and-rung pairs: same side
and consecutive rungs, or opposite sides at `(0, 2)` or `(3, 5)`. -/
def CompAdj (b : Bool) (r : Fin 6) (b' : Bool) (r' : Fin 6) : Prop :=
  (b = b' ∧ (r.1 + 1 = r'.1 ∨ r'.1 + 1 = r.1)) ∨
    (b ≠ b' ∧ ((r = 0 ∧ r' = 2) ∨ (r = 2 ∧ r' = 0) ∨ (r = 3 ∧ r' = 5) ∨ (r = 5 ∧ r' = 3)))

instance (b : Bool) (r : Fin 6) (b' : Bool) (r' : Fin 6) : Decidable (CompAdj b r b' r') := by
  unfold CompAdj; infer_instance

theorem mem_rungFam_idx (i : Fin m × Bool × Fin 5) : i ∈ (rungFam k m).idx := by
  obtain ⟨j, b, r⟩ := i
  refine List.mem_product.mpr ⟨List.mem_finRange j, List.mem_product.mpr ⟨?_, List.mem_finRange r⟩⟩
  cases b <;> simp

theorem mem_crossFam_idx (i : Fin m × Bool × Bool) : i ∈ (crossFam k m).idx := by
  obtain ⟨j, b, t⟩ := i
  refine List.mem_product.mpr ⟨List.mem_finRange j, List.mem_product.mpr ⟨?_, ?_⟩⟩ <;>
    [cases b; cases t] <;> simp

/-! ## Construction adjacencies

The cheap direction of the inventory: the edges the construction *puts* into the
graph, one lemma per family. The forward direction's witness graph is a subgraph
of this one, and these are what it is checked against. -/

theorem adj_hcGraph_rung (k : ℕ) (es : List (V × V)) (vs : List V)
    (j : Fin es.length) (b : Bool) (s : Fin 5) :
    (hcGraph k es vs).Adj (covNode j b s.castSucc) (covNode j b s.succ) :=
  adj_of_mem_ofEdgeList (by simp [Fin.ext_iff])
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (mem_rungFam_idx (j, b, s))))))

theorem adj_hcGraph_crossLow (k : ℕ) (es : List (V × V)) (vs : List V)
    (j : Fin es.length) (b : Bool) :
    (hcGraph k es vs).Adj (covNode j b 0) (covNode j (!b) 2) :=
  adj_of_mem_ofEdgeList (by simp)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (mem_crossFam_idx (j, b, false))))))

theorem adj_hcGraph_crossHigh (k : ℕ) (es : List (V × V)) (vs : List V)
    (j : Fin es.length) (b : Bool) :
    (hcGraph k es vs).Adj (covNode j b 3) (covNode j (!b) 5) :=
  adj_of_mem_ofEdgeList (by simp)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (mem_crossFam_idx (j, b, true))))))

theorem adj_hcGraph_link (k : ℕ) {a c : Fin es.length × Bool}
    (h : (a, c) ∈ chainIdx es vs) :
    (hcGraph k es vs).Adj (slotNode a 5) (slotNode c 0) :=
  adj_of_mem_ofEdgeList (by simp [slotNode])
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (h : (a, c) ∈ (linkFam k es vs).idx))))

theorem adj_hcGraph_sel {k : ℕ} (i : Fin k) {a : Fin es.length × Bool} {r : Fin 6}
    (h : (a, r) ∈ endIdx es vs) :
    (hcGraph k es vs).Adj (selNode i) (slotNode a r) :=
  adj_of_mem_ofEdgeList (by simp [slotNode])
    (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_product.mpr ⟨List.mem_finRange i, h⟩ : (i, a, r) ∈ (selFam k es vs).idx)))

/-- **The component table.** Both directions: a component node's neighbours in
the component graph are the ones `CompAdj` lists, all in its own component. -/
theorem adj_compEdges_iff (j : Fin m) (b : Bool) (r : Fin 6) (x : HCNode k m) :
    (ofEdgeList (compEdges k m)).Adj (covNode j b r) x ↔
      ∃ b' r', x = covNode j b' r' ∧ CompAdj b r b' r' := by
  constructor
  · intro hadj
    rw [adj_ofEdgeList_iff, compEdges, edgeSyms_append, List.mem_append] at hadj
    obtain ⟨-, hmem⟩ := hadj
    rcases hmem with hmem | hmem
    · rw [EdgeFamily.edgeSyms_list, List.mem_map] at hmem
      obtain ⟨⟨j₀, b₀, r₀⟩, -, h⟩ := hmem
      simp only [EdgeFamily.sym, rungFam] at h
      rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp h₁
        exact ⟨b₀, r₀.succ, h₂.symm, Or.inl ⟨rfl, Or.inl (by simp)⟩⟩
      · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp h₂
        exact ⟨b₀, r₀.castSucc, h₁.symm, Or.inl ⟨rfl, Or.inr (by simp)⟩⟩
    · rw [EdgeFamily.edgeSyms_list, List.mem_map] at hmem
      obtain ⟨⟨j₀, b₀, t⟩, -, h⟩ := hmem
      cases t <;> simp only [EdgeFamily.sym, crossFam, cond_false, cond_true] at h
      · rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp h₁
          exact ⟨!b₀, 2, h₂.symm, Or.inr ⟨by simp, by simp⟩⟩
        · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp h₂
          exact ⟨!(!b₀), 0, by rw [← h₁, Bool.not_not], Or.inr ⟨by simp, by simp⟩⟩
      · rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp h₁
          exact ⟨!b₀, 5, h₂.symm, Or.inr ⟨by simp, by simp⟩⟩
        · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp h₂
          exact ⟨!(!b₀), 3, by rw [← h₁, Bool.not_not], Or.inr ⟨by simp, by simp⟩⟩
  · rintro ⟨b', r', rfl, h⟩
    have hlow : ∀ c : Bool, (ofEdgeList (compEdges k m)).Adj (covNode j c 0) (covNode j (!c) 2) :=
      fun c ↦ adj_of_mem_ofEdgeList (by simp) (List.mem_append_right _
        (List.mem_map_of_mem (mem_crossFam_idx (j, c, false))))
    have hhigh : ∀ c : Bool, (ofEdgeList (compEdges k m)).Adj (covNode j c 3) (covNode j (!c) 5) :=
      fun c ↦ adj_of_mem_ofEdgeList (by simp) (List.mem_append_right _
        (List.mem_map_of_mem (mem_crossFam_idx (j, c, true))))
    have hrung : ∀ (c : Bool) (s : Fin 5),
        (ofEdgeList (compEdges k m)).Adj (covNode j c s.castSucc) (covNode j c s.succ) :=
      fun c s ↦ adj_of_mem_ofEdgeList (by simp [Fin.ext_iff])
        (List.mem_append_left _ (List.mem_map_of_mem (mem_rungFam_idx (j, c, s))))
    rcases h with ⟨rfl, hr | hr⟩ | ⟨hbb, hr⟩
    · have hlt : r.1 < 5 := by have := r'.isLt; omega
      have hadj := hrung b ⟨r.1, hlt⟩
      rwa [show (⟨r.1, hlt⟩ : Fin 5).castSucc = r from Fin.ext rfl,
        show (⟨r.1, hlt⟩ : Fin 5).succ = r' from Fin.ext (by simpa using hr)] at hadj
    · have hlt : r'.1 < 5 := by have := r.isLt; omega
      have hadj := (hrung b ⟨r'.1, hlt⟩).symm
      rwa [show (⟨r'.1, hlt⟩ : Fin 5).castSucc = r' from Fin.ext rfl,
        show (⟨r'.1, hlt⟩ : Fin 5).succ = r from Fin.ext (by simpa using hr)] at hadj
    · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb'
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlow b
      · have hadj := (hlow (!b)).symm; rwa [Bool.not_not] at hadj
      · exact hhigh b
      · have hadj := (hhigh (!b)).symm; rwa [Bool.not_not] at hadj

/-- The entries of the two chain families meet a component only at its ports. -/
theorem port_of_mem_endSlots {v : V} {p : (Fin es.length × Bool) × Fin 6}
    (h : p ∈ endSlots es v) : p.2 = 0 ∨ p.2 = 5 := by
  rcases hoc : occ es v with _ | ⟨a, t⟩
  · rw [endSlots, hoc] at h; simp at h
  · rw [endSlots, hoc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hp | hp <;> simp [hp]

/-- **Interiority**: away from its ports, a component node's adjacencies in the
gadget are exactly its adjacencies in its own component. The whole backward
analysis of a component rests on this line. -/
theorem adj_hcGraph_interior {j : Fin es.length} {b : Bool} {r : Fin 6}
    (hr0 : r ≠ 0) (hr5 : r ≠ 5) (x : HCNode k es.length) :
    (hcGraph k es vs).Adj (covNode j b r) x ↔
      (ofEdgeList (compEdges k es.length)).Adj (covNode j b r) x := by
  have hlink : s(covNode j b r, x) ∉ edgeSyms (linkFam k es vs).list := by
    rw [EdgeFamily.edgeSyms_list]
    intro hmem
    obtain ⟨⟨a, c⟩, -, h⟩ := List.mem_map.mp hmem
    simp only [EdgeFamily.sym, linkFam, slotNode] at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact hr5 (covNode_inj.mp h₁).2.2.symm
    · exact hr0 (covNode_inj.mp h₂).2.2.symm
  have hsel : s(covNode j b r, x) ∉ edgeSyms (selFam k es vs).list := by
    rw [EdgeFamily.edgeSyms_list]
    intro hmem
    obtain ⟨⟨i, a, r'⟩, hidx, h⟩ := List.mem_map.mp hmem
    have hr' : r' = 0 ∨ r' = 5 := by
      obtain ⟨-, hidx⟩ := List.mem_product.mp hidx
      obtain ⟨v, -, hv⟩ := mem_endIdx.mp hidx
      exact port_of_mem_endSlots hv
    simp only [EdgeFamily.sym, selFam, slotNode] at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact absurd h₁ (by simp)
    · rcases hr' with rfl | rfl
      · exact hr0 (covNode_inj.mp h₂).2.2.symm
      · exact hr5 (covNode_inj.mp h₂).2.2.symm
  rw [hcGraph, adj_ofEdgeList_iff, adj_ofEdgeList_iff, hcEdges, edgeSyms_append,
    edgeSyms_append, List.mem_append, List.mem_append]
  tauto

/-- Interiority and the table, composed: the form the component analysis reads.
At an interior rung the neighbours are named by `CompAdj`, which is decidable,
so each concrete rung's neighbourhood is a `decide` away. -/
theorem adj_hcGraph_interior_iff {j : Fin es.length} {b : Bool} {r : Fin 6}
    (hr0 : r ≠ 0) (hr5 : r ≠ 5) (x : HCNode k es.length) :
    (hcGraph k es vs).Adj (covNode j b r) x ↔
      ∃ b' r', x = covNode j b' r' ∧ CompAdj b r b' r' :=
  (adj_hcGraph_interior hr0 hr5 x).trans (adj_compEdges_iff j b r x)

/-- **The forcing anchors.** The two nodes `covNode j b 1` and `covNode j b 4`
have degree exactly two, so a Hamiltonian circuit is obliged to use both of
their edges — the fact the whole component analysis is levered on. -/
theorem neighborFinset_covNode_one (k : ℕ) (es : List (V × V)) (vs : List V)
    (j : Fin es.length) (b : Bool) :
    (hcGraph k es vs).neighborFinset (covNode j b 1) = {covNode j b 0, covNode j b 2} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, adj_hcGraph_interior_iff (by decide) (by decide)]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    revert h
    cases b <;> cases b' <;> fin_cases r' <;> simp [CompAdj, Fin.ext_iff]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨b, 0, rfl, Or.inl ⟨rfl, Or.inr (by decide)⟩⟩
    · exact ⟨b, 2, rfl, Or.inl ⟨rfl, Or.inl (by decide)⟩⟩

theorem neighborFinset_covNode_four (k : ℕ) (es : List (V × V)) (vs : List V)
    (j : Fin es.length) (b : Bool) :
    (hcGraph k es vs).neighborFinset (covNode j b 4) = {covNode j b 3, covNode j b 5} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, adj_hcGraph_interior_iff (by decide) (by decide)]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    revert h
    cases b <;> cases b' <;> fin_cases r' <;> simp [CompAdj, Fin.ext_iff]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨b, 3, rfl, Or.inl ⟨rfl, Or.inr (by decide)⟩⟩
    · exact ⟨b, 5, rfl, Or.inl ⟨rfl, Or.inl (by decide)⟩⟩

theorem degree_covNode_one (k : ℕ) (es : List (V × V)) (vs : List V)
    (j : Fin es.length) (b : Bool) : (hcGraph k es vs).degree (covNode j b 1) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_covNode_one]
  exact Finset.card_pair (by simp)

theorem degree_covNode_four (k : ℕ) (es : List (V × V)) (vs : List V)
    (j : Fin es.length) (b : Bool) : (hcGraph k es vs).degree (covNode j b 4) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_covNode_four]
  exact Finset.card_pair (by simp)

theorem neighborFinset_covNode_two (k : ℕ) (es : List (V × V)) (vs : List V)
    (j : Fin es.length) (b : Bool) :
    (hcGraph k es vs).neighborFinset (covNode j b 2) =
      {covNode j b 1, covNode j b 3, covNode j (!b) 0} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, adj_hcGraph_interior_iff (by decide) (by decide)]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    revert h
    cases b <;> cases b' <;> fin_cases r' <;> simp [CompAdj, Fin.ext_iff]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨b, 1, rfl, Or.inl ⟨rfl, Or.inr (by decide)⟩⟩
    · exact ⟨b, 3, rfl, Or.inl ⟨rfl, Or.inl (by decide)⟩⟩
    · exact ⟨!b, 0, rfl, Or.inr ⟨by simp, by decide⟩⟩

theorem neighborFinset_covNode_three (k : ℕ) (es : List (V × V)) (vs : List V)
    (j : Fin es.length) (b : Bool) :
    (hcGraph k es vs).neighborFinset (covNode j b 3) =
      {covNode j b 2, covNode j b 4, covNode j (!b) 5} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, adj_hcGraph_interior_iff (by decide) (by decide)]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    revert h
    cases b <;> cases b' <;> fin_cases r' <;> simp [CompAdj, Fin.ext_iff]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨b, 2, rfl, Or.inl ⟨rfl, Or.inr (by decide)⟩⟩
    · exact ⟨b, 4, rfl, Or.inl ⟨rfl, Or.inl (by decide)⟩⟩
    · exact ⟨!b, 5, rfl, Or.inr ⟨by simp, by decide⟩⟩

/-! ## The port inventory

The complement of interiority: at a component's two ports the chain families
*do* reach in, and the backward direction has to know exactly what they reach
with. Two internal neighbours — one rung, one cross — and then, from outside,
the link to the adjacent occurrence and the selectors, each present exactly
when the corresponding index list says so. -/

theorem adj_compEdges_zero (j : Fin m) (b : Bool) (x : HCNode k m) :
    (ofEdgeList (compEdges k m)).Adj (covNode j b 0) x ↔
      x = covNode j b 1 ∨ x = covNode j (!b) 2 := by
  rw [adj_compEdges_iff]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    revert h
    cases b <;> cases b' <;> fin_cases r' <;> simp [CompAdj, Fin.ext_iff]
  · rintro (rfl | rfl)
    · exact ⟨b, 1, rfl, Or.inl ⟨rfl, Or.inl (by decide)⟩⟩
    · exact ⟨!b, 2, rfl, Or.inr ⟨by simp, by decide⟩⟩

theorem adj_compEdges_five (j : Fin m) (b : Bool) (x : HCNode k m) :
    (ofEdgeList (compEdges k m)).Adj (covNode j b 5) x ↔
      x = covNode j b 4 ∨ x = covNode j (!b) 3 := by
  rw [adj_compEdges_iff]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    revert h
    cases b <;> cases b' <;> fin_cases r' <;> simp [CompAdj, Fin.ext_iff]
  · rintro (rfl | rfl)
    · exact ⟨b, 4, rfl, Or.inl ⟨rfl, Or.inr (by decide)⟩⟩
    · exact ⟨!b, 3, rfl, Or.inr ⟨by simp, by decide⟩⟩

/-- The gadget's adjacency, split along the three lists it is concatenated
from — the working form for a node the chain families can reach. -/
theorem adj_hcGraph_iff (u x : HCNode k es.length) :
    (hcGraph k es vs).Adj u x ↔ u ≠ x ∧
      (s(u, x) ∈ edgeSyms (compEdges k es.length) ∨
        s(u, x) ∈ edgeSyms (linkFam k es vs).list ∨
        s(u, x) ∈ edgeSyms (selFam k es vs).list) := by
  rw [hcGraph, adj_ofEdgeList_iff, hcEdges, edgeSyms_append, edgeSyms_append,
    List.mem_append, List.mem_append, or_assoc]

/-- A link edge at port `0` names the *predecessor* occurrence. Its other
orientation is impossible outright: the ports `5` and `0` differ. -/
theorem mem_edgeSyms_linkFam_zero (j : Fin es.length) (b : Bool) (x : HCNode k es.length) :
    s(covNode j b 0, x) ∈ edgeSyms (linkFam k es vs).list ↔
      ∃ a, (a, (j, b)) ∈ chainIdx es vs ∧ x = slotNode a 5 := by
  rw [EdgeFamily.edgeSyms_list, List.mem_map]
  constructor
  · rintro ⟨⟨a, jc, bc⟩, hidx, h⟩
    simp only [EdgeFamily.sym, linkFam, slotNode] at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, -⟩ | ⟨hx, h₂⟩
    · exact absurd (covNode_inj.mp h₁).2.2 (by decide)
    · obtain ⟨rfl, rfl, -⟩ := covNode_inj.mp h₂
      exact ⟨a, hidx, hx.symm⟩
  · rintro ⟨a, hidx, rfl⟩
    exact ⟨(a, (j, b)), hidx, Sym2.eq_swap⟩

/-- A link edge at port `5` names the *successor* occurrence. -/
theorem mem_edgeSyms_linkFam_five (j : Fin es.length) (b : Bool) (x : HCNode k es.length) :
    s(covNode j b 5, x) ∈ edgeSyms (linkFam k es vs).list ↔
      ∃ c, ((j, b), c) ∈ chainIdx es vs ∧ x = slotNode c 0 := by
  rw [EdgeFamily.edgeSyms_list, List.mem_map]
  constructor
  · rintro ⟨⟨⟨ja, ba⟩, c⟩, hidx, h⟩
    simp only [EdgeFamily.sym, linkFam, slotNode] at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, hx⟩ | ⟨-, h₂⟩
    · obtain ⟨rfl, rfl, -⟩ := covNode_inj.mp h₁
      exact ⟨c, hidx, hx.symm⟩
    · exact absurd (covNode_inj.mp h₂).2.2 (by decide)
  · rintro ⟨c, hidx, rfl⟩
    exact ⟨((j, b), c), hidx, rfl⟩

/-- A selector edge at a port: present for *every* selector, and only when the
slot is a terminal one carrying that port. -/
theorem mem_edgeSyms_selFam_port (j : Fin es.length) (b : Bool) (r : Fin 6)
    (x : HCNode k es.length) :
    s(covNode j b r, x) ∈ edgeSyms (selFam k es vs).list ↔
      ((j, b), r) ∈ endIdx es vs ∧ ∃ i : Fin k, x = selNode i := by
  rw [EdgeFamily.edgeSyms_list, List.mem_map]
  constructor
  · rintro ⟨⟨i, ⟨ja, ba⟩, r'⟩, hidx, h⟩
    simp only [EdgeFamily.sym, selFam, slotNode] at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, -⟩ | ⟨hx, h₂⟩
    · exact absurd h₁ (by simp)
    · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp h₂
      exact ⟨(List.mem_product.mp hidx).2, i, hx.symm⟩
  · rintro ⟨hidx, i, rfl⟩
    exact ⟨(i, (j, b), r),
      List.mem_product.mpr ⟨List.mem_finRange i, hidx⟩, Sym2.eq_swap⟩

/-- **The port table, at port `0`.** -/
theorem adj_hcGraph_zero (j : Fin es.length) (b : Bool) (x : HCNode k es.length) :
    (hcGraph k es vs).Adj (covNode j b 0) x ↔
      x = covNode j b 1 ∨ x = covNode j (!b) 2 ∨
        (∃ a, (a, (j, b)) ∈ chainIdx es vs ∧ x = slotNode a 5) ∨
        (((j, b), (0 : Fin 6)) ∈ endIdx es vs ∧ ∃ i : Fin k, x = selNode i) := by
  rw [adj_hcGraph_iff, mem_edgeSyms_linkFam_zero, mem_edgeSyms_selFam_port]
  constructor
  · rintro ⟨hne, hc | hl | hs⟩
    · exact ((adj_compEdges_zero j b x).mp ((adj_ofEdgeList_iff _ _ _).mpr ⟨hne, hc⟩)).imp
        id Or.inl
    · exact Or.inr (Or.inr (Or.inl hl))
    · exact Or.inr (Or.inr (Or.inr hs))
  · intro h
    have hne : covNode j b 0 ≠ x := by
      rintro rfl
      rcases h with h | h | ⟨a, -, h⟩ | ⟨-, i, h⟩
      · exact absurd (covNode_inj.mp h).2.2 (by decide)
      · exact absurd (covNode_inj.mp h).2.2 (by decide)
      · exact absurd (covNode_inj.mp h).2.2 (by decide)
      · exact absurd h (by simp)
    refine ⟨hne, ?_⟩
    rcases h with h | h | hl | hs
    · exact Or.inl ((adj_ofEdgeList_iff _ _ _).mp
        ((adj_compEdges_zero j b x).mpr (Or.inl h))).2
    · exact Or.inl ((adj_ofEdgeList_iff _ _ _).mp
        ((adj_compEdges_zero j b x).mpr (Or.inr h))).2
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hs)

/-- **The port table, at port `5`.** -/
theorem adj_hcGraph_five (j : Fin es.length) (b : Bool) (x : HCNode k es.length) :
    (hcGraph k es vs).Adj (covNode j b 5) x ↔
      x = covNode j b 4 ∨ x = covNode j (!b) 3 ∨
        (∃ c, ((j, b), c) ∈ chainIdx es vs ∧ x = slotNode c 0) ∨
        (((j, b), (5 : Fin 6)) ∈ endIdx es vs ∧ ∃ i : Fin k, x = selNode i) := by
  rw [adj_hcGraph_iff, mem_edgeSyms_linkFam_five, mem_edgeSyms_selFam_port]
  constructor
  · rintro ⟨hne, hc | hl | hs⟩
    · exact ((adj_compEdges_five j b x).mp ((adj_ofEdgeList_iff _ _ _).mpr ⟨hne, hc⟩)).imp
        id Or.inl
    · exact Or.inr (Or.inr (Or.inl hl))
    · exact Or.inr (Or.inr (Or.inr hs))
  · intro h
    have hne : covNode j b 5 ≠ x := by
      rintro rfl
      rcases h with h | h | ⟨c, -, h⟩ | ⟨-, i, h⟩
      · exact absurd (covNode_inj.mp h).2.2 (by decide)
      · exact absurd (covNode_inj.mp h).2.2 (by decide)
      · exact absurd (covNode_inj.mp h).2.2 (by decide)
      · exact absurd h (by simp)
    refine ⟨hne, ?_⟩
    rcases h with h | h | hl | hs
    · exact Or.inl ((adj_ofEdgeList_iff _ _ _).mp
        ((adj_compEdges_five j b x).mpr (Or.inl h))).2
    · exact Or.inl ((adj_ofEdgeList_iff _ _ _).mp
        ((adj_compEdges_five j b x).mpr (Or.inr h))).2
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hs)

/-! ## The mode lemma

The one place the backward direction looks inside a component, and — worked out
in advance, it turns out — a case split on *two Booleans* rather than a search
over the fourteen edges.

Write `mid b` for "the cycle uses side `b`'s middle rung `(b,2) — (b,3)`". The
node `covNode j b 2` has exactly three neighbours in the gadget, all of them
inside its own component: `(b,1)`, `(b,3)` and the cross partner `(!b,0)`. The
first is *forced* into the cycle, because `(b,1)` has degree two; a cycle meets
`(b,2)` in exactly two edges; so **exactly one** of the middle rung and the
cross is used. The same count at `covNode j b 3` governs the other cross off
side `b`. So the four crosses are decided by the two bits `mid false`,
`mid true`, and the ports follow: `(b,0)`'s neighbours are `(b,1)` (forced), the
cross partner `(!b,2)`, and whatever lies outside the component, so the cycle
leaves the component at `(b,0)` exactly when that cross is unused — that is,
exactly when `mid (!b)` holds.

Two of the four cases are Garey–Johnson's modes (b) and (c), one is mode (a),
and the fourth — neither middle rung used, all four crosses used — is the
subcycle trap: the twelve nodes split into two 6-cycles carrying all their own
edges, which connectivity excludes — `exists_mid`, the one place in the whole
backward direction where a *global* property of the cycle is used, and the one
place `k ≥ 1` is spent. -/

section TwoSet

variable {W : Type*} [Finite W] {S : Set W} {a x y : W}

/-- A two-element set has no three distinct members. -/
theorem not_mem_of_ncard_eq_two (h : S.ncard = 2) (ha : a ∈ S) (hx : x ∈ S)
    (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) : y ∉ S := by
  intro hy
  have hsub : ({a, x, y} : Set W) ⊆ S := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    exacts [ha, hx, hy]
  have h3 : ({a, x, y} : Set W).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨a, x, y, hax, hay, hxy, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite S)
  omega

/-- Dually: a two-element set inside `{a, x, y}` that contains `a` but misses
`x` must contain `y`. -/
theorem mem_of_ncard_eq_two (h : S.ncard = 2) (ha : a ∈ S) (hsub : S ⊆ {a, x, y})
    (hax : a ≠ x) (hx : x ∉ S) : y ∈ S := by
  by_contra hy
  have hsub' : S ⊆ {a} := by
    intro z hz
    rcases hsub hz with rfl | rfl | rfl
    exacts [rfl, absurd hz hx, absurd hz hy]
  have := Set.ncard_le_ncard hsub' (Set.toFinite _)
  rw [h, Set.ncard_singleton] at this
  omega

/-- A two-element set has a member besides any given vertex. -/
theorem exists_mem_ne_of_ncard_eq_two (h : S.ncard = 2) (a : W) : ∃ y ∈ S, y ≠ a := by
  by_contra hc
  push Not at hc
  have hsub : S ⊆ ({a} : Set W) := fun z hz ↦ Set.mem_singleton_iff.mpr (hc z hz)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h, Set.ncard_singleton] at hle
  omega

/-- Two distinct known members exhaust a two-element set. -/
theorem eq_or_eq_of_ncard_eq_two (h : S.ncard = 2) (ha : a ∈ S) (hx : x ∈ S)
    (hax : a ≠ x) (hy : y ∈ S) : y = a ∨ y = x := by
  by_contra hc
  push Not at hc
  exact not_mem_of_ncard_eq_two h ha hx hax (fun he ↦ hc.1 he.symm) (fun he ↦ hc.2 he.symm) hy

end TwoSet

variable {k : ℕ} {es : List (V × V)} {vs : List V}

/-- The cycle's edges at a middle rung: exactly one of the rung `(b,2) — (b,3)`
and the cross `(b,2) — (!b,0)` is used. -/
theorem mid_iff_not_crossLow {a : HCNode k es.length} {p : (hcGraph k es vs).Walk a a}
    (hp : p.IsHamiltonianCycle) (j : Fin es.length) (b : Bool) :
    p.toSubgraph.Adj (covNode j b 2) (covNode j b 3) ↔
      ¬ p.toSubgraph.Adj (covNode j b 2) (covNode j (!b) 0) := by
  have hforced := adj_toSubgraph_iff_of_degree_eq_two hp (degree_covNode_one k es vs j b)
  have h21 : p.toSubgraph.Adj (covNode j b 2) (covNode j b 1) := by
    refine (p.toSubgraph.adj_symm ((hforced (covNode j b 2)).mpr ?_))
    rw [← SimpleGraph.mem_neighborFinset, neighborFinset_covNode_one]
    simp
  have hncard := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support (covNode j b 2))
  have hsub : p.toSubgraph.neighborSet (covNode j b 2) ⊆
      {covNode j b 1, covNode j (!b) 0, covNode j b 3} := by
    intro z hz
    have := p.toSubgraph.adj_sub hz
    rw [← SimpleGraph.mem_neighborFinset, neighborFinset_covNode_two] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)]
  constructor
  · intro hmid
    exact not_mem_of_ncard_eq_two hncard h21 hmid (by simp) (by simp) (by simp)
  · intro hcross
    exact mem_of_ncard_eq_two hncard h21 hsub (by simp) hcross

/-- The same count at the other middle rung: exactly one of the rung
`(b,2) — (b,3)` and the cross `(b,3) — (!b,5)` is used. Together with
`mid_iff_not_crossLow` this pins all four crosses to the two bits. -/
theorem mid_iff_not_crossHigh {a : HCNode k es.length} {p : (hcGraph k es vs).Walk a a}
    (hp : p.IsHamiltonianCycle) (j : Fin es.length) (b : Bool) :
    p.toSubgraph.Adj (covNode j b 3) (covNode j b 2) ↔
      ¬ p.toSubgraph.Adj (covNode j b 3) (covNode j (!b) 5) := by
  have hforced := adj_toSubgraph_iff_of_degree_eq_two hp (degree_covNode_four k es vs j b)
  have h34 : p.toSubgraph.Adj (covNode j b 3) (covNode j b 4) := by
    refine (p.toSubgraph.adj_symm ((hforced (covNode j b 3)).mpr ?_))
    rw [← SimpleGraph.mem_neighborFinset, neighborFinset_covNode_four]
    simp
  have hncard := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support (covNode j b 3))
  have hsub : p.toSubgraph.neighborSet (covNode j b 3) ⊆
      {covNode j b 4, covNode j (!b) 5, covNode j b 2} := by
    intro z hz
    have := p.toSubgraph.adj_sub hz
    rw [← SimpleGraph.mem_neighborFinset, neighborFinset_covNode_three] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)]
  constructor
  · intro hmid
    exact not_mem_of_ncard_eq_two hncard h34 hmid (by simp) (by simp) (by simp)
  · intro hcross
    exact mem_of_ncard_eq_two hncard h34 hsub (by simp) hcross

/-- **The port half, and with it the two-bit reading.** The cross at port
`(b,0)` is used exactly when the *other* side's middle rung is not — so the
cycle's second edge at `(b,0)` leaves the component exactly when side `!b`'s
middle rung is used. Side `b` of the component is entered and left precisely
when `mid (!b)` holds, which is the mode lemma of the design. -/
theorem crossLow_port_iff {a : HCNode k es.length} {p : (hcGraph k es vs).Walk a a}
    (hp : p.IsHamiltonianCycle) (j : Fin es.length) (b : Bool) :
    p.toSubgraph.Adj (covNode j b 0) (covNode j (!b) 2) ↔
      ¬ p.toSubgraph.Adj (covNode j (!b) 2) (covNode j (!b) 3) := by
  have h := mid_iff_not_crossLow hp j (!b)
  rw [Bool.not_not] at h
  rw [h, not_not]
  exact ⟨fun hx ↦ hx.symm, fun hx ↦ hx.symm⟩

/-- The same at the high port. -/
theorem crossHigh_port_iff {a : HCNode k es.length} {p : (hcGraph k es vs).Walk a a}
    (hp : p.IsHamiltonianCycle) (j : Fin es.length) (b : Bool) :
    p.toSubgraph.Adj (covNode j b 5) (covNode j (!b) 3) ↔
      ¬ p.toSubgraph.Adj (covNode j (!b) 3) (covNode j (!b) 2) := by
  have h := mid_iff_not_crossHigh hp j (!b)
  rw [Bool.not_not] at h
  rw [h, not_not]
  exact ⟨fun hx ↦ hx.symm, fun hx ↦ hx.symm⟩

/-- The outer rung at the low port is forced onto the cycle: `covNode j b 1` has
degree two. -/
theorem adj_toSubgraph_zero_one {a : HCNode k es.length} {p : (hcGraph k es vs).Walk a a}
    (hp : p.IsHamiltonianCycle) (j : Fin es.length) (b : Bool) :
    p.toSubgraph.Adj (covNode j b 0) (covNode j b 1) := by
  refine p.toSubgraph.adj_symm
    ((adj_toSubgraph_iff_of_degree_eq_two hp (degree_covNode_one k es vs j b)
      (covNode j b 0)).mpr ?_)
  rw [← SimpleGraph.mem_neighborFinset, neighborFinset_covNode_one]
  simp

/-- The outer rung at the high port, likewise. -/
theorem adj_toSubgraph_five_four {a : HCNode k es.length} {p : (hcGraph k es vs).Walk a a}
    (hp : p.IsHamiltonianCycle) (j : Fin es.length) (b : Bool) :
    p.toSubgraph.Adj (covNode j b 5) (covNode j b 4) := by
  refine p.toSubgraph.adj_symm
    ((adj_toSubgraph_iff_of_degree_eq_two hp (degree_covNode_four k es vs j b)
      (covNode j b 5)).mpr ?_)
  rw [← SimpleGraph.mem_neighborFinset, neighborFinset_covNode_four]
  simp

/-- **The mode lemma, global half — the subcycle trap is empty.** Were neither
middle rung used, all four crosses would be, and the component's twelve nodes
would carry all of their own cycle edges: at each port the two forced-and-crossed
edges already exhaust the cycle's quota of two, so nothing leaves. A Hamiltonian
cycle admits no such island (`forall_of_closed_toSubgraph`), and a single
selector — here is where `k ≥ 1` is spent — is the vertex outside it. -/
theorem exists_mid {a : HCNode k es.length} {p : (hcGraph k es vs).Walk a a}
    (hp : p.IsHamiltonianCycle) (i : Fin k) (j : Fin es.length) :
    ∃ b, p.toSubgraph.Adj (covNode j b 2) (covNode j b 3) := by
  by_contra hcon
  push Not at hcon
  have h01 := adj_toSubgraph_zero_one hp j
  have h54 := adj_toSubgraph_five_four hp j
  have hc0 : ∀ b, p.toSubgraph.Adj (covNode j b 0) (covNode j (!b) 2) :=
    fun b ↦ (crossLow_port_iff hp j b).mpr (hcon (!b))
  have hc5 : ∀ b, p.toSubgraph.Adj (covNode j b 5) (covNode j (!b) 3) :=
    fun b ↦ (crossHigh_port_iff hp j b).mpr fun h ↦ hcon (!b) h.symm
  have hclosed : ∀ x y, p.toSubgraph.Adj x y →
      (∃ b r, x = covNode j b r) → ∃ b r, y = covNode j b r := by
    rintro x y hadj ⟨b, r, rfl⟩
    by_cases hr0 : r = 0
    · subst hr0
      have hncard :=
        hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support (covNode j b 0))
      rcases eq_or_eq_of_ncard_eq_two hncard (h01 b) (hc0 b) (by simp [Fin.ext_iff]) hadj with
        rfl | rfl
      · exact ⟨b, 1, rfl⟩
      · exact ⟨!b, 2, rfl⟩
    · by_cases hr5 : r = 5
      · subst hr5
        have hncard :=
          hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support (covNode j b 5))
        rcases eq_or_eq_of_ncard_eq_two hncard (h54 b) (hc5 b) (by simp [Fin.ext_iff]) hadj with
          rfl | rfl
        · exact ⟨b, 4, rfl⟩
        · exact ⟨!b, 3, rfl⟩
      · obtain ⟨b', r', hy, -⟩ :=
          (adj_hcGraph_interior_iff hr0 hr5 y).mp (p.toSubgraph.adj_sub hadj)
        exact ⟨b', r', hy⟩
  obtain ⟨b, r, hb⟩ := forall_of_closed_toSubgraph hp hclosed ⟨false, 0, rfl⟩ (selNode i)
  exact absurd hb (by simp)

/-! ## Chain propagation

A component's side is *used* when the cycle enters and leaves it — by the mode
lemma, exactly when the other side's middle rung is on the cycle. The two
statements the rest of the proof reads off a used side are symmetric, and both
are the same *quota* argument: a port's two cycle edges are the forced outer
rung and one more, so any cycle edge at a port other than the rung and the cross
crowds the cross out, and crowding the cross out is what being used means.

Run forwards, the quota argument propagates usedness along a chain: a used side
must leave by its port `5`, the only exits there are the link to the next
occurrence and the selectors, and arriving at the next occurrence's port `0`
makes *it* used. -/

section Propagation

variable {o : HCNode k es.length} {p : (hcGraph k es vs).Walk o o}
  {c d : Fin es.length × Bool}

/-- **A used side.** The cycle enters and leaves this side of its component;
by the mode lemma that is exactly the condition that the *other* side's middle
rung lies on the cycle, and this is the form the propagation reads. -/
def SideUsed (p : (hcGraph k es vs).Walk o o) (c : Fin es.length × Bool) : Prop :=
  p.toSubgraph.Adj (covNode c.1 (!c.2) 2) (covNode c.1 (!c.2) 3)

/-- Used means the low port's cross is off the cycle. -/
theorem sideUsed_iff_not_crossLow (hp : p.IsHamiltonianCycle) (c : Fin es.length × Bool) :
    SideUsed p c ↔ ¬ p.toSubgraph.Adj (slotNode c 0) (covNode c.1 (!c.2) 2) := by
  simp only [slotNode]
  rw [crossLow_port_iff hp c.1 c.2, not_not]
  rfl

/-- Used means the high port's cross is off the cycle. -/
theorem sideUsed_iff_not_crossHigh (hp : p.IsHamiltonianCycle) (c : Fin es.length × Bool) :
    SideUsed p c ↔ ¬ p.toSubgraph.Adj (slotNode c 5) (covNode c.1 (!c.2) 3) := by
  simp only [slotNode]
  rw [crossHigh_port_iff hp c.1 c.2, not_not]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- **The quota argument at the low port.** A cycle edge at `(c,0)` that is
neither the forced rung nor the cross fills the port's second slot, so the cross
is off the cycle and the side is used. -/
theorem sideUsed_of_ext_zero (hp : p.IsHamiltonianCycle) {y : HCNode k es.length}
    (hadj : p.toSubgraph.Adj (slotNode c 0) y) (h1 : y ≠ covNode c.1 c.2 1)
    (h2 : y ≠ covNode c.1 (!c.2) 2) : SideUsed p c := by
  rw [sideUsed_iff_not_crossLow hp]
  have hncard :=
    hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support (slotNode c 0))
  exact not_mem_of_ncard_eq_two hncard (adj_toSubgraph_zero_one hp c.1 c.2) hadj
    (fun he ↦ h1 he.symm) (by simp [Fin.ext_iff]) h2

/-- The quota argument at the high port. -/
theorem sideUsed_of_ext_five (hp : p.IsHamiltonianCycle) {y : HCNode k es.length}
    (hadj : p.toSubgraph.Adj (slotNode c 5) y) (h4 : y ≠ covNode c.1 c.2 4)
    (h3 : y ≠ covNode c.1 (!c.2) 3) : SideUsed p c := by
  rw [sideUsed_iff_not_crossHigh hp]
  have hncard :=
    hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support (slotNode c 5))
  exact not_mem_of_ncard_eq_two hncard (adj_toSubgraph_five_four hp c.1 c.2) hadj
    (fun he ↦ h4 he.symm) (by simp [Fin.ext_iff]) h3

/-- **The propagation step.** A link edge on the cycle makes *both* of the sides
it joins used — the quota argument at each of its two ends. -/
theorem sideUsed_of_link (hp : p.IsHamiltonianCycle)
    (hadj : p.toSubgraph.Adj (slotNode c 5) (slotNode d 0)) :
    SideUsed p c ∧ SideUsed p d :=
  ⟨sideUsed_of_ext_five hp hadj (by simp [slotNode, Fin.ext_iff]) (by simp [slotNode, Fin.ext_iff]),
    sideUsed_of_ext_zero hp hadj.symm (by simp [slotNode, Fin.ext_iff])
      (by simp [slotNode, Fin.ext_iff])⟩

/-- A selector edge on the cycle at a port makes that side used. -/
theorem sideUsed_of_sel_zero (hp : p.IsHamiltonianCycle) {i : Fin k}
    (hadj : p.toSubgraph.Adj (slotNode c 0) (selNode i)) : SideUsed p c :=
  sideUsed_of_ext_zero hp hadj (by simp) (by simp)

theorem sideUsed_of_sel_five (hp : p.IsHamiltonianCycle) {i : Fin k}
    (hadj : p.toSubgraph.Adj (slotNode c 5) (selNode i)) : SideUsed p c :=
  sideUsed_of_ext_five hp hadj (by simp) (by simp)

/-! ### The chain, by position

A chain step joins consecutive positions of one occurrence list, so the
propagation is an induction on the position — upwards to the chain's far end
(with a fuel bound, since the list is finite) and downwards to its near one. -/

/-- The two ends of a chain step name the same vertex. -/
theorem endpt_eq_of_mem_chainIdx (h : (c, d) ∈ chainIdx es vs) : endpt es c = endpt es d := by
  obtain ⟨w, -, hw⟩ := mem_chainIdx.mp h
  rw [mem_occ.mp (mem_of_mem_consecPairs hw).1, mem_occ.mp (mem_of_mem_consecPairs hw).2]

/-- A chain step is a step of its vertex's occurrence list. -/
theorem getElem?_of_mem_chainIdx {v : V} (h : (c, d) ∈ chainIdx es vs) (hc : endpt es c = v) :
    ∃ n, (occ es v)[n]? = some c ∧ (occ es v)[n + 1]? = some d := by
  obtain ⟨w, -, hw⟩ := mem_chainIdx.mp h
  have hw' : endpt es c = w := mem_occ.mp (mem_of_mem_consecPairs hw).1
  have : w = v := by rw [← hw']; exact hc
  subst this
  exact mem_consecPairs_iff_getElem?.mp hw

theorem eq_of_getElem?_eq_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) {n n' : ℕ} {a : α}
    (hn : l[n]? = some a) (hn' : l[n']? = some a) : n = n' := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hn
  obtain ⟨hlt', he⟩ := List.getElem?_eq_some_iff.mp hn'
  exact hl.getElem_inj_iff.mp he.symm

/-- **A used side must leave at its high port**, and the only ways out are the
link to the next occurrence and the selectors. -/
theorem exit_five (hp : p.IsHamiltonianCycle) (h : SideUsed p c) :
    (∃ d, (c, d) ∈ chainIdx es vs ∧ p.toSubgraph.Adj (slotNode c 5) (slotNode d 0)) ∨
      (∃ i : Fin k, p.toSubgraph.Adj (slotNode c 5) (selNode i)) := by
  have hncard := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support (slotNode c 5))
  obtain ⟨y, hadj, hy4⟩ :=
    exists_mem_ne_of_ncard_eq_two hncard (covNode c.1 c.2 4)
  have hadj : p.toSubgraph.Adj (slotNode c 5) y := hadj
  have hy3 : y ≠ covNode c.1 (!c.2) 3 := by
    rintro rfl
    exact (sideUsed_iff_not_crossHigh hp c).mp h hadj
  rcases (adj_hcGraph_five c.1 c.2 y).mp (p.toSubgraph.adj_sub hadj) with
    h4 | h3 | ⟨d, hd, rfl⟩ | ⟨-, i, rfl⟩
  · exact absurd h4 hy4
  · exact absurd h3 hy3
  · exact Or.inl ⟨d, hd, hadj⟩
  · exact Or.inr ⟨i, hadj⟩

/-- The same at the low port, with the link running the other way. -/
theorem exit_zero (hp : p.IsHamiltonianCycle) (h : SideUsed p c) :
    (∃ a, (a, c) ∈ chainIdx es vs ∧ p.toSubgraph.Adj (slotNode c 0) (slotNode a 5)) ∨
      (∃ i : Fin k, p.toSubgraph.Adj (slotNode c 0) (selNode i)) := by
  have hncard := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support (slotNode c 0))
  obtain ⟨y, hadj, hy1⟩ :=
    exists_mem_ne_of_ncard_eq_two hncard (covNode c.1 c.2 1)
  have hadj : p.toSubgraph.Adj (slotNode c 0) y := hadj
  have hy2 : y ≠ covNode c.1 (!c.2) 2 := by
    rintro rfl
    exact (sideUsed_iff_not_crossLow hp c).mp h hadj
  rcases (adj_hcGraph_zero c.1 c.2 y).mp (p.toSubgraph.adj_sub hadj) with
    h1 | h2 | ⟨a, ha, rfl⟩ | ⟨-, i, rfl⟩
  · exact absurd h1 hy1
  · exact absurd h2 hy2
  · exact Or.inl ⟨a, ha, hadj⟩
  · exact Or.inr ⟨i, hadj⟩

/-- **Propagation up the chain.** From a used slot, following the links forwards
reaches a slot whose high port carries a selector edge — the chain's far end,
where there is no next occurrence to link to. -/
theorem exists_sel_five (hp : p.IsHamiltonianCycle) {v : V} :
    ∀ (f n : ℕ) (c : Fin es.length × Bool), (occ es v).length ≤ n + f →
      (occ es v)[n]? = some c → SideUsed p c →
      ∃ d ∈ occ es v, ∃ i : Fin k, p.toSubgraph.Adj (slotNode d 5) (selNode i) := by
  intro f
  induction f with
  | zero =>
    intro n c hlen hn _
    rw [List.getElem?_eq_none (by omega)] at hn
    exact absurd hn (by simp)
  | succ f ih =>
    intro n c hlen hn hused
    rcases exit_five hp hused with ⟨d, hd, hadj⟩ | ⟨i, hadj⟩
    · obtain ⟨n', hn', hd'⟩ :=
        getElem?_of_mem_chainIdx hd (mem_occ.mp (List.mem_of_getElem? hn))
      rw [eq_of_getElem?_eq_of_nodup (nodup_occ es v) hn' hn] at hd'
      exact ih (n + 1) d (by omega) hd' (sideUsed_of_link hp hadj).2
    · exact ⟨c, List.mem_of_getElem? hn, i, hadj⟩

/-- **Propagation down the chain**, to the near end. -/
theorem exists_sel_zero (hp : p.IsHamiltonianCycle) {v : V} :
    ∀ (n : ℕ) (c : Fin es.length × Bool), (occ es v)[n]? = some c → SideUsed p c →
      ∃ d ∈ occ es v, ∃ i : Fin k, p.toSubgraph.Adj (slotNode d 0) (selNode i) := by
  intro n
  induction n with
  | zero =>
    intro c hn hused
    rcases exit_zero hp hused with ⟨a, ha, hadj⟩ | ⟨i, hadj⟩
    · obtain ⟨n', -, hc'⟩ := getElem?_of_mem_chainIdx ha
        ((endpt_eq_of_mem_chainIdx ha).trans (mem_occ.mp (List.mem_of_getElem? hn)))
      exact absurd (eq_of_getElem?_eq_of_nodup (nodup_occ es v) hc' hn) (by omega)
    · exact ⟨c, List.mem_of_getElem? hn, i, hadj⟩
  | succ n ih =>
    intro c hn hused
    rcases exit_zero hp hused with ⟨a, ha, hadj⟩ | ⟨i, hadj⟩
    · obtain ⟨n', hn', hc'⟩ := getElem?_of_mem_chainIdx ha
        ((endpt_eq_of_mem_chainIdx ha).trans (mem_occ.mp (List.mem_of_getElem? hn)))
      have hnn := eq_of_getElem?_eq_of_nodup (nodup_occ es v) hc' hn
      rw [show n' = n by omega] at hn'
      exact ih a hn' (sideUsed_of_link hp hadj.symm).1
    · exact ⟨c, List.mem_of_getElem? hn, i, hadj⟩

/-! ### The cover and the count

`W` is the set of vertices with a used slot. It is a cover because every
component has a used side (the mode lemma), and it has at most `k` elements
because each of its vertices spends two selector-incident cycle edges — one at
each end of its chain, distinguishable by their ports — while the whole cycle
has only `2k` of them, two at each selector.

The count runs over the *pairs* `(selector, neighbour)` rather than over
unoriented edges, and fibres that finset twice: over the selector, giving `2k`,
and over the vertex of the port node, giving at least `2` above each member of
`W`. Nothing about the cycle is traversed. -/

/-- The vertex a node belongs to, as an `Option` so that the map is total:
selectors belong to no vertex. -/
def nodeVertex (es : List (V × V)) : HCNode k es.length → Option V
  | Sum.inl _ => none
  | Sum.inr (j, b, _) => some (endpt es (j, b))

/-- **The backward direction.** A Hamiltonian circuit of the gadget yields a
cover of the listed edges with at most `k` vertices. -/
theorem exists_cover_of_isHamiltonianCycle {o : HCNode k es.length}
    {p : (hcGraph k es vs).Walk o o} (hp : p.IsHamiltonianCycle) (i₀ : Fin k)
    (hmem : ∀ c : Fin es.length × Bool, endpt es c ∈ vs) :
    ∃ s : Finset V, s.card ≤ k ∧
      ∀ j : Fin es.length, endpt es (j, false) ∈ s ∨ endpt es (j, true) ∈ s := by
  classical
  set W : Finset V := vs.toFinset.filter (fun v ↦ ∃ c ∈ occ es v, SideUsed p c) with hWdef
  set T : Finset (Fin k × HCNode k es.length) :=
    Finset.univ.filter (fun q ↦ p.toSubgraph.Adj (selNode q.1) q.2) with hTdef
  -- Two at every selector, so `2k` in all.
  have hfiber : ∀ i : Fin k, (T.filter fun q ↦ q.1 = i).card = 2 := by
    intro i
    have himg : (T.filter fun q ↦ q.1 = i)
        = (Finset.univ.filter fun y ↦ p.toSubgraph.Adj (selNode i) y).image (fun y ↦ (i, y)) := by
      ext ⟨i', y⟩
      simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hadj, rfl⟩
        exact ⟨y, hadj, rfl, rfl⟩
      · rintro ⟨y', hy', rfl, rfl⟩
        exact ⟨hy', rfl⟩
    rw [himg, Finset.card_image_of_injective _ (fun y y' h ↦ (Prod.mk.injEq .. ▸ h : _ ∧ _).2)]
    have hcoe : (↑(Finset.univ.filter fun y ↦ p.toSubgraph.Adj (selNode i) y) :
        Set (HCNode k es.length)) = p.toSubgraph.neighborSet (selNode i) := by
      ext y
      simp [SimpleGraph.Subgraph.mem_neighborSet]
    rw [← Set.ncard_coe_finset, hcoe]
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support _)
  have hTcard : T.card = 2 * k := by
    rw [Finset.card_eq_sum_card_fiberwise (fun q _ ↦ Finset.mem_univ q.1)]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm]
  -- Two at every vertex of `W`, one per chain end.
  have hφ : ∀ q ∈ T, nodeVertex es q.2 ∈ insert (none : Option V) (vs.toFinset.image some) := by
    rintro ⟨i, y | ⟨j, b, r⟩⟩ -
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (hmem (j, b))))
  have h2 : ∀ w ∈ W.image (some : V → Option V),
      2 ≤ (T.filter fun q ↦ nodeVertex es q.2 = w).card := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨-, c, hc, hused⟩ := Finset.mem_filter.mp hv
    obtain ⟨n, hlt, hn⟩ := List.mem_iff_getElem.mp hc
    have hn' : (occ es v)[n]? = some c := List.getElem?_eq_some_iff.mpr ⟨hlt, hn⟩
    obtain ⟨d₀, hd₀, i₀', hadj₀⟩ := exists_sel_zero hp n c hn' hused
    obtain ⟨d₅, hd₅, i₅, hadj₅⟩ := exists_sel_five hp (occ es v).length n c (by omega) hn' hused
    have hpair : ({(i₀', slotNode d₀ 0), (i₅, slotNode d₅ 5)} :
        Finset (Fin k × HCNode k es.length)) ⊆ T.filter fun q ↦ nodeVertex es q.2 = some v := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀.symm⟩, by
            simpa [nodeVertex, slotNode, covNode] using mem_occ.mp hd₀⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₅.symm⟩, by
            simpa [nodeVertex, slotNode, covNode] using mem_occ.mp hd₅⟩
    refine le_trans (le_of_eq ?_) (Finset.card_le_card hpair)
    exact (Finset.card_pair (by simp [slotNode, Fin.ext_iff])).symm
  have hkey : 2 * W.card ≤ T.card := by
    calc 2 * W.card = ∑ _w ∈ W.image (some : V → Option V), 2 := by
          rw [Finset.sum_const, Finset.card_image_of_injective _ (Option.some_injective V),
            smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ W.image (some : V → Option V),
            (T.filter fun q ↦ nodeVertex es q.2 = w).card := Finset.sum_le_sum h2
      _ ≤ ∑ w ∈ insert (none : Option V) (vs.toFinset.image some),
            (T.filter fun q ↦ nodeVertex es q.2 = w).card :=
          Finset.sum_le_sum_of_subset (fun w hw ↦ by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (Finset.mem_filter.mp hv).1))
      _ = T.card := (Finset.card_eq_sum_card_fiberwise hφ).symm
  refine ⟨W, by omega, fun j ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_mid hp i₀ j
  have hused : SideUsed p (j, !b) := by simpa [SideUsed] using hb
  have hmemW : endpt es (j, !b) ∈ W :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hmem _), (j, !b), by simp, hused⟩
  cases b
  · exact Or.inr (by simpa using hmemW)
  · exact Or.inl (by simpa using hmemW)

end Propagation

/-! ## The forward direction

Given `k` cover vertices, each carrying at least one occurrence, the witness
circuit is Garey–Johnson's: `a₀ → chain (w 0) → a₁ → chain (w 1) → ⋯ → a₀`,
traversing each component in the mode its covered sides dictate. **The walk is
never built.** The *chosen* edges are named outright as a graph, and
`exists_isHamiltonianCycle_of_isCycles` turns "every vertex has exactly two
chosen neighbours, and the chosen graph is connected" into the circuit.

The chosen graph is a plain relation rather than an edge list, and deliberately
so: nothing about it is ever emitted, counted or certified, so it owes none of
the size-model and faithfulness obligations `hcEdges` does. Only the
*construction* has to be a list.

The seven clauses are one orientation each; `fromRel` symmetrizes. Which of
them fire in a component is governed by the two bits `usedSide j false`,
`usedSide j true`, exactly as in the backward direction's mode lemma — a side's
middle rung is chosen iff the *other* side is used, and its two crosses iff it
is not. -/

section Forward

variable [NeZero k] {w : Fin k → V}

/-- The side of a component whose endpoint was chosen for the cover. -/
def usedSide (es : List (V × V)) (w : Fin k → V) (j : Fin es.length) (b : Bool) : Bool :=
  decide (∃ i, w i = endpt es (j, b))

/-- **The chosen edges**, one orientation each: the eight outer rungs of every
component, the middle rung of a side whose opposite side is used, the two
crosses off the middle of a side whose opposite side is not, the links of the
`k` chosen chains, and the `2k` selector edges closing the circuit. -/
inductive ChosenAdj (es : List (V × V)) (w : Fin k → V) :
    HCNode k es.length → HCNode k es.length → Prop
  | rung (j : Fin es.length) (b : Bool) (s : Fin 5) (h : s ≠ 2) :
      ChosenAdj es w (covNode j b s.castSucc) (covNode j b s.succ)
  | mid (j : Fin es.length) (b : Bool) (h : usedSide es w j (!b)) :
      ChosenAdj es w (covNode j b 2) (covNode j b 3)
  | crossLow (j : Fin es.length) (b : Bool) (h : ¬ usedSide es w j (!b)) :
      ChosenAdj es w (covNode j (!b) 0) (covNode j b 2)
  | crossHigh (j : Fin es.length) (b : Bool) (h : ¬ usedSide es w j (!b)) :
      ChosenAdj es w (covNode j b 3) (covNode j (!b) 5)
  | link {a c : Fin es.length × Bool} (h : (a, c) ∈ chainIdx es (List.ofFn w)) :
      ChosenAdj es w (slotNode a 5) (slotNode c 0)
  | selStart (i : Fin k) {a : Fin es.length × Bool} (h : (occ es (w i)).head? = some a) :
      ChosenAdj es w (selNode i) (slotNode a 0)
  | selEnd (i : Fin k) {a : Fin es.length × Bool} (h : (occ es (w i)).getLast? = some a) :
      ChosenAdj es w (slotNode a 5) (selNode (i + 1))

/-- The witness graph: the chosen edges, symmetrized. -/
def chosenGraph (es : List (V × V)) (w : Fin k → V) : SimpleGraph (HCNode k es.length) :=
  SimpleGraph.fromRel (ChosenAdj es w)

theorem chosenGraph_adj {u x : HCNode k es.length} :
    (chosenGraph es w).Adj u x ↔ u ≠ x ∧ (ChosenAdj es w u x ∨ ChosenAdj es w x u) :=
  SimpleGraph.fromRel_adj ..

omit [NeZero k] in
/-- A chain of a chosen vertex is a chain of the gadget. -/
theorem mem_chainIdx_of_ofFn (hw : ∀ i, w i ∈ vs)
    {ac : (Fin es.length × Bool) × (Fin es.length × Bool)}
    (h : ac ∈ chainIdx es (List.ofFn w)) : ac ∈ chainIdx es vs := by
  obtain ⟨v, hv, h⟩ := mem_chainIdx.mp h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  exact mem_chainIdx.mpr ⟨w i, hw i, h⟩

/-- **The chosen edges are construction edges.** -/
theorem chosenGraph_le (hw : ∀ i, w i ∈ vs) : chosenGraph es w ≤ hcGraph k es vs := by
  have key : ∀ u x, ChosenAdj es w u x → (hcGraph k es vs).Adj u x := by
    intro u x hux
    cases hux with
    | rung j b s _ => exact adj_hcGraph_rung k es vs j b s
    | mid j b _ => simpa using adj_hcGraph_rung k es vs j b 2
    | crossLow j b _ => simpa using adj_hcGraph_crossLow k es vs j (!b)
    | crossHigh j b _ => exact adj_hcGraph_crossHigh k es vs j b
    | link h => exact adj_hcGraph_link k (mem_chainIdx_of_ofFn hw h)
    | selStart i h =>
        exact adj_hcGraph_sel i (mem_endIdx.mpr ⟨w i, hw i, mem_endSlots_zero_iff.mpr h⟩)
    | selEnd i h =>
        exact (adj_hcGraph_sel (i + 1)
          (mem_endIdx.mpr ⟨w i, hw i, mem_endSlots_five_iff.mpr h⟩)).symm
  intro u x h
  rcases chosenGraph_adj.mp h with ⟨-, hor | hor⟩
  exacts [key _ _ hor, (key _ _ hor).symm]

/-! ### The chosen component table

The witness graph's own inventory, built exactly like the construction's: a
decidable table inside a component, then interiority. `cond b uf ut` reads "the
*other* side is used" — the condition on a middle rung — and `cond b ut uf`
reads "this side is used". -/

omit [NeZero k] in
@[simp] theorem cond_usedSide (es : List (V × V)) (w : Fin k → V) (j : Fin es.length) (b : Bool) :
    cond b (usedSide es w j false) (usedSide es w j true) = usedSide es w j (!b) := by
  cases b <;> rfl

omit [NeZero k] in
@[simp] theorem cond_usedSide' (es : List (V × V)) (w : Fin k → V) (j : Fin es.length) (b : Bool) :
    cond b (usedSide es w j true) (usedSide es w j false) = usedSide es w j b := by
  cases b <;> rfl

/-- Chosen adjacency inside a component, on side-and-rung pairs, governed by the
two bits: which of the component's sides are used. -/
def ChosenCompAdj (uf ut : Bool) (b : Bool) (r : Fin 6) (b' : Bool) (r' : Fin 6) : Prop :=
  (b = b' ∧ (r.1 + 1 = r'.1 ∨ r'.1 + 1 = r.1) ∧
      (((r = 2 ∧ r' = 3) ∨ (r = 3 ∧ r' = 2)) → cond b uf ut = true)) ∨
    (b ≠ b' ∧
      ((((r = 0 ∧ r' = 2) ∨ (r = 5 ∧ r' = 3)) ∧ cond b ut uf = false) ∨
        (((r = 2 ∧ r' = 0) ∨ (r = 3 ∧ r' = 5)) ∧ cond b uf ut = false)))

instance (uf ut b : Bool) (r : Fin 6) (b' : Bool) (r' : Fin 6) :
    Decidable (ChosenCompAdj uf ut b r b' r') := by
  unfold ChosenCompAdj; infer_instance

/-- A chosen rung, from the two rung numbers. -/
theorem chosenAdj_rung {j : Fin es.length} (c : Bool) {s t : Fin 6} (hst : s.1 + 1 = t.1)
    (hs : s ≠ 2) : ChosenAdj es w (covNode j c s) (covNode j c t) := by
  have hlt : s.1 < 5 := by have := t.isLt; omega
  have h := ChosenAdj.rung (es := es) (w := w) j c ⟨s.1, hlt⟩
    (by simp only [ne_eq, Fin.ext_iff] at hs ⊢; exact hs)
  rwa [show (⟨s.1, hlt⟩ : Fin 5).castSucc = s from Fin.ext rfl,
    show (⟨s.1, hlt⟩ : Fin 5).succ = t from Fin.ext (by simpa using hst)] at h

/-- **Inversion for the chosen edges**, as a flat disjunction of equations. The
indexed family's own `cases` substitutes its indices unpredictably — sometimes
solving for the side, sometimes not — so every use goes through this instead,
where the equations are explicit and `covNode_inj` does the work. -/
theorem chosenAdj_inv {u x : HCNode k es.length} (h : ChosenAdj es w u x) :
    (∃ (j : Fin es.length) (b : Bool) (s : Fin 5), s ≠ 2 ∧
        u = covNode j b s.castSucc ∧ x = covNode j b s.succ) ∨
    (∃ (j : Fin es.length) (b : Bool), usedSide es w j (!b) ∧
        u = covNode j b 2 ∧ x = covNode j b 3) ∨
    (∃ (j : Fin es.length) (b : Bool), ¬ usedSide es w j (!b) ∧
        u = covNode j (!b) 0 ∧ x = covNode j b 2) ∨
    (∃ (j : Fin es.length) (b : Bool), ¬ usedSide es w j (!b) ∧
        u = covNode j b 3 ∧ x = covNode j (!b) 5) ∨
    (∃ a c, (a, c) ∈ chainIdx es (List.ofFn w) ∧ u = slotNode a 5 ∧ x = slotNode c 0) ∨
    (∃ (i : Fin k) (a : Fin es.length × Bool),
        (occ es (w i)).head? = some a ∧ u = selNode i ∧ x = slotNode a 0) ∨
    (∃ (i : Fin k) (a : Fin es.length × Bool), (occ es (w i)).getLast? = some a ∧
        u = slotNode a 5 ∧ x = selNode (i + 1)) := by
  cases h with
  | rung j b s hs => exact Or.inl ⟨j, b, s, hs, rfl, rfl⟩
  | mid j b hu => exact Or.inr (Or.inl ⟨j, b, hu, rfl, rfl⟩)
  | crossLow j b hu => exact Or.inr (Or.inr (Or.inl ⟨j, b, hu, rfl, rfl⟩))
  | crossHigh j b hu => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, b, hu, rfl, rfl⟩)))
  | link h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h, rfl, rfl⟩))))
  | selStart i h =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, _, h, rfl, rfl⟩)))))
  | selEnd i h =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, _, h, rfl, rfl⟩)))))

/-- **Interiority for the witness graph**: away from its ports, a component
node's chosen neighbours are named by the table. -/
theorem chosenGraph_adj_interior {j : Fin es.length} {b : Bool} {r : Fin 6}
    (hr0 : r ≠ 0) (hr5 : r ≠ 5) (x : HCNode k es.length) :
    (chosenGraph es w).Adj (covNode j b r) x ↔
      ∃ b' r', x = covNode j b' r' ∧
        ChosenCompAdj (usedSide es w j false) (usedSide es w j true) b r b' r' := by
  rw [chosenGraph_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases chosenAdj_inv h with
        ⟨j', b', s, hs, he, hx⟩ | ⟨j', b', hu, he, hx⟩ | ⟨j', b', hu, he, hx⟩ |
        ⟨j', b', hu, he, hx⟩ | ⟨a, c, -, he, hx⟩ | ⟨i, a, -, he, hx⟩ | ⟨i, a, -, he, hx⟩
      · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp he
        refine ⟨b, s.succ, hx, Or.inl ⟨rfl, Or.inl (by simp), ?_⟩⟩
        intro hcon
        fin_cases s <;> simp_all
      · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp he
        exact ⟨b, 3, hx, Or.inl ⟨rfl, Or.inl (by decide), fun _ ↦ by simpa using hu⟩⟩
      · exact absurd (covNode_inj.mp he).2.2 hr0
      · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp he
        exact ⟨!b, 5, hx, Or.inr ⟨by simp, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by simpa using hu⟩⟩⟩
      · exact absurd (covNode_inj.mp he).2.2 hr5
      · exact absurd he (by simp)
      · exact absurd (covNode_inj.mp he).2.2 hr5
    · rcases chosenAdj_inv h with
        ⟨j', b', s, hs, he, hx⟩ | ⟨j', b', hu, he, hx⟩ | ⟨j', b', hu, he, hx⟩ |
        ⟨j', b', hu, he, hx⟩ | ⟨a, c, -, he, hx⟩ | ⟨i, a, -, he, hx⟩ | ⟨i, a, -, he, hx⟩
      · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp hx
        refine ⟨b, s.castSucc, he, Or.inl ⟨rfl, Or.inr (by simp), ?_⟩⟩
        intro hcon
        fin_cases s <;> simp_all
      · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp hx
        exact ⟨b, 2, he, Or.inl ⟨rfl, Or.inr (by decide), fun _ ↦ by simpa using hu⟩⟩
      · obtain ⟨rfl, rfl, rfl⟩ := covNode_inj.mp hx
        exact ⟨!b, 0, he, Or.inr ⟨by simp, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by simpa using hu⟩⟩⟩
      · exact absurd (covNode_inj.mp hx).2.2 hr5
      · exact absurd (covNode_inj.mp hx).2.2 hr0
      · exact absurd (covNode_inj.mp hx).2.2 hr0
      · exact absurd hx (by simp)
  · rintro ⟨b', r', rfl, htab⟩
    have hne : (covNode j b r : HCNode k es.length) ≠ covNode j b' r' := by
      rintro heq
      obtain ⟨-, rfl, rfl⟩ := covNode_inj.mp heq
      rcases htab with ⟨-, hr, -⟩ | ⟨hbb, -⟩
      · omega
      · exact hbb rfl
    refine ⟨hne, ?_⟩
    rcases htab with ⟨rfl, hr, hmid⟩ | ⟨hbb, hcross⟩
    · rcases eq_or_ne r 2 with rfl | hr2
      · rcases hr with hr | hr
        · have hr' : r' = 3 := Fin.ext (Eq.symm (by simpa using hr))
          subst hr'
          exact Or.inl (ChosenAdj.mid j b (by simpa using hmid (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (chosenAdj_rung b hr (by simp [Fin.ext_iff]; omega))
      · rcases hr with hr | hr
        · exact Or.inl (chosenAdj_rung b hr hr2)
        · rcases eq_or_ne r' 2 with rfl | hr2'
          · have hr'' : r = 3 := Fin.ext (Eq.symm (by simpa using hr))
            subst hr''
            exact Or.inr (ChosenAdj.mid j b (by simpa using hmid (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr (chosenAdj_rung b hr hr2')
    · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb'
      rcases hcross with ⟨hrr, hu⟩ | ⟨hrr, hu⟩
      · rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine Or.inl ?_
          have := ChosenAdj.crossLow (es := es) (w := w) j (!b) (by simpa using hu)
          rwa [Bool.not_not] at this
        · refine Or.inr ?_
          have := ChosenAdj.crossHigh (es := es) (w := w) j (!b) (by simpa using hu)
          rwa [Bool.not_not] at this
      · rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (ChosenAdj.crossLow j b (by simpa using hu))
        · exact Or.inl (ChosenAdj.crossHigh j b (by simpa using hu))

/-! ### The interior neighbourhoods

Every interior rung has exactly two chosen neighbours. On rungs `1` and `4` the
pair does not depend on the used bits; on rungs `2` and `3` it does — the middle
rung and the cross are exclusive alternatives, which is exactly why the degree
is two in both modes. The four tables are `decide`d once, over all four bit
combinations at once. -/

theorem chosenCompAdj_one : ∀ (uf ut b b' : Bool) (r' : Fin 6),
    ChosenCompAdj uf ut b 1 b' r' ↔ b' = b ∧ (r' = 0 ∨ r' = 2) := by decide

theorem chosenCompAdj_four : ∀ (uf ut b b' : Bool) (r' : Fin 6),
    ChosenCompAdj uf ut b 4 b' r' ↔ b' = b ∧ (r' = 3 ∨ r' = 5) := by decide

theorem chosenCompAdj_two : ∀ (uf ut b b' : Bool) (r' : Fin 6),
    ChosenCompAdj uf ut b 2 b' r' ↔
      (b' = b ∧ r' = 1) ∨ (cond b uf ut = true ∧ b' = b ∧ r' = 3) ∨
        (cond b uf ut = false ∧ b' = !b ∧ r' = 0) := by decide

theorem chosenCompAdj_three : ∀ (uf ut b b' : Bool) (r' : Fin 6),
    ChosenCompAdj uf ut b 3 b' r' ↔
      (b' = b ∧ r' = 4) ∨ (cond b uf ut = true ∧ b' = b ∧ r' = 2) ∨
        (cond b uf ut = false ∧ b' = !b ∧ r' = 5) := by decide

theorem chosenGraph_neighborSet_one (j : Fin es.length) (b : Bool) :
    (chosenGraph es w).neighborSet (covNode j b 1) = {covNode j b 0, covNode j b 2} := by
  ext x
  rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_interior (by decide) (by decide)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    rcases (chosenCompAdj_one _ _ _ _ _).mp h with ⟨rfl, rfl | rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨b, 0, rfl, (chosenCompAdj_one _ _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩⟩,
      ⟨b, 2, rfl, (chosenCompAdj_one _ _ _ _ _).mpr ⟨rfl, Or.inr rfl⟩⟩]

theorem chosenGraph_neighborSet_four (j : Fin es.length) (b : Bool) :
    (chosenGraph es w).neighborSet (covNode j b 4) = {covNode j b 3, covNode j b 5} := by
  ext x
  rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_interior (by decide) (by decide)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    rcases (chosenCompAdj_four _ _ _ _ _).mp h with ⟨rfl, rfl | rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨b, 3, rfl, (chosenCompAdj_four _ _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩⟩,
      ⟨b, 5, rfl, (chosenCompAdj_four _ _ _ _ _).mpr ⟨rfl, Or.inr rfl⟩⟩]

/-- The middle rung of side `b` is chosen exactly when the *other* side is used;
the low cross off it, exactly when it is not. So rung `2` always has the two
neighbours `(b, 1)` and one of `(b, 3)` / `(!b, 0)`. -/
theorem chosenGraph_neighborSet_two (j : Fin es.length) (b : Bool) :
    (chosenGraph es w).neighborSet (covNode j b 2) =
      {covNode j b 1,
        if usedSide es w j (!b) then covNode j b 3 else covNode j (!b) 0} := by
  ext x
  rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_interior (by decide) (by decide)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    rcases (chosenCompAdj_two _ _ _ _ _).mp h with ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (by simp only [cond_usedSide] at hu; simp [hu])
    · exact Or.inr (by simp only [cond_usedSide] at hu; simp [hu])
  · rintro (rfl | rfl)
    · exact ⟨b, 1, rfl, (chosenCompAdj_two _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · by_cases hu : usedSide es w j (!b) = true
      · refine ⟨b, 3, by simp [hu], (chosenCompAdj_two _ _ _ _ _).mpr (Or.inr (Or.inl ?_))⟩
        exact ⟨by simpa using hu, rfl, rfl⟩
      · simp only [Bool.not_eq_true] at hu
        refine ⟨!b, 0, by simp [hu], (chosenCompAdj_two _ _ _ _ _).mpr (Or.inr (Or.inr ?_))⟩
        exact ⟨by simpa using hu, rfl, rfl⟩

theorem chosenGraph_neighborSet_three (j : Fin es.length) (b : Bool) :
    (chosenGraph es w).neighborSet (covNode j b 3) =
      {covNode j b 4,
        if usedSide es w j (!b) then covNode j b 2 else covNode j (!b) 5} := by
  ext x
  rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_interior (by decide) (by decide)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b', r', rfl, h⟩
    rcases (chosenCompAdj_three _ _ _ _ _).mp h with ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (by simp only [cond_usedSide] at hu; simp [hu])
    · exact Or.inr (by simp only [cond_usedSide] at hu; simp [hu])
  · rintro (rfl | rfl)
    · exact ⟨b, 4, rfl, (chosenCompAdj_three _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · by_cases hu : usedSide es w j (!b) = true
      · refine ⟨b, 2, by simp [hu], (chosenCompAdj_three _ _ _ _ _).mpr (Or.inr (Or.inl ?_))⟩
        exact ⟨by simpa using hu, rfl, rfl⟩
      · simp only [Bool.not_eq_true] at hu
        refine ⟨!b, 5, by simp [hu], (chosenCompAdj_three _ _ _ _ _).mpr (Or.inr (Or.inr ?_))⟩
        exact ⟨by simpa using hu, rfl, rfl⟩

/-- **Every interior rung has exactly two chosen neighbours.** -/
theorem chosenGraph_ncard_neighborSet_interior {j : Fin es.length} {b : Bool} {r : Fin 6}
    (hr0 : r ≠ 0) (hr5 : r ≠ 5) :
    ((chosenGraph es w).neighborSet (covNode j b r)).ncard = 2 := by
  have h1 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    revert hr0 hr5; fin_cases r <;> simp
  rcases h1 with rfl | rfl | rfl | rfl
  · rw [chosenGraph_neighborSet_one]; exact Set.ncard_pair (by simp)
  · rw [chosenGraph_neighborSet_two]
    refine Set.ncard_pair ?_
    by_cases hu : usedSide es w j (!b) = true <;> simp [hu]
  · rw [chosenGraph_neighborSet_three]
    refine Set.ncard_pair ?_
    by_cases hu : usedSide es w j (!b) = true <;> simp [hu]
  · rw [chosenGraph_neighborSet_four]; exact Set.ncard_pair (by simp)

/-! ### The ports

At a port three families reach in — the component's own cross, the chain's link,
and a selector — and the count works out because they are *exclusive*: the cross
fires exactly when the side is unused, and when the side is used its slot sits in
exactly one chain, where it either heads the chain (selector) or has a unique
predecessor (link). -/

theorem rung_castSucc_eq_zero_iff : ∀ s : Fin 5, s.castSucc = (0 : Fin 6) ↔ s = 0 := by decide

theorem rung_succ_eq_five_iff : ∀ s : Fin 5, s.succ = (5 : Fin 6) ↔ s = 4 := by decide

theorem rung_castSucc_ne_five : ∀ s : Fin 5, s.castSucc ≠ (5 : Fin 6) := by decide

theorem rung_succ_ne_zero : ∀ s : Fin 5, s.succ ≠ (0 : Fin 6) := by decide

/-- The chosen neighbours of the low port, before the count. -/
theorem chosenGraph_adj_zero (j : Fin es.length) (b : Bool) (x : HCNode k es.length) :
    (chosenGraph es w).Adj (covNode j b 0) x ↔
      x = covNode j b 1 ∨
      (usedSide es w j b = false ∧ x = covNode j (!b) 2) ∨
      (∃ a, (a, (j, b)) ∈ chainIdx es (List.ofFn w) ∧ x = slotNode a 5) ∨
      (∃ i : Fin k, (occ es (w i)).head? = some (j, b) ∧ x = selNode i) := by
  rw [chosenGraph_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · rcases chosenAdj_inv h with
        ⟨j', b', s, hs, he, hx⟩ | ⟨j', b', hu, he, hx⟩ | ⟨j', b', hu, he, hx⟩ |
        ⟨j', b', hu, he, hx⟩ | ⟨a, c, -, he, hx⟩ | ⟨i, a, -, he, hx⟩ | ⟨i, a, -, he, hx⟩
      · obtain ⟨rfl, rfl, hs0⟩ := covNode_inj.mp he
        obtain rfl : s = 0 := (rung_castSucc_eq_zero_iff s).mp hs0.symm
        exact Or.inl (by simpa using hx)
      · exact absurd (covNode_inj.mp he).2.2 (by decide)
      · obtain ⟨rfl, hb, -⟩ := covNode_inj.mp he
        subst hb
        exact Or.inr (Or.inl ⟨by simpa using hu, by simpa using hx⟩)
      · exact absurd (covNode_inj.mp he).2.2 (by decide)
      · exact absurd (covNode_inj.mp he).2.2 (by decide)
      · exact absurd he (by simp)
      · exact absurd (covNode_inj.mp he).2.2 (by decide)
    · rcases chosenAdj_inv h with
        ⟨j', b', s, hs, he, hx⟩ | ⟨j', b', hu, he, hx⟩ | ⟨j', b', hu, he, hx⟩ |
        ⟨j', b', hu, he, hx⟩ | ⟨⟨ja, ba⟩, ⟨jc, bc⟩, hch, he, hx⟩ |
        ⟨i, ⟨ja, ba⟩, hh, he, hx⟩ | ⟨i, a, -, he, hx⟩
      · exact absurd (covNode_inj.mp hx).2.2.symm (rung_succ_ne_zero s)
      · exact absurd (covNode_inj.mp hx).2.2 (by decide)
      · exact absurd (covNode_inj.mp hx).2.2 (by decide)
      · exact absurd (covNode_inj.mp hx).2.2 (by decide)
      · obtain ⟨rfl, rfl, -⟩ := covNode_inj.mp hx
        exact Or.inr (Or.inr (Or.inl ⟨(ja, ba), hch, he⟩))
      · obtain ⟨rfl, rfl, -⟩ := covNode_inj.mp hx
        exact Or.inr (Or.inr (Or.inr ⟨i, hh, he⟩))
      · exact absurd hx (by simp [selNode, covNode])
  · rintro (rfl | ⟨hu, rfl⟩ | ⟨a, hch, rfl⟩ | ⟨i, hh, rfl⟩)
    · exact ⟨by simp, Or.inl (chosenAdj_rung b (by decide) (by decide))⟩
    · refine ⟨by simp, Or.inl ?_⟩
      have := ChosenAdj.crossLow (es := es) (w := w) j (!b) (by simp [hu])
      rwa [Bool.not_not] at this
    · exact ⟨by simp [slotNode, covNode], Or.inr (ChosenAdj.link hch)⟩
    · exact ⟨by simp [selNode, covNode], Or.inr (ChosenAdj.selStart i hh)⟩

/-- The chosen neighbours of the high port, before the count. -/
theorem chosenGraph_adj_five (j : Fin es.length) (b : Bool) (x : HCNode k es.length) :
    (chosenGraph es w).Adj (covNode j b 5) x ↔
      x = covNode j b 4 ∨
      (usedSide es w j b = false ∧ x = covNode j (!b) 3) ∨
      (∃ c, ((j, b), c) ∈ chainIdx es (List.ofFn w) ∧ x = slotNode c 0) ∨
      (∃ i : Fin k, (occ es (w i)).getLast? = some (j, b) ∧ x = selNode (i + 1)) := by
  rw [chosenGraph_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · rcases chosenAdj_inv h with
        ⟨j', b', s, hs, he, hx⟩ | ⟨j', b', hu, he, hx⟩ | ⟨j', b', hu, he, hx⟩ |
        ⟨j', b', hu, he, hx⟩ | ⟨⟨ja, ba⟩, ⟨jc, bc⟩, hch, he, hx⟩ |
        ⟨i, a, -, he, hx⟩ | ⟨i, ⟨ja, ba⟩, hl, he, hx⟩
      · exact absurd (covNode_inj.mp he).2.2.symm (rung_castSucc_ne_five s)
      · exact absurd (covNode_inj.mp he).2.2 (by decide)
      · exact absurd (covNode_inj.mp he).2.2 (by decide)
      · exact absurd (covNode_inj.mp he).2.2 (by decide)
      · obtain ⟨rfl, rfl, -⟩ := covNode_inj.mp he
        exact Or.inr (Or.inr (Or.inl ⟨(jc, bc), hch, hx⟩))
      · exact absurd he (by simp [selNode, covNode])
      · obtain ⟨rfl, rfl, -⟩ := covNode_inj.mp he
        exact Or.inr (Or.inr (Or.inr ⟨i, hl, hx⟩))
    · rcases chosenAdj_inv h with
        ⟨j', b', s, hs, he, hx⟩ | ⟨j', b', hu, he, hx⟩ | ⟨j', b', hu, he, hx⟩ |
        ⟨j', b', hu, he, hx⟩ | ⟨a, c, -, he, hx⟩ | ⟨i, a, -, he, hx⟩ | ⟨i, a, -, he, hx⟩
      · obtain ⟨rfl, rfl, hs5⟩ := covNode_inj.mp hx
        obtain rfl : s = 4 := (rung_succ_eq_five_iff s).mp hs5.symm
        exact Or.inl (by simpa using he)
      · exact absurd (covNode_inj.mp hx).2.2 (by decide)
      · exact absurd (covNode_inj.mp hx).2.2 (by decide)
      · obtain ⟨rfl, hb, -⟩ := covNode_inj.mp hx
        subst hb
        exact Or.inr (Or.inl ⟨by simpa using hu, by simpa using he⟩)
      · exact absurd (covNode_inj.mp hx).2.2 (by decide)
      · exact absurd (covNode_inj.mp hx).2.2 (by decide)
      · exact absurd hx (by simp [selNode, covNode])
  · rintro (rfl | ⟨hu, rfl⟩ | ⟨c, hch, rfl⟩ | ⟨i, hl, rfl⟩)
    · exact ⟨by simp, Or.inr (chosenAdj_rung b (by decide) (by decide))⟩
    · refine ⟨by simp, Or.inr ?_⟩
      have := ChosenAdj.crossHigh (es := es) (w := w) j (!b) (by simp [hu])
      rwa [Bool.not_not] at this
    · exact ⟨by simp [slotNode, covNode], Or.inl (ChosenAdj.link hch)⟩
    · exact ⟨by simp [selNode, covNode], Or.inl (ChosenAdj.selEnd i hl)⟩

omit [NeZero k] in
/-- The chosen chains, indexed by the cover rather than by the vertex list. -/
theorem mem_chainIdx_ofFn_iff {a c : Fin es.length × Bool} :
    (a, c) ∈ chainIdx es (List.ofFn w) ↔ ∃ i, (a, c) ∈ consecPairs (occ es (w i)) := by
  rw [mem_chainIdx]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨w i, List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩

omit [NeZero k] in
/-- A slot of an unused side occurs in no chosen chain. -/
theorem not_mem_occ_of_usedSide_eq_false {j : Fin es.length} {b : Bool}
    (hu : usedSide es w j b = false) (i : Fin k) : (j, b) ∉ occ es (w i) := by
  simp only [usedSide, decide_eq_false_iff_not, not_exists] at hu
  exact fun h ↦ hu i (mem_occ.mp h).symm

omit [NeZero k] in
/-- A slot of a used side occurs in a chosen chain. -/
theorem exists_mem_occ_of_usedSide {j : Fin es.length} {b : Bool}
    (hu : usedSide es w j b = true) : ∃ i, (j, b) ∈ occ es (w i) := by
  simp only [usedSide, decide_eq_true_eq] at hu
  obtain ⟨i, hwi⟩ := hu
  exact ⟨i, mem_occ.mpr hwi.symm⟩

omit [NeZero k] in
/-- **The chain of a slot is unique as a list.** Two cover members whose chains
both contain the slot name the same vertex, hence the same occurrence list — so
the link neighbour of a port never depends on which index was picked. Only the
*selector* neighbour needs `w` injective. -/
theorem occ_eq_of_mem_occ {j : Fin es.length} {b : Bool} {i i' : Fin k}
    (hi : (j, b) ∈ occ es (w i)) (hi' : (j, b) ∈ occ es (w i')) :
    occ es (w i') = occ es (w i) := by
  rw [(mem_occ.mp hi').symm.trans (mem_occ.mp hi)]

/-! Each port has exactly two chosen neighbours. Away from the cover the cross
supplies the second; on a cover chain the slot either heads the chain, and the
second neighbour is the chain's selector, or it does not, and the second
neighbour is its unique predecessor. -/

theorem chosenGraph_ncard_neighborSet_zero (hinj : Function.Injective w)
    (j : Fin es.length) (b : Bool) :
    ((chosenGraph es w).neighborSet (covNode j b 0)).ncard = 2 := by
  by_cases hu : usedSide es w j b = true
  · obtain ⟨i, hi⟩ := exists_mem_occ_of_usedSide hu
    by_cases hhead : (occ es (w i)).head? = some (j, b)
    · have hset : (chosenGraph es w).neighborSet (covNode j b 0) =
          {covNode j b 1, selNode i} := by
        ext x
        rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_zero]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hcon, -⟩ | ⟨a, hch, rfl⟩ | ⟨i', hh, rfl⟩)
          · exact Or.inl rfl
          · exact absurd hcon (by simp [hu])
          · obtain ⟨i', h⟩ := mem_chainIdx_ofFn_iff.mp hch
            rw [occ_eq_of_mem_occ hi (mem_of_mem_consecPairs h).2] at h
            exact absurd hhead
              ((exists_mem_consecPairs_right_iff (nodup_occ es (w i)) hi).mp ⟨a, h⟩)
          · refine Or.inr (congrArg selNode (hinj ?_))
            have hmem : (j, b) ∈ occ es (w i') := List.mem_of_mem_head? hh
            exact (mem_occ.mp hmem).symm.trans (mem_occ.mp hi)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr ⟨i, hhead, rfl⟩))
      rw [hset]
      exact Set.ncard_pair (by simp)
    · obtain ⟨a, ha⟩ : ∃ a, (a, (j, b)) ∈ consecPairs (occ es (w i)) :=
        (exists_mem_consecPairs_right_iff (nodup_occ es (w i)) hi).mpr hhead
      have hset : (chosenGraph es w).neighborSet (covNode j b 0) =
          {covNode j b 1, slotNode a 5} := by
        ext x
        rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_zero]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hcon, -⟩ | ⟨a', hch, rfl⟩ | ⟨i', hh, rfl⟩)
          · exact Or.inl rfl
          · exact absurd hcon (by simp [hu])
          · obtain ⟨i', h⟩ := mem_chainIdx_ofFn_iff.mp hch
            rw [occ_eq_of_mem_occ hi (mem_of_mem_consecPairs h).2] at h
            exact Or.inr
              (congrArg (slotNode · 5) (eq_of_mem_consecPairs_right (nodup_occ es (w i)) h ha))
          · have hmem : (j, b) ∈ occ es (w i') := List.mem_of_mem_head? hh
            rw [occ_eq_of_mem_occ hi hmem] at hh
            exact absurd hh hhead
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl ⟨a, mem_chainIdx_ofFn_iff.mpr ⟨i, ha⟩, rfl⟩))
      rw [hset]
      exact Set.ncard_pair (by simp [slotNode])
  · simp only [Bool.not_eq_true] at hu
    have hset : (chosenGraph es w).neighborSet (covNode j b 0) =
        {covNode j b 1, covNode j (!b) 2} := by
      ext x
      rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_zero]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨-, rfl⟩ | ⟨a, hch, rfl⟩ | ⟨i', hh, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · obtain ⟨i', h⟩ := mem_chainIdx_ofFn_iff.mp hch
          exact absurd (mem_of_mem_consecPairs h).2 (not_mem_occ_of_usedSide_eq_false hu i')
        · exact absurd (List.mem_of_mem_head? hh) (not_mem_occ_of_usedSide_eq_false hu i')
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hu, rfl⟩)
    rw [hset]
    exact Set.ncard_pair (by simp)

theorem chosenGraph_ncard_neighborSet_five (hinj : Function.Injective w)
    (j : Fin es.length) (b : Bool) :
    ((chosenGraph es w).neighborSet (covNode j b 5)).ncard = 2 := by
  by_cases hu : usedSide es w j b = true
  · obtain ⟨i, hi⟩ := exists_mem_occ_of_usedSide hu
    by_cases hlast : (occ es (w i)).getLast? = some (j, b)
    · have hset : (chosenGraph es w).neighborSet (covNode j b 5) =
          {covNode j b 4, selNode (i + 1)} := by
        ext x
        rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_five]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hcon, -⟩ | ⟨c, hch, rfl⟩ | ⟨i', hl, rfl⟩)
          · exact Or.inl rfl
          · exact absurd hcon (by simp [hu])
          · obtain ⟨i', h⟩ := mem_chainIdx_ofFn_iff.mp hch
            rw [occ_eq_of_mem_occ hi (mem_of_mem_consecPairs h).1] at h
            exact absurd hlast
              ((exists_mem_consecPairs_left_iff (nodup_occ es (w i)) hi).mp ⟨c, h⟩)
          · refine Or.inr (congrArg (fun i ↦ selNode (i + 1)) (hinj ?_))
            have hmem : (j, b) ∈ occ es (w i') := List.mem_of_mem_getLast? hl
            exact (mem_occ.mp hmem).symm.trans (mem_occ.mp hi)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr ⟨i, hlast, rfl⟩))
      rw [hset]
      exact Set.ncard_pair (by simp)
    · obtain ⟨c, hc⟩ : ∃ c, ((j, b), c) ∈ consecPairs (occ es (w i)) :=
        (exists_mem_consecPairs_left_iff (nodup_occ es (w i)) hi).mpr hlast
      have hset : (chosenGraph es w).neighborSet (covNode j b 5) =
          {covNode j b 4, slotNode c 0} := by
        ext x
        rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_five]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hcon, -⟩ | ⟨c', hch, rfl⟩ | ⟨i', hl, rfl⟩)
          · exact Or.inl rfl
          · exact absurd hcon (by simp [hu])
          · obtain ⟨i', h⟩ := mem_chainIdx_ofFn_iff.mp hch
            rw [occ_eq_of_mem_occ hi (mem_of_mem_consecPairs h).1] at h
            exact Or.inr
              (congrArg (slotNode · 0) (eq_of_mem_consecPairs_left (nodup_occ es (w i)) h hc))
          · have hmem : (j, b) ∈ occ es (w i') := List.mem_of_mem_getLast? hl
            rw [occ_eq_of_mem_occ hi hmem] at hl
            exact absurd hl hlast
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl ⟨c, mem_chainIdx_ofFn_iff.mpr ⟨i, hc⟩, rfl⟩))
      rw [hset]
      exact Set.ncard_pair (by simp [slotNode])
  · simp only [Bool.not_eq_true] at hu
    have hset : (chosenGraph es w).neighborSet (covNode j b 5) =
        {covNode j b 4, covNode j (!b) 3} := by
      ext x
      rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_five]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨-, rfl⟩ | ⟨c, hch, rfl⟩ | ⟨i', hl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · obtain ⟨i', h⟩ := mem_chainIdx_ofFn_iff.mp hch
          exact absurd (mem_of_mem_consecPairs h).1 (not_mem_occ_of_usedSide_eq_false hu i')
        · exact absurd (List.mem_of_mem_getLast? hl) (not_mem_occ_of_usedSide_eq_false hu i')
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hu, rfl⟩)
    rw [hset]
    exact Set.ncard_pair (by simp)

/-! ### The selectors

A selector's two chosen edges are the head of its own chain and the tail of its
predecessor's — which is where the cyclic indexing of the cover enumeration is
spent. Both exist because a cover member is non-isolated, and they are distinct
because they land on different ports. -/

theorem chosenGraph_adj_selNode (i : Fin k) (x : HCNode k es.length) :
    (chosenGraph es w).Adj (selNode i) x ↔
      (∃ a, (occ es (w i)).head? = some a ∧ x = slotNode a 0) ∨
      (∃ (i' : Fin k) (a : Fin es.length × Bool), i' + 1 = i ∧
        (occ es (w i')).getLast? = some a ∧ x = slotNode a 5) := by
  rw [chosenGraph_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · rcases chosenAdj_inv h with
        ⟨j', b', s, hs, he, hx⟩ | ⟨j', b', hu, he, hx⟩ | ⟨j', b', hu, he, hx⟩ |
        ⟨j', b', hu, he, hx⟩ | ⟨a, c, -, he, hx⟩ | ⟨i₀, a, hh, he, hx⟩ | ⟨i₀, a, -, he, hx⟩
      · exact absurd he (by simp)
      · exact absurd he (by simp)
      · exact absurd he (by simp)
      · exact absurd he (by simp)
      · exact absurd he (by simp [slotNode])
      · exact Or.inl ⟨a, by rw [selNode_inj.mp he]; exact hh, hx⟩
      · exact absurd he (by simp [slotNode])
    · rcases chosenAdj_inv h with
        ⟨j', b', s, hs, he, hx⟩ | ⟨j', b', hu, he, hx⟩ | ⟨j', b', hu, he, hx⟩ |
        ⟨j', b', hu, he, hx⟩ | ⟨a, c, -, he, hx⟩ | ⟨i₀, a, -, he, hx⟩ | ⟨i₀, a, hl, he, hx⟩
      · exact absurd hx (by simp)
      · exact absurd hx (by simp)
      · exact absurd hx (by simp)
      · exact absurd hx (by simp)
      · exact absurd hx (by simp [slotNode])
      · exact absurd hx (by simp [slotNode])
      · exact Or.inr ⟨i₀, a, (selNode_inj.mp hx).symm, hl, he⟩
  · rintro (⟨a, hh, rfl⟩ | ⟨i', a, rfl, hl, rfl⟩)
    · exact ⟨by simp [slotNode], Or.inl (ChosenAdj.selStart i hh)⟩
    · exact ⟨by simp [slotNode], Or.inr (ChosenAdj.selEnd i' hl)⟩

theorem chosenGraph_ncard_neighborSet_selNode (hne : ∀ i, occ es (w i) ≠ []) (i : Fin k) :
    ((chosenGraph es w).neighborSet (selNode i)).ncard = 2 := by
  obtain ⟨a, ha⟩ : ∃ a, (occ es (w i)).head? = some a := by
    cases h : occ es (w i) with
    | nil => exact absurd h (hne i)
    | cons x t => exact ⟨x, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (occ es (w (i - 1))).getLast? = some c := by
    cases h : occ es (w (i - 1)) with
    | nil => exact absurd h (hne _)
    | cons x t => exact ⟨_, @List.getLast?_eq_some_getLast _ _ (List.cons_ne_nil x t)⟩
  have hpred : ∀ i' : Fin k, i' + 1 = i ↔ i' = i - 1 := by
    intro i'
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  have hset : (chosenGraph es w).neighborSet (selNode i) = {slotNode a 0, slotNode c 5} := by
    ext x
    rw [SimpleGraph.mem_neighborSet, chosenGraph_adj_selNode]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨a', ha', rfl⟩ | ⟨i', c', hi', hc', rfl⟩)
      · exact Or.inl (by rw [Option.some_injective _ (ha'.symm.trans ha)])
      · rw [(hpred i').mp hi'] at hc'
        exact Or.inr (by rw [Option.some_injective _ (hc'.symm.trans hc)])
    · rintro (rfl | rfl)
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨i - 1, c, (hpred _).mpr rfl, hc, rfl⟩
  rw [hset]
  exact Set.ncard_pair (by simp [slotNode])

/-- **Every node has exactly two chosen neighbours.** The three inventories —
interior rung, port, selector — exhaust the node type. -/
theorem chosenGraph_ncard_neighborSet (hinj : Function.Injective w)
    (hne : ∀ i, occ es (w i) ≠ []) (u : HCNode k es.length) :
    ((chosenGraph es w).neighborSet u).ncard = 2 := by
  obtain i | ⟨j, b, r⟩ := u
  · exact chosenGraph_ncard_neighborSet_selNode hne i
  · rcases eq_or_ne r 0 with rfl | hr0
    · exact chosenGraph_ncard_neighborSet_zero hinj j b
    · rcases eq_or_ne r 5 with rfl | hr5
      · exact chosenGraph_ncard_neighborSet_five hinj j b
      · exact chosenGraph_ncard_neighborSet_interior hr0 hr5

/-- **The witness graph is a 2-factor.** Half of what
`exists_isHamiltonianCycle_of_isCycles` asks for; connectivity is the other. -/
theorem chosenGraph_isCycles (hinj : Function.Injective w) (hne : ∀ i, occ es (w i) ≠ []) :
    (chosenGraph es w).IsCycles :=
  fun {_} _ ↦ chosenGraph_ncard_neighborSet hinj hne _

/-! ### Connectivity

The chosen edges of one component are named directly, then walked: a used side
is a path from port to port, and when the *other* side is unused that path
detours through all twelve nodes. Chains are walked by propagation along the
occurrence list, and the selectors close the circuit. -/

theorem chosenGraph_adj_rung' (j : Fin es.length) (b : Bool) {s t : Fin 6}
    (hst : s.1 + 1 = t.1) (hs : s ≠ 2) :
    (chosenGraph es w).Adj (covNode j b s) (covNode j b t) :=
  chosenGraph_adj.mpr
    ⟨by intro hcon; obtain ⟨-, -, rfl⟩ := covNode_inj.mp hcon; omega,
      Or.inl (chosenAdj_rung b hst hs)⟩

theorem chosenGraph_adj_mid {j : Fin es.length} {b : Bool}
    (h : usedSide es w j (!b) = true) :
    (chosenGraph es w).Adj (covNode j b 2) (covNode j b 3) :=
  chosenGraph_adj.mpr ⟨by simp, Or.inl (ChosenAdj.mid j b h)⟩

theorem chosenGraph_adj_crossLow {j : Fin es.length} {b : Bool}
    (h : usedSide es w j (!b) = false) :
    (chosenGraph es w).Adj (covNode j (!b) 0) (covNode j b 2) :=
  chosenGraph_adj.mpr ⟨by simp, Or.inl (ChosenAdj.crossLow j b (by simp [h]))⟩

theorem chosenGraph_adj_crossHigh {j : Fin es.length} {b : Bool}
    (h : usedSide es w j (!b) = false) :
    (chosenGraph es w).Adj (covNode j b 3) (covNode j (!b) 5) :=
  chosenGraph_adj.mpr ⟨by simp, Or.inl (ChosenAdj.crossHigh j b (by simp [h]))⟩

theorem chosenGraph_adj_link {a c : Fin es.length × Bool}
    (h : (a, c) ∈ chainIdx es (List.ofFn w)) :
    (chosenGraph es w).Adj (slotNode a 5) (slotNode c 0) :=
  chosenGraph_adj.mpr ⟨by simp [slotNode], Or.inl (ChosenAdj.link h)⟩

/-- **Mode (a): a used side is a path.** When the other side is used too, the
middle rung is chosen and the side runs `0 — 1 — 2 — 3 — 4 — 5`. -/
theorem reachable_covNode_of_mid {j : Fin es.length} {b : Bool}
    (hmid : usedSide es w j (!b) = true) (r : Fin 6) :
    (chosenGraph es w).Reachable (covNode j b 0) (covNode j b r) := by
  have e01 : (chosenGraph es w).Adj (covNode j b 0) (covNode j b 1) :=
    chosenGraph_adj_rung' j b (by decide) (by decide)
  have e12 : (chosenGraph es w).Adj (covNode j b 1) (covNode j b 2) :=
    chosenGraph_adj_rung' j b (by decide) (by decide)
  have e23 : (chosenGraph es w).Adj (covNode j b 2) (covNode j b 3) := chosenGraph_adj_mid hmid
  have e34 : (chosenGraph es w).Adj (covNode j b 3) (covNode j b 4) :=
    chosenGraph_adj_rung' j b (by decide) (by decide)
  have e45 : (chosenGraph es w).Adj (covNode j b 4) (covNode j b 5) :=
    chosenGraph_adj_rung' j b (by decide) (by decide)
  have r1 := e01.reachable
  have r2 := r1.trans e12.reachable
  have r3 := r2.trans e23.reachable
  have r4 := r3.trans e34.reachable
  have r5 := r4.trans e45.reachable
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [.refl _, r1, r2, r3, r4, r5]

/-- **Modes (b) and (c): the used side's path detours through the whole
component.** When the other side is unused, the two crosses are chosen and the
middle rung of the used side is not, so the twelve nodes form a single path from
port `0` to port `5` of the used side. -/
theorem reachable_covNode_of_not_mid {j : Fin es.length} {b : Bool}
    (hu : usedSide es w j b = true) (hnb : usedSide es w j (!b) = false)
    (b' : Bool) (r : Fin 6) :
    (chosenGraph es w).Reachable (covNode j b 0) (covNode j b' r) := by
  have e01 : (chosenGraph es w).Adj (covNode j b 0) (covNode j b 1) :=
    chosenGraph_adj_rung' j b (by decide) (by decide)
  have e12 : (chosenGraph es w).Adj (covNode j b 1) (covNode j b 2) :=
    chosenGraph_adj_rung' j b (by decide) (by decide)
  have e34 : (chosenGraph es w).Adj (covNode j b 3) (covNode j b 4) :=
    chosenGraph_adj_rung' j b (by decide) (by decide)
  have e45 : (chosenGraph es w).Adj (covNode j b 4) (covNode j b 5) :=
    chosenGraph_adj_rung' j b (by decide) (by decide)
  have f01 : (chosenGraph es w).Adj (covNode j (!b) 0) (covNode j (!b) 1) :=
    chosenGraph_adj_rung' j (!b) (by decide) (by decide)
  have f12 : (chosenGraph es w).Adj (covNode j (!b) 1) (covNode j (!b) 2) :=
    chosenGraph_adj_rung' j (!b) (by decide) (by decide)
  have f23 : (chosenGraph es w).Adj (covNode j (!b) 2) (covNode j (!b) 3) :=
    chosenGraph_adj_mid (by simpa using hu)
  have f34 : (chosenGraph es w).Adj (covNode j (!b) 3) (covNode j (!b) 4) :=
    chosenGraph_adj_rung' j (!b) (by decide) (by decide)
  have f45 : (chosenGraph es w).Adj (covNode j (!b) 4) (covNode j (!b) 5) :=
    chosenGraph_adj_rung' j (!b) (by decide) (by decide)
  have ecl : (chosenGraph es w).Adj (covNode j (!b) 0) (covNode j b 2) :=
    chosenGraph_adj_crossLow hnb
  have ech : (chosenGraph es w).Adj (covNode j b 3) (covNode j (!b) 5) :=
    chosenGraph_adj_crossHigh hnb
  have r1 := e01.reachable
  have r2 := r1.trans e12.reachable
  have s0 := r2.trans ecl.symm.reachable
  have s1 := s0.trans f01.reachable
  have s2 := s1.trans f12.reachable
  have s3 := s2.trans f23.reachable
  have s4 := s3.trans f34.reachable
  have s5 := s4.trans f45.reachable
  have r3 := s5.trans ech.symm.reachable
  have r4 := r3.trans e34.reachable
  have r5 := r4.trans e45.reachable
  have hb' : b' = b ∨ b' = !b := by cases b <;> cases b' <;> simp
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  rcases hb' with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [.refl _, r1, r2, r3, r4, r5, s0, s1, s2, s3, s4, s5]

/-- The port of a used side reaches every node it is allowed to: its own side
always, and the other side when that one is unused. -/
theorem reachable_covNode_of_usedSide {j : Fin es.length} {b b' : Bool}
    (hu : usedSide es w j b = true) (hb' : b' = b ∨ usedSide es w j b' = false) (r : Fin 6) :
    (chosenGraph es w).Reachable (covNode j b 0) (covNode j b' r) := by
  by_cases h : usedSide es w j (!b) = true
  · obtain rfl : b' = b := by
      rcases hb' with h' | h'
      · exact h'
      · cases b <;> cases b' <;> simp_all
    exact reachable_covNode_of_mid h r
  · simp only [Bool.not_eq_true] at h
    exact reachable_covNode_of_not_mid hu h b' r

omit [NeZero k] in
/-- A slot occurring on a chosen chain names a used side. -/
theorem usedSide_of_mem_occ {i : Fin k} {j : Fin es.length} {b : Bool}
    (ha : (j, b) ∈ occ es (w i)) : usedSide es w j b = true := by
  simp only [usedSide, decide_eq_true_eq]
  exact ⟨i, (mem_occ.mp ha).symm⟩

/-- **Walking a chain.** Every component of a cover member's chain is reachable
from that member's selector: the head by the selector edge, each further
component by crossing the previous one and taking its link. -/
theorem reachable_selNode_slotNode (i : Fin k) {a : Fin es.length × Bool}
    (ha : a ∈ occ es (w i)) :
    (chosenGraph es w).Reachable (selNode i) (slotNode a 0) := by
  refine forall_of_head_of_consecPairs
    (P := fun x ↦ (chosenGraph es w).Reachable (selNode i) (slotNode x 0)) ?_ ?_ a ha
  · rintro ⟨x, y⟩ hp hx
    refine hx.trans ((reachable_covNode_of_usedSide
      (usedSide_of_mem_occ (mem_of_mem_consecPairs hp).1) (Or.inl rfl) 5).trans ?_)
    exact (chosenGraph_adj_link (mem_chainIdx_ofFn_iff.mpr ⟨i, hp⟩)).reachable
  · intro a₀ h₀
    exact ((chosenGraph_adj_selNode i _).mpr (Or.inl ⟨a₀, h₀, rfl⟩)).reachable

/-- Consecutive selectors are joined through the chain between them. -/
theorem reachable_selNode_succ (hne : ∀ i, occ es (w i) ≠ []) (i : Fin k) :
    (chosenGraph es w).Reachable (selNode i) (selNode (i + 1)) := by
  obtain ⟨a, ha⟩ : ∃ a, (occ es (w i)).getLast? = some a := by
    cases h : occ es (w i) with
    | nil => exact absurd h (hne i)
    | cons x t => exact ⟨_, @List.getLast?_eq_some_getLast _ _ (List.cons_ne_nil x t)⟩
  have hmem : a ∈ occ es (w i) := List.mem_of_mem_getLast? ha
  refine (reachable_selNode_slotNode i hmem).trans ?_
  refine (reachable_covNode_of_usedSide (usedSide_of_mem_occ hmem) (Or.inl rfl) 5).trans ?_
  exact (chosenGraph_adj.mpr
    ⟨by simp [slotNode], Or.inl (ChosenAdj.selEnd i ha)⟩).reachable

theorem reachable_selNode_ofNat (hne : ∀ i, occ es (w i) ≠ []) :
    ∀ n : ℕ, (chosenGraph es w).Reachable (selNode (0 : Fin k)) (selNode (Fin.ofNat k n))
  | 0 => by
      have h : Fin.ofNat k 0 = (0 : Fin k) := Fin.ext (by simp [Fin.ofNat])
      rw [h]
  | n + 1 => by
      have h := (reachable_selNode_ofNat hne n).trans (reachable_selNode_succ hne (Fin.ofNat k n))
      have hc : Fin.ofNat k n + 1 = Fin.ofNat k (n + 1) :=
        Fin.ext (by simp [Fin.ofNat, Fin.val_add])
      rwa [hc] at h

/-- All selectors lie on one chosen circuit. -/
theorem reachable_selNode (hne : ∀ i, occ es (w i) ≠ []) (i : Fin k) :
    (chosenGraph es w).Reachable (selNode (0 : Fin k)) (selNode i) := by
  have h := reachable_selNode_ofNat hne i.val
  rwa [show Fin.ofNat k i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at h

/-- **The witness graph is connected.** Everything hangs off selector `0`. -/
theorem chosenGraph_connected (hne : ∀ i, occ es (w i) ≠ [])
    (hcov : ∀ j : Fin es.length, usedSide es w j false = true ∨ usedSide es w j true = true) :
    (chosenGraph es w).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨selNode 0, fun u ↦ ?_⟩
  obtain i | ⟨j, b', r⟩ := u
  · exact reachable_selNode hne i
  · obtain ⟨b, hu, hb'⟩ : ∃ b, usedSide es w j b = true ∧
        (b' = b ∨ usedSide es w j b' = false) := by
      by_cases h : usedSide es w j b' = true
      · exact ⟨b', h, Or.inl rfl⟩
      · simp only [Bool.not_eq_true] at h
        refine ⟨!b', ?_, Or.inr h⟩
        rcases hcov j with hc | hc <;> cases b' <;> simp_all
    obtain ⟨i, hi⟩ : ∃ i, (j, b) ∈ occ es (w i) := exists_mem_occ_of_usedSide hu
    exact (reachable_selNode hne i).trans
      ((reachable_selNode_slotNode i hi).trans (reachable_covNode_of_usedSide hu hb' r))

/-! ### The forward direction

A cover of exactly `k` non-isolated vertices, enumerated without repetition,
makes the witness graph a connected 2-factor — hence a Hamiltonian cycle, which
transfers to the gadget because every chosen edge is a construction edge. The
cycle itself is never written down. -/

theorem exists_isHamiltonianCycle_hcGraph (hinj : Function.Injective w)
    (hne : ∀ i, occ es (w i) ≠ [])
    (hcov : ∀ j : Fin es.length, ∃ i, w i = endpt es (j, false) ∨ w i = endpt es (j, true))
    (hw : ∀ i, w i ∈ vs) (hpos : 0 < es.length) :
    ∃ (a : HCNode k es.length) (p : (hcGraph k es vs).Walk a a), p.IsHamiltonianCycle := by
  have hcov' : ∀ j : Fin es.length,
      usedSide es w j false = true ∨ usedSide es w j true = true := by
    intro j
    obtain ⟨i, hi | hi⟩ := hcov j
    exacts [Or.inl (by simp only [usedSide, decide_eq_true_eq]; exact ⟨i, hi⟩),
      Or.inr (by simp only [usedSide, decide_eq_true_eq]; exact ⟨i, hi⟩)]
  haveI : Nontrivial (HCNode k es.length) :=
    ⟨⟨covNode ⟨0, hpos⟩ false 0, covNode ⟨0, hpos⟩ false 1, by simp⟩⟩
  exact exists_isHamiltonianCycle_mono (chosenGraph_le hw)
    (exists_isHamiltonianCycle_of_isCycles (chosenGraph_isCycles hinj hne)
      (chosenGraph_connected hne hcov'))

end Forward

/-! ## The reduction

Three branches, forced rather than cosmetic. Garey–Johnson assume
`1 ≤ K ≤ |V|` and at least one edge; our instances are arbitrary, so:

* `k ≥ n₁` (where `n₁` counts the *mentioned* vertices) is a yes-instance of
  VERTEX COVER — the mentioned vertices themselves cover — and goes to the
  triangle. This subsumes the edgeless case, which matters: with no edges and
  `k = 0` the raw construction emits the empty graph, a no-instance, while
  VERTEX COVER says yes.
* Otherwise `k = 0` is a no-instance: `n₁ > 0` means an edge exists and no
  empty set meets it. It goes to the one-vertex graph. (The raw construction is
  probably non-Hamiltonian here too, but the backward direction genuinely uses
  a selector to count against, and proving the degenerate case directly would
  be work spent on nothing.)
* Otherwise `1 ≤ k < n₁`, and both of those are load-bearing: `k ≥ 1` gives the
  backward direction its selector, and `k < n₁` is what lets a small cover be
  padded to exactly `k` mentioned vertices. -/

open scoped Classical in
/-- The gadget graph of an instance, with the two degenerate branches. -/
noncomputable def hcInstance (x : GraphThresholdInstance) : GraphInstance :=
  if (touched (graphEdgeList x.G)).length ≤ x.k then triangleInstance
  else if x.k = 0 then pointInstance
  else
    { V := HCNode x.k (graphEdgeList x.G).length
      G := hcGraph x.k (graphEdgeList x.G) (touched (graphEdgeList x.G)) }

variable {x : GraphThresholdInstance}

/-- Every listed pair is a genuine edge, so the list has no loops. -/
theorem hcLoopFree (p : x.V × x.V) (hp : p ∈ graphEdgeList x.G) : p.1 ≠ p.2 :=
  (adj_of_mem_graphEdgeList hp).ne

/-- Both directions read the cover through the listed graph, and this is the
identification that lets them: the enumeration is faithful. -/
theorem isVertexCover_graphEdgeList_iff {s : Finset x.V} :
    (ofEdgeList (graphEdgeList x.G)).IsVertexCover ↑s ↔ x.G.IsVertexCover ↑s := by
  rw [ofEdgeList_graphEdgeList]

/-- **The main branch, forward.** A cover of size at most `k`, with `k` below
the number of mentioned vertices, yields a Hamiltonian circuit of the gadget. -/
theorem exists_isHamiltonianCycle_of_vertexCover (hk0 : x.k ≠ 0)
    (hkn : x.k < (touched (graphEdgeList x.G)).length) (h : VERTEX_COVER x) :
    ∃ (a : HCNode x.k (graphEdgeList x.G).length)
      (p : (hcGraph x.k (graphEdgeList x.G) (touched (graphEdgeList x.G))).Walk a a),
      p.IsHamiltonianCycle := by
  obtain ⟨s, hs, hcard⟩ := h
  haveI : NeZero x.k := ⟨hk0⟩
  obtain ⟨w, hinj, hw, hcov⟩ :=
    exists_injective_cover_enumeration (isVertexCover_graphEdgeList_iff.mpr hs) hcard
      hkn.le hcLoopFree
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hkn)
  have hpos : 0 < (graphEdgeList x.G).length := length_pos_of_mem_touched hv
  exact exists_isHamiltonianCycle_hcGraph hinj
    (fun i ↦ mem_touched_iff_occ_ne_nil.mp (hw i)) hcov hw hpos

/-- **The main branch, backward.** A Hamiltonian circuit of the gadget yields a
cover of size at most `k`. -/
theorem vertexCover_of_isHamiltonianCycle (hk0 : x.k ≠ 0)
    {a : HCNode x.k (graphEdgeList x.G).length}
    {p : (hcGraph x.k (graphEdgeList x.G) (touched (graphEdgeList x.G))).Walk a a}
    (hp : p.IsHamiltonianCycle) : VERTEX_COVER x := by
  obtain ⟨s, hcard, hmeet⟩ :=
    exists_cover_of_isHamiltonianCycle hp ⟨0, Nat.pos_of_ne_zero hk0⟩
      (fun c ↦ mem_touched.mpr ⟨c, rfl⟩)
  refine ⟨s, isVertexCover_graphEdgeList_iff.mp (isVertexCover_ofEdgeList ?_), hcard⟩
  rintro ⟨u, v⟩ huv
  obtain ⟨j, h₁, h₂⟩ := exists_endpt_of_mem huv
  exact h₁ ▸ h₂ ▸ hmeet j

/-- **VERTEX COVER → HAMILTONIAN CIRCUIT** (Garey–Johnson Thm 3.4). -/
noncomputable def vertexCoverToHamiltonianCircuit : VERTEX_COVER ⟶ᵣ HAMILTONIAN_CIRCUIT where
  map := hcInstance
  correct x := by
    classical
    rw [hcInstance]
    by_cases h₁ : (touched (graphEdgeList x.G)).length ≤ x.k
    · rw [if_pos h₁]
      refine iff_of_true ⟨(touched (graphEdgeList x.G)).toFinset, ?_, ?_⟩
        hamiltonianCircuit_triangleInstance
      · exact isVertexCover_graphEdgeList_iff.mp (isVertexCover_touched _)
      · rw [List.toFinset_card_of_nodup (nodup_touched _)]; exact h₁
    · rw [if_neg h₁]
      push Not at h₁
      by_cases h₂ : x.k = 0
      · rw [if_pos h₂]
        refine iff_of_false ?_ not_hamiltonianCircuit_pointInstance
        rintro ⟨s, hs, hcard⟩
        rw [h₂, Nat.le_zero, Finset.card_eq_zero] at hcard
        subst hcard
        -- `n₁ > 0` names a mentioned vertex, hence an entry, hence an adjacency.
        obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h₁)
        obtain ⟨p, hp, -⟩ := exists_mem_of_mem_touched hv
        exact absurd (hs (adj_of_mem_graphEdgeList hp)) (by simp)
      · rw [if_neg h₂]
        constructor
        · intro h
          obtain ⟨a, p, hp⟩ := exists_isHamiltonianCycle_of_vertexCover h₂ h₁ h
          exact ⟨a, p, hp⟩
        · rintro ⟨a, p, hp⟩
          exact vertexCover_of_isHamiltonianCycle h₂ hp

end Hardness

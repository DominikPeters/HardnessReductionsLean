import HardnessReductions.Networks.Encoding
import HardnessReductions.Sets.ExactCover3.Encoding
import HardnessReductions.Networks.SteinerTree.FromExactCover3

/-!
# The X3C → STEINER TREE program

The instance map of `Networks/SteinerTree/FromExactCover3.lean` as a `Code`
program. By the generic theorem it is polynomial-cost and polynomial-size with
no further proof.

## Canonical 3-sets

The gadget has one vertex per available *3-set*, and a concrete X3C instance
names its sets by index triples: two triples may name the same set (they may
be permutations of each other, or repeated outright), and a triple with a
repeated or out-of-range index names no 3-set at all. The program therefore
puts each triple in canonical form before it can serve as a name:

* **sort** it (`sortCode`), by two minima, two maxima and one subtraction for
  the middle entry — the language has no comparison-sort, and none is needed
  for three entries;
* **keep** the strictly increasing in-range ones (`canonTest`). A triple is
  strictly increasing after sorting exactly when its three indices are
  distinct, and in range exactly when they name positions, so the survivors are
  exactly the triples naming a 3-set;
* **dedup** (`Code.dedupBy tripleEq`). Distinct sorted triples name distinct
  sets, so the surviving list is in bijection with the decoded instance's
  available 3-sets — which is what lets the certificate number the gadget's set
  vertices by positions of this list.

## The layout, and the budget

Positions of the emitted vertex list are laid out root, elements, sets: the
root is `0`, the `j`-th ground element is `1 + j`, and the `i`-th canonical
3-set is `1 + n + i`. This is the order the numbering kit lays a
`Option (Fin n ⊕ _)` out in (`Numbering.option`, `Numbering.sum`), so the
certificate's layout is read off the combinators rather than hand-rolled. Each
emitted key has its smaller position first — `0 < 1 + j ≤ n < 1 + n + i` —
which is what the decoder's weight lookup at `(min, max)` asks for.

The budget is `4 * (n / 3)`, and the language has no division. The standing
workaround applies (`STYLE.md`): the quotient is the *length of a list*, here
the element positions `j` with `3 * j + 3 ≤ n`, of which there are exactly
`n / 3`.
-/

namespace Hardness
namespace Cert

namespace SteinerCode

/-! ## Sorting a triple -/

/-- Minimum, as a program. -/
def natMin : Code (.pair .nat .nat) .nat := .branch .natLe .fst .snd

/-- Maximum, as a program. -/
def natMax : Code (.pair .nat .nat) .nat := .branch .natLe .snd .fst

theorem natMin_eval (a b : ℕ) : natMin.eval (a, b) = min a b := by
  have h : natMin.eval (a, b) = if decide (a ≤ b) = true then a else b := rfl
  rw [h, Nat.min_def]
  by_cases hab : a ≤ b
  · rw [if_pos (decide_eq_true hab), if_pos hab]
  · rw [if_neg (by simpa using hab), if_neg hab]

theorem natMax_eval (a b : ℕ) : natMax.eval (a, b) = max a b := by
  have h : natMax.eval (a, b) = if decide (a ≤ b) = true then b else a := rfl
  rw [h, Nat.max_def]
  by_cases hab : a ≤ b
  · rw [if_pos (decide_eq_true hab), if_pos hab]
  · rw [if_neg (by simpa using hab), if_neg hab]

/-- The sorted form of an index triple: smallest, middle, largest. The middle
entry is the total minus the other two, which is what makes the program three
comparisons rather than a sorting network. -/
def sortTriple (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min t.1 (min t.2.1 t.2.2),
    t.1 + t.2.1 + t.2.2 - min t.1 (min t.2.1 t.2.2) - max t.1 (max t.2.1 t.2.2),
    max t.1 (max t.2.1 t.2.2))

/-- **Sorting permutes**: the sorted triple names the same three indices. -/
theorem mem_sortTriple (t : ℕ × ℕ × ℕ) (v : ℕ) :
    (v = (sortTriple t).1 ∨ v = (sortTriple t).2.1 ∨ v = (sortTriple t).2.2) ↔
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) := by
  obtain ⟨a, b, c⟩ := t
  simp only [sortTriple]
  omega

/-- The sorted triple is sorted. -/
theorem sortTriple_le (t : ℕ × ℕ × ℕ) :
    (sortTriple t).1 ≤ (sortTriple t).2.1 ∧ (sortTriple t).2.1 ≤ (sortTriple t).2.2 := by
  obtain ⟨a, b, c⟩ := t
  simp only [sortTriple]
  omega

/-- The first, second and third index of a triple, as programs. -/
def tripleFst : Code Set3Ty .nat := .fst

@[inherit_doc tripleFst] def tripleSnd : Code Set3Ty .nat := .comp .snd .fst

@[inherit_doc tripleFst] def tripleTrd : Code Set3Ty .nat := .comp .snd .snd

/-- Sorting a triple, as a program. -/
def sortCode : Code Set3Ty Set3Ty :=
  .pair
    (.comp (.pair tripleFst (.comp (.pair tripleSnd tripleTrd) natMin)) natMin)
    (.pair
      (.comp
        (.pair
          (.comp (.pair (Code.add (Code.add tripleFst tripleSnd) tripleTrd)
            (.comp (.pair tripleFst (.comp (.pair tripleSnd tripleTrd) natMin)) natMin)) .natSub)
          (.comp (.pair tripleFst (.comp (.pair tripleSnd tripleTrd) natMax)) natMax)) .natSub)
      (.comp (.pair tripleFst (.comp (.pair tripleSnd tripleTrd) natMax)) natMax))

theorem sortCode_eval (t : ℕ × ℕ × ℕ) : sortCode.eval t = sortTriple t := by
  obtain ⟨a, b, c⟩ := t
  have h : sortCode.eval (a, b, c) =
      (natMin.eval (a, natMin.eval (b, c)),
        (a + b + c - natMin.eval (a, natMin.eval (b, c)) - natMax.eval (a, natMax.eval (b, c)),
          natMax.eval (a, natMax.eval (b, c)))) := rfl
  rw [h, natMin_eval, natMin_eval, natMax_eval, natMax_eval]
  rfl

/-! ## Canonical 3-sets -/

/-- The keep-test on a sorted triple, against the number of ground elements
(threaded as environment): strictly increasing and in range. -/
def canonTest : Code (.pair .nat Set3Ty) .bool :=
  Code.and (Code.lt (.comp .snd tripleFst) (.comp .snd tripleSnd))
    (Code.and (Code.lt (.comp .snd tripleSnd) (.comp .snd tripleTrd))
      (Code.lt (.comp .snd tripleTrd) .fst))

theorem canonTest_eval_true (n : ℕ) (t : ℕ × ℕ × ℕ) :
    canonTest.eval (n, t) = true ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n := by
  rw [canonTest, and_eval_true, and_eval_true, lt_eval_true, lt_eval_true, lt_eval_true]
  exact Iff.rfl

/-- Equality of index triples, as a program. -/
def tripleEq : Code (.pair Set3Ty Set3Ty) .bool :=
  Code.and (.comp (.pair (.comp .fst tripleFst) (.comp .snd tripleFst)) .natEq)
    (Code.and (.comp (.pair (.comp .fst tripleSnd) (.comp .snd tripleSnd)) .natEq)
      (.comp (.pair (.comp .fst tripleTrd) (.comp .snd tripleTrd)) .natEq))

theorem tripleEq_eval (a b : ℕ × ℕ × ℕ) : tripleEq.eval (a, b) = decide (a = b) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have h : tripleEq.eval ((a1, a2, a3), (b1, b2, b3)) =
      (decide (a1 = b1) && (decide (a2 = b2) && decide (a3 = b3))) := rfl
  rw [h]
  simp [Prod.ext_iff]

/-- The canonical 3-set list of a concrete X3C instance: the input's triples,
sorted, filtered down to the strictly increasing in-range ones, deduplicated. -/
def canonSets (x : ExactCover3Ty.denote) : List (ℕ × ℕ × ℕ) :=
  ((x.2.map sortTriple).filter
    fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < x.1.length)).dedup

/-- The canonical 3-set list, as a program. -/
def setsCode : Code ExactCover3Ty (.list Set3Ty) :=
  .comp (.pair (.comp .fst .listLen) (.comp .snd (.listMap sortCode)))
    (.comp (Code.filterEnv canonTest) (Code.dedupBy tripleEq))

theorem setsCode_eval (x : ExactCover3Ty.denote) : setsCode.eval x = canonSets x := by
  have h : setsCode.eval x =
      (Code.dedupBy tripleEq).eval
        ((Code.filterEnv canonTest).eval (x.1.length, x.2.map sortCode.eval)) := rfl
  rw [h, filterEnv_eval, dedupBy_eval tripleEq_eval, canonSets,
    List.map_congr_left fun t _ ↦ sortCode_eval t]
  refine congrArg List.dedup (List.filter_congr fun t _ ↦ ?_)
  refine Bool.eq_iff_iff.mpr ?_
  rw [canonTest_eval_true, decide_eq_true_iff]

theorem nodup_canonSets (x : ExactCover3Ty.denote) : (canonSets x).Nodup :=
  List.nodup_dedup _

/-- Membership in the canonical 3-set list. -/
theorem mem_canonSets (x : ExactCover3Ty.denote) (t : ℕ × ℕ × ℕ) :
    t ∈ canonSets x ↔
      (∃ u ∈ x.2, sortTriple u = t) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < x.1.length := by
  rw [canonSets, List.mem_dedup, List.mem_filter, List.mem_map, decide_eq_true_iff]

/-! ## The emitted instance -/

/-- The number of ground elements. -/
def numElems : Code ExactCover3Ty .nat := .comp .fst .listLen

/-- The number of canonical 3-sets. -/
def numSets : Code ExactCover3Ty .nat := .comp setsCode .listLen

/-- The vertex list: the root, one label per canonical 3-set, one per ground
element. Labels are irrelevant under the decoding — only the length is — so
they are all `0`. -/
def verticesCode : Code ExactCover3Ty (.list .nat) :=
  Code.cons (.const .nat 0)
    (Code.append (.comp .fst (.listMap (.const .nat 0)))
      (.comp setsCode (.listMap (.const .nat 0))))

theorem length_verticesCode_eval (x : ExactCover3Ty.denote) :
    (verticesCode.eval x).length = x.1.length + (canonSets x).length + 1 := by
  have h : verticesCode.eval x =
      0 :: (x.1.map (fun _ ↦ 0) ++ (setsCode.eval x).map fun _ ↦ 0) := rfl
  rw [h, List.length_cons, List.length_append, List.length_map, List.length_map,
    setsCode_eval]

/-- The four edges of one canonical 3-set: to the root, and to its three
elements. The environment carries the number of ground elements, the element is
the 3-set paired with its position. -/
def edgeBlock : Code (.pair .nat (.pair Set3Ty .nat))
    (.list (.pair (.pair .nat .nat) .nat)) :=
  Code.cons
    (.pair (.pair (.const .nat 0)
      (Code.add (Code.add (.const .nat 1) .fst) (.comp .snd .snd))) (.const .nat 1))
    (Code.cons
      (.pair (.pair (Code.add (.const .nat 1) (.comp (.comp .snd .fst) tripleFst))
        (Code.add (Code.add (.const .nat 1) .fst) (.comp .snd .snd))) (.const .nat 1))
      (Code.cons
        (.pair (.pair (Code.add (.const .nat 1) (.comp (.comp .snd .fst) tripleSnd))
          (Code.add (Code.add (.const .nat 1) .fst) (.comp .snd .snd))) (.const .nat 1))
        (.comp
          (.pair (.pair (Code.add (.const .nat 1) (.comp (.comp .snd .fst) tripleTrd))
            (Code.add (Code.add (.const .nat 1) .fst) (.comp .snd .snd))) (.const .nat 1))
          .listSingle)))

/-- The four edges of one canonical 3-set, at the `ℕ` level. -/
def edgeBlockOf (n : ℕ) (q : (ℕ × ℕ × ℕ) × ℕ) : List ((ℕ × ℕ) × ℕ) :=
  [((0, 1 + n + q.2), 1), ((1 + q.1.1, 1 + n + q.2), 1),
    ((1 + q.1.2.1, 1 + n + q.2), 1), ((1 + q.1.2.2, 1 + n + q.2), 1)]

theorem edgeBlock_eval (n : ℕ) (q : (ℕ × ℕ × ℕ) × ℕ) :
    edgeBlock.eval (n, q) = edgeBlockOf n q := rfl

/-- The weighted-edge list. -/
def edgesCode : Code ExactCover3Ty (.list (.pair (.pair .nat .nat) .nat)) :=
  .comp (.pair numElems (.comp setsCode .listEnum)) (.comp (.listMapEnv edgeBlock) .listJoin)

theorem edgesCode_eval (x : ExactCover3Ty.denote) :
    edgesCode.eval x =
      ((canonSets x).zipIdx.map (edgeBlockOf x.1.length)).flatten := by
  have h : edgesCode.eval x =
      ((setsCode.eval x).zipIdx.map fun q ↦ edgeBlock.eval (x.1.length, q)).flatten := rfl
  rw [h, setsCode_eval]
  exact congrArg List.flatten (List.map_congr_left fun q _ ↦ edgeBlock_eval _ q)

/-- The required vertices: the root, and every ground element. -/
def requiredCode : Code ExactCover3Ty (.list .nat) :=
  Code.cons (.const .nat 0)
    (.comp (.pair (.const .nat 1) (.comp .fst Code.indices)) (.listMapEnv .natAdd))

theorem requiredCode_eval (x : ExactCover3Ty.denote) :
    requiredCode.eval x = 0 :: (List.range x.1.length).map fun j ↦ 1 + j := by
  have h : requiredCode.eval x = 0 :: (Code.indices.eval x.1).map fun j ↦ 1 + j := rfl
  rw [h, indices_eval]

/-- The element positions `j` with `3 * j + 3 ≤ n`: exactly `n / 3` of them,
which is how a program without division computes a quotient. -/
def thirdTest : Code (.pair .nat (.pair .nat .nat)) .bool :=
  .comp (.pair (Code.add (Code.mul (.const .nat 3) (.comp .snd .snd)) (.const .nat 3)) .fst)
    .natLe

theorem thirdTest_eval (n : ℕ) (q : ℕ × ℕ) :
    thirdTest.eval (n, q) = decide (3 * q.2 + 3 ≤ n) := rfl

@[inherit_doc thirdTest]
def quotList : Code ExactCover3Ty (.list (.pair .nat .nat)) :=
  .comp (.pair numElems (.comp .fst .listEnum)) (Code.filterEnv thirdTest)

theorem length_quotList_eval (x : ExactCover3Ty.denote) :
    (quotList.eval x).length = x.1.length / 3 := by
  have h : quotList.eval x = (Code.filterEnv thirdTest).eval (x.1.length, x.1.zipIdx) := rfl
  -- stated over plain `ℕ`s: an inequality at `Ty.nat.denote` is not `ℕ`
  -- syntactically, and `omega` drops it (`STYLE.md`, "omega")
  have key : ∀ m j : ℕ, decide (3 * j + 3 ≤ m) = decide (j < m / 3) :=
    fun m j ↦ decide_eq_decide.mpr (by omega)
  rw [h, filterEnv_eval,
    List.filter_congr (fun q _ ↦ (thirdTest_eval x.1.length q).trans (key _ _)),
    length_filter_zipIdx_lt]
  omega

/-- The budget: `4 * (n / 3)`. -/
def budgetCode : Code ExactCover3Ty .nat :=
  Code.mul (.const .nat 4) (.comp quotList .listLen)

theorem budgetCode_eval (x : ExactCover3Ty.denote) :
    budgetCode.eval x = 4 * (x.1.length / 3) := by
  rw [show budgetCode.eval x = 4 * (quotList.eval x).length from rfl, length_quotList_eval]

end SteinerCode

open SteinerCode

/-- **The instance map**: the two-level gadget of `FromExactCover3.lean`, laid
out root, 3-sets, elements. -/
def steinerCode : Code ExactCover3Ty SteinerTy :=
  .pair verticesCode (.pair edgesCode (.pair requiredCode budgetCode))

/-- One available 3-set `{0, 1, 2}` over three elements: five vertices, four
unit edges, the root and the three elements required, budget `4`. -/
example : steinerCode.eval ([9, 9, 9], [(2, 0, 1)]) =
    ([0, 0, 0, 0, 0],
      ([((0, 4), 1), ((1, 4), 1), ((2, 4), 1), ((3, 4), 1)], ([0, 1, 2, 3], 4))) := by
  rfl

/-- Junk is dropped: a triple with a repeated index and a triple naming a
position that does not exist name no 3-set, and the permuted duplicate of a
kept triple is deduplicated away. -/
example : steinerCode.eval ([9, 9, 9], [(0, 0, 1), (0, 1, 7), (1, 0, 2), (0, 1, 2)]) =
    ([0, 0, 0, 0, 0],
      ([((0, 4), 1), ((1, 4), 1), ((2, 4), 1), ((3, 4), 1)], ([0, 1, 2, 3], 4))) := by
  rfl

end Cert
end Hardness

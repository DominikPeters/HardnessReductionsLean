import HardnessReductions.Logic.Sat.Encoding
import HardnessReductions.Ordering.Encoding

/-!
# NAE3SAT → BETWEENNESS as a certified program

Opatrný's gadget (`Ordering/Betweenness/FromNae3Sat.lean`), expressed as a
`Code` program over concrete instances. By the generic theorem
(`Code.cost_size_le_polyBound`) it is polynomial-cost and polynomial-size with
no further proof.

*The elements.* One entry for the centre, then two per variable slot, then
three per clause, then one per clause — the block layout
`Numbering.option ((fin _).prod boolRev |>.sum ((fin _).prod (fin 3) |>.sum (fin _)))`
that `Adequacy.lean` reads the emitted list off as. The labels are ignored
under the decoding; only the number of entries matters.

*The triples.* The four blocks of the gadget in the order the mathematical
layer lists them: the complementary pairs, the occurrence links, the two
triples of each clause, and the degenerate triple of each clause whose width
is not three. The last block is a `filter`, not a branch: the whole instance
is a no-instance as soon as one such clause exists, and the emitted triple
`(0, 0, 0)` says so with no test on the input as a whole.

*Reading a literal.* The occurrence links need each clause's first three
literals as `(variable slot, polarity)` pairs, with a default for a clause too
short to have one. The clause's literals are mapped to slot–polarity pairs
first, and the default is then the pair `(dummy slot, true)` — the language's
`getD`, `listNth` with the default appended (`padLit` is the same idiom for a
literal).
-/

namespace Hardness
namespace Cert

namespace BtwSystemCode

/-! ### The slots -/

/-- The variable list, padded with the dummy slot: one entry per slot, in the
order `varSlot` numbers them. -/
def slotsCode : Code SatTy (.list .nat) :=
  Code.append varsCode (.const (.list .nat) [0])

/-- The padded slot list. -/
def slotList (x : SatTy.denote) : List ℕ := vsOf x ++ [0]

theorem slotsCode_eval (x : SatTy.denote) : slotsCode.eval x = slotList x := by
  have h : slotsCode.eval x = varsCode.eval x ++ [0] := rfl
  rw [h, varsCode_eval]
  rfl

theorem length_slotList (x : SatTy.denote) :
    (slotList x).length = (vsOf x).length + 1 := by
  simp [slotList]

/-! ### The elements -/

/-- The element list: the centre, then two entries per variable slot, then
three per clause, then one per clause. -/
def elemsCode : Code SatTy (.list .nat) :=
  Code.append (.const (.list .nat) [0])
    (Code.append
      (.comp slotsCode (.comp (.listMap (.const (.list .nat) [0, 0])) .listJoin))
      (Code.append
        (.comp (.listMap (.const (.list .nat) [0, 0, 0])) .listJoin)
        (.listMap (.const .nat 0))))

/-- The element list, as a list. -/
def elemList (x : SatTy.denote) : List ℕ :=
  [0] ++ ((((slotList x).map fun _ ↦ [0, 0]).flatten) ++
    (((x.map fun _ ↦ [0, 0, 0]).flatten) ++ (x.map fun _ ↦ 0)))

theorem elemsCode_eval (x : SatTy.denote) : elemsCode.eval x = elemList x := by
  have h : elemsCode.eval x = [0] ++ (((slotsCode.eval x).map fun _ ↦ [0, 0]).flatten ++
      (((x.map fun _ ↦ [0, 0, 0]).flatten) ++ (x.map fun _ ↦ 0))) := rfl
  rw [h, slotsCode_eval]
  rfl

theorem length_flatten_const {α : Type*} (l : List α) (k : ℕ) :
    ((l.map fun _ ↦ List.replicate k (0 : ℕ)).flatten).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_replicate,
      List.length_cons, ih, Nat.mul_succ]
    omega

theorem length_elemList (x : SatTy.denote) :
    (elemList x).length = 2 * (slotList x).length + 4 * x.length + 1 := by
  have h2 : (((slotList x).map fun _ ↦ [0, 0]).flatten).length = 2 * (slotList x).length :=
    length_flatten_const (k := 2) _
  have h3 : (((x.map fun _ ↦ [0, 0, 0]).flatten)).length = 3 * x.length :=
    length_flatten_const (k := 3) _
  simp only [elemList, List.length_append, List.length_cons, List.length_nil,
    List.length_map, h2, h3]
  omega

/-! ### The complementary pairs

Slot `i` owns the elements `2 * i + 1` and `2 * i + 2`; position `0` is the
centre. -/

/-- The pair triple of an enumerated slot `(label, i)`. -/
def pairEntry : Code (.pair .nat .nat) OrderedTripleTy :=
  .pair (Code.add (Code.mul (.const .nat 2) .snd) (.const .nat 1))
    (.pair (.const .nat 0) (Code.add (Code.mul (.const .nat 2) .snd) (.const .nat 2)))

/-- The pair block: one triple per variable slot. -/
def pairsCode : Code SatTy (.list OrderedTripleTy) :=
  .comp slotsCode (.comp .listEnum (.listMap pairEntry))

/-- The pair block, as a list. -/
def pairList (x : SatTy.denote) : List OrderedTripleTy.denote :=
  (slotList x).zipIdx.map fun q ↦ (2 * q.2 + 1, (0, 2 * q.2 + 2))

theorem pairsCode_eval (x : SatTy.denote) : pairsCode.eval x = pairList x := by
  have h : pairsCode.eval x =
      (slotsCode.eval x).zipIdx.map fun q ↦ (2 * q.2 + 1, (0, 2 * q.2 + 2)) := rfl
  rw [h, slotsCode_eval]
  rfl

/-! ### The occurrence links and the clause triples

Both blocks are indexed by the enumerated clause list, and both need the
element numbering's offsets: the occurrence block starts after the centre and
the `2 * (slots)` literal elements, the fresh elements after the `3 * (clauses)`
occurrences. The environment carries the variable list and the clause count,
which is all the offsets are computed from. -/

/-- The environment of the clause-indexed blocks: the variable list and the
number of clauses. -/
abbrev EnvTy : Ty := .pair (.list .nat) .nat

/-- The environment: the deduplicated variable list, and the clause count. -/
def envCode : Code SatTy EnvTy := .pair varsCode .listLen

/-- The input of a clause-indexed entry: the environment and an enumerated
clause. -/
abbrev EntryTy : Ty := .pair EnvTy (.pair ClauseTy .nat)

/-- The position of the first occurrence element: past the centre and the two
literal elements of each of the `vs.length + 1` slots. -/
def occBase (vs : List ℕ) : ℕ := 2 * vs.length + 3

/-- The position of the fresh element of clause `i`. -/
def auxNum (vs : List ℕ) (m i : ℕ) : ℕ := occBase vs + 3 * m + i

/-- The position of occurrence slot `j` of clause `i`. -/
def occNum (vs : List ℕ) (i j : ℕ) : ℕ := occBase vs + 3 * i + j

/-- The variable list, out of an entry's input. -/
def vsC : Code EntryTy (.list .nat) := .comp .fst .fst

/-- The clause count, out of an entry's input. -/
def mC : Code EntryTy .nat := .comp .fst .snd

/-- The clause, out of an entry's input. -/
def cC : Code EntryTy ClauseTy := .comp .snd .fst

/-- The clause index, out of an entry's input. -/
def iC : Code EntryTy .nat := .comp .snd .snd

/-- The first occurrence position, as a program. -/
def occBaseC : Code EntryTy .nat :=
  Code.add (Code.mul (.const .nat 2) (.comp vsC .listLen)) (.const .nat 3)

/-- The position of occurrence slot `j` of the entry's clause. -/
def occNumC (j : ℕ) : Code EntryTy .nat :=
  Code.add (Code.add occBaseC (Code.mul (.const .nat 3) iC)) (.const .nat j)

/-- The position of the entry's fresh element. -/
def auxNumC : Code EntryTy .nat :=
  Code.add (Code.add occBaseC (Code.mul (.const .nat 3) mC)) iC

/-- The clause's literals as `(variable slot, polarity)` pairs. -/
def spListC : Code EntryTy (.list (.pair .nat .bool)) :=
  .comp (.pair vsC cC)
    (.listMapEnv (.pair (.comp (.pair .fst (.comp .snd .fst)) slotOfCode) (.comp .snd .snd)))

/-- The slot–polarity pairs of a clause. -/
def spOf (vs : List ℕ) (c : ClauseTy.denote) : List (ℕ × Bool) :=
  c.map fun p ↦ ((varSlot vs p.1).1, p.2)

theorem spListC_eval (vs : List ℕ) (m : ℕ) (c : ClauseTy.denote) (i : ℕ) :
    spListC.eval ((vs, m), (c, i)) = spOf vs c := by
  have h : spListC.eval ((vs, m), (c, i))
      = c.map fun p ↦ (slotOfCode.eval (vs, p.1), p.2) := rfl
  rw [h, spOf]
  exact List.map_congr_left fun p _ ↦ by rw [slotOfCode_eval]

/-- The slot–polarity pair occurrence slot `j` reads: the `j`-th literal's,
or the dummy slot's positive literal when the clause is too short. -/
def readSp (vs : List ℕ) (c : ClauseTy.denote) (j : ℕ) : ℕ × Bool :=
  ((spOf vs c)[j]?).getD (vs.length, true)

/-- The one-element list holding the pair occurrence slot `j` reads: `listNth`
with the default appended, which is the language's `getD`. -/
def readSpC (j : ℕ) : Code EntryTy (.list (.pair .nat .bool)) :=
  .comp
    (.pair
      (Code.append (.comp (.pair spListC (.const .nat j)) Code.listNth)
        (.comp (.pair (.comp vsC .listLen) (.const .bool true)) .listSingle))
      (.const .nat 0))
    Code.listNth

theorem readSpC_eval (j : ℕ) (vs : List ℕ) (m : ℕ) (c : ClauseTy.denote) (i : ℕ) :
    (readSpC j).eval ((vs, m), (c, i)) = [readSp vs c j] := by
  have h : (readSpC j).eval ((vs, m), (c, i))
      = Code.listNth.eval
          (Code.listNth.eval (spListC.eval ((vs, m), (c, i)), j) ++ [(vs.length, true)], 0) := rfl
  rw [h, spListC_eval]
  by_cases hj : j < (spOf vs c).length
  · have hin : (Code.listNth (τ := .pair .nat .bool)).eval (spOf vs c, j)
        = [(spOf vs c)[j]] := listNth_eval hj
    rw [hin, listNth_eval (by simp)]
    simp [readSp, List.getElem?_eq_getElem hj]
  · have hnone : (spOf vs c)[j]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    have hin : (Code.listNth (τ := .pair .nat .bool)).eval (spOf vs c, j) = [] :=
      listNth_eval_of_le (by omega)
    rw [hin, listNth_eval (by simp)]
    simp [readSp, hnone]

/-- The link triple of an occurrence: the occurrence element, the centre, and
the *complement* of the literal the occurrence reads. -/
def linkTripleOf (occ : ℕ) (sp : ℕ × Bool) : OrderedTripleTy.denote :=
  (occ, (0, 1 + 2 * sp.1 + (if sp.2 = true then 1 else 0)))

/-- The link triple of occurrence slot `j`, as a one-element list. -/
def linkEntryC (j : ℕ) : Code EntryTy (.list OrderedTripleTy) :=
  .comp (.pair (occNumC j) (readSpC j))
    (.listMapEnv
      (.pair .fst
        (.pair (.const .nat 0)
          (Code.add
            (Code.add (.const .nat 1) (Code.mul (.const .nat 2) (.comp .snd .fst)))
            (.branch (.comp .snd .snd) (.const .nat 1) (.const .nat 0))))))

theorem linkEntryC_eval (j : ℕ) (vs : List ℕ) (m : ℕ) (c : ClauseTy.denote) (i : ℕ) :
    (linkEntryC j).eval ((vs, m), (c, i)) =
      [linkTripleOf (occNum vs i j) (readSp vs c j)] := by
  have h : (linkEntryC j).eval ((vs, m), (c, i))
      = ((readSpC j).eval ((vs, m), (c, i))).map fun sp ↦
          ((occNumC j).eval ((vs, m), (c, i)),
            (0, 1 + 2 * sp.1 + (if sp.2 = true then 1 else 0))) := rfl
  have hocc : (occNumC j).eval ((vs, m), (c, i)) = occNum vs i j := by
    have h1 : (occNumC j).eval ((vs, m), (c, i)) = 2 * vs.length + 3 + 3 * i + j := rfl
    rw [h1, occNum, occBase]
  rw [h, readSpC_eval, hocc]
  rfl

/-- The three link triples of a clause. -/
def linksEntryC : Code EntryTy (.list OrderedTripleTy) :=
  Code.append (Code.append (linkEntryC 0) (linkEntryC 1)) (linkEntryC 2)

/-- The link block: three triples per clause. -/
def linksCode : Code SatTy (.list OrderedTripleTy) :=
  .comp (.pair envCode .listEnum) (.comp (.listMapEnv linksEntryC) .listJoin)

/-- The link block, as a list. -/
def linkList (x : SatTy.denote) : List OrderedTripleTy.denote :=
  (x.zipIdx.map fun q ↦
    [linkTripleOf (occNum (vsOf x) q.2 0) (readSp (vsOf x) q.1 0),
      linkTripleOf (occNum (vsOf x) q.2 1) (readSp (vsOf x) q.1 1),
      linkTripleOf (occNum (vsOf x) q.2 2) (readSp (vsOf x) q.1 2)]).flatten

theorem linksCode_eval (x : SatTy.denote) : linksCode.eval x = linkList x := by
  have h : linksCode.eval x =
      (x.zipIdx.map fun q ↦ linksEntryC.eval ((varsCode.eval x, x.length), q)).flatten := rfl
  rw [h, varsCode_eval, linkList]
  refine congrArg List.flatten (List.map_congr_left fun q _ ↦ ?_)
  have he : linksEntryC.eval ((vsOf x, x.length), q)
      = ((linkEntryC 0).eval ((vsOf x, x.length), q)
          ++ (linkEntryC 1).eval ((vsOf x, x.length), q))
        ++ (linkEntryC 2).eval ((vsOf x, x.length), q) := rfl
  rw [he, linkEntryC_eval, linkEntryC_eval, linkEntryC_eval]
  rfl

/-! ### The clause triples -/

/-- The two triples of a clause: its fresh element opposite the first
occurrence, and between the other two. -/
def clauseEntryC : Code EntryTy (.list OrderedTripleTy) :=
  Code.cons (.pair (occNumC 0) (.pair (.const .nat 0) auxNumC))
    (.comp (.pair (occNumC 1) (.pair auxNumC (occNumC 2))) .listSingle)

/-- The clause block: two triples per clause. -/
def clausesCode : Code SatTy (.list OrderedTripleTy) :=
  .comp (.pair envCode .listEnum) (.comp (.listMapEnv clauseEntryC) .listJoin)

/-- The clause block, as a list. -/
def clauseList (x : SatTy.denote) : List OrderedTripleTy.denote :=
  (x.zipIdx.map fun q ↦
    [(occNum (vsOf x) q.2 0, (0, auxNum (vsOf x) x.length q.2)),
      (occNum (vsOf x) q.2 1,
        (auxNum (vsOf x) x.length q.2, occNum (vsOf x) q.2 2))]).flatten

theorem clausesCode_eval (x : SatTy.denote) : clausesCode.eval x = clauseList x := by
  have h : clausesCode.eval x =
      (x.zipIdx.map fun q ↦ clauseEntryC.eval ((varsCode.eval x, x.length), q)).flatten := rfl
  rw [h, varsCode_eval, clauseList]
  refine congrArg List.flatten (List.map_congr_left fun q _ ↦ ?_)
  have hocc : ∀ j : ℕ, (occNumC j).eval ((vsOf x, x.length), q) = occNum (vsOf x) q.2 j := by
    intro j
    have h1 : (occNumC j).eval ((vsOf x, x.length), q) = 2 * (vsOf x).length + 3 + 3 * q.2 + j :=
      rfl
    rw [h1, occNum, occBase]
  have haux : auxNumC.eval ((vsOf x, x.length), q) = auxNum (vsOf x) x.length q.2 := by
    have h1 : auxNumC.eval ((vsOf x, x.length), q)
        = 2 * (vsOf x).length + 3 + 3 * x.length + q.2 := rfl
    rw [h1, auxNum, occBase]
  have he : clauseEntryC.eval ((vsOf x, x.length), q)
      = [((occNumC 0).eval ((vsOf x, x.length), q),
            (0, auxNumC.eval ((vsOf x, x.length), q))),
          ((occNumC 1).eval ((vsOf x, x.length), q),
            (auxNumC.eval ((vsOf x, x.length), q),
              (occNumC 2).eval ((vsOf x, x.length), q)))] := rfl
  rw [he, hocc, hocc, hocc, haux]

/-! ### The width guard -/

/-- The degenerate triple of each clause whose width is not three. -/
def widthCode : Code SatTy (.list OrderedTripleTy) :=
  .comp
    (.listMap
      (.branch (.comp (.pair .listLen (.const .nat 3)) .natEq)
        (.const (.list OrderedTripleTy) [])
        (.const (.list OrderedTripleTy) [(0, (0, 0))])))
    .listJoin

/-- The width block, as a list. -/
def widthList (x : SatTy.denote) : List OrderedTripleTy.denote :=
  (x.map fun c ↦ if c.length = 3 then [] else [((0 : ℕ), ((0 : ℕ), (0 : ℕ)))]).flatten

theorem widthCode_eval (x : SatTy.denote) : widthCode.eval x = widthList x := by
  have h : widthCode.eval x =
      (x.map fun c ↦ if decide (c.length = 3) = true then []
        else [((0 : ℕ), ((0 : ℕ), (0 : ℕ)))]).flatten := rfl
  rw [h, widthList]
  refine congrArg List.flatten (List.map_congr_left fun c _ ↦ ?_)
  by_cases hc : c.length = 3
  · rw [if_pos (decide_eq_true hc), if_pos hc]
  · rw [if_neg (by simp [hc]), if_neg hc]

/-- All the triples, in the order the mathematical layer lists them. -/
def triplesCode : Code SatTy (.list OrderedTripleTy) :=
  Code.append (Code.append (Code.append pairsCode linksCode) clausesCode) widthCode

/-- The triple list. -/
def tripleList (x : SatTy.denote) : List OrderedTripleTy.denote :=
  ((pairList x ++ linkList x) ++ clauseList x) ++ widthList x

theorem triplesCode_eval (x : SatTy.denote) : triplesCode.eval x = tripleList x := by
  have h : triplesCode.eval x =
      ((pairsCode.eval x ++ linksCode.eval x) ++ clausesCode.eval x) ++ widthCode.eval x := rfl
  rw [h, pairsCode_eval, linksCode_eval, clausesCode_eval, widthCode_eval]
  rfl

end BtwSystemCode

open BtwSystemCode

/-- NAE3SAT → BETWEENNESS as a program of the builder language: the centre, the
literal elements, the occurrence elements and the clause elements, together
with the four blocks of triples. -/
def btwSystemCode : Code SatTy TripleSystemTy := .pair elemsCode triplesCode

/-- One clause of three literals over two variables. The deduplicated variable
list is `[1, 0]`, padded with the dummy slot, so the six literal elements are
`1, …, 6`, the clause's three occurrences are `7, 8, 9`, and its fresh element
is `10`. Each occurrence is linked to the *complement* of the literal it
reads. -/
example : btwSystemCode.eval [[(0, true), (1, false), (0, false)]] =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [(1, (0, 2)), (3, (0, 4)), (5, (0, 6)),
        (7, (0, 4)), (8, (0, 1)), (9, (0, 3)),
        (7, (0, 10)), (8, (10, 9))]) := by rfl

/-- A clause of the wrong width contributes the degenerate triple `(0, 0, 0)`,
which no arrangement satisfies; its missing occurrence slots read the dummy
slot's positive literal, and nothing depends on that reading. -/
example : btwSystemCode.eval [[(0, true)]] =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0],
      [(1, (0, 2)), (3, (0, 4)),
        (5, (0, 2)), (6, (0, 4)), (7, (0, 4)),
        (5, (0, 8)), (6, (8, 7)), (0, (0, 0))]) := by rfl

/-- The empty formula still has the dummy slot's pair, and nothing else. -/
example : btwSystemCode.eval [] = ([0, 0, 0], [(1, (0, 2))]) := by rfl

end Cert
end Hardness

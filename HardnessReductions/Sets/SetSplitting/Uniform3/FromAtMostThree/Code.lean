import HardnessReductions.Sets.Encoding

/-!
# Padding SET SPLITTING to 3-sets as a certified program

The size that matters is the cardinality of the *decoded* set. A raw list
can repeat positions and can mention positions outside the original ground
set. Drop those positions and keep the last occurrence of each remaining
position before deciding which block to emit.

The first three positions are fresh and form the anchor. A pair is extended
once by each anchor position, and a triple passes through with its positions
shifted by three. Any other size sends the whole instance to the triples of
a five-element set, a fixed no-instance. In particular, the program does
not truncate a large set to an arbitrary triple.
-/

namespace Hardness
namespace Cert

namespace SplitThreeCode

/-! ### Normalization -/

/-- The distinct positions named by a raw row, in last-occurrence order. -/
def row (n : ℕ) (r : List ℕ) : List ℕ :=
  (r.filter fun i ↦ decide (i < n)).dedup

/-- The corresponding set of positions in the shared decoder. -/
def decodedRow (n : ℕ) (r : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (i : ℕ) ∈ r

theorem mem_row {n i : ℕ} {r : List ℕ} :
    i ∈ row n r ↔ i ∈ r ∧ i < n := by
  simp [row]

theorem length_row (n : ℕ) (r : List ℕ) :
    (row n r).length = (decodedRow n r).card := by
  have he : (row n r).toFinset = (decodedRow n r).image Fin.val := by
    ext i
    rw [List.mem_toFinset, mem_row, Finset.mem_image]
    constructor
    · rintro ⟨hi, hin⟩
      exact ⟨⟨i, hin⟩, (mem_univ_filter_mem_list r _).mpr hi, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(mem_univ_filter_mem_list r _).mp hu, u.isLt⟩
  have hnd : (row n r).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup hnd, he,
    Finset.card_image_of_injective _ Fin.val_injective]

/-- The normalizer: discard out-of-range indices, then deduplicate. -/
def rowCode : Code (.pair .nat (.list .nat)) (.list .nat) :=
  .comp (Code.filterEnv (Code.lt .snd .fst)) (Code.dedupBy .natEq)

theorem rowCode_eval (n : ℕ) (r : List ℕ) : rowCode.eval (n, r) = row n r := by
  have h : rowCode.eval (n, r) =
      (Code.dedupBy .natEq).eval ((Code.filterEnv (Code.lt .snd .fst)).eval (n, r)) := rfl
  rw [h, dedupBy_eval (fun _ _ ↦ rfl), filterEnv_eval]
  have ht : ∀ i : ℕ, (Code.lt .snd .fst).eval (n, i) = decide (i < n) :=
    fun i ↦ natLt_eval i n
  simp only [ht, row]

/-- Normalize each row against the length of the original element list. -/
def rows (x : SetSystemTy.denote) : List (List ℕ) := x.2.1.map (row x.1.length)

def rowsCode : Code SetSystemTy (.list (.list .nat)) :=
  .comp (.pair (.comp .fst .listLen) (.comp .snd .fst)) (.listMapEnv rowCode)

theorem rowsCode_eval (x : SetSystemTy.denote) : rowsCode.eval x = rows x := by
  have h : rowsCode.eval x = x.2.1.map fun r ↦ rowCode.eval (x.1.length, r) := rfl
  rw [h]
  exact List.map_congr_left fun r _ ↦ rowCode_eval _ r

/-! ### The guard and the two outputs -/

/-- Every decoded row is either a pair or a triple. -/
def ok (x : SetSystemTy.denote) : Prop :=
  ∀ r ∈ rows x, r.length = 2 ∨ r.length = 3

instance (x : SetSystemTy.denote) : Decidable (ok x) := by
  unfold ok
  infer_instance

theorem ok_iff (x : SetSystemTy.denote) :
    ok x ↔ ∀ A ∈ (decodeSetSystem x).family, A.card = 2 ∨ A.card = 3 := by
  change ok x ↔ ∀ A ∈ x.2.1.map (decodedRow x.1.length), A.card = 2 ∨ A.card = 3
  simp only [ok, rows, List.forall_mem_map, length_row]

/-- Test one normalized row's length against a fixed constant. -/
def lenIs (k : ℕ) : Code (.list .nat) .bool :=
  .comp (.pair .listLen (.const .nat k)) .natEq

/-- Are there no rows of a forbidden size? -/
def okTest : Code (.list (.list .nat)) .bool :=
  Code.isNil (.listFilter (.comp (.comp (.pair (lenIs 2) (lenIs 3)) .boolOr) .boolNot))

theorem okTest_eval_true (x : SetSystemTy.denote) :
    okTest.eval (rows x) = true ↔ ok x := by
  rw [okTest, isNil_eval_true]
  change ((rows x).filter fun r ↦ !(decide (r.length = 2) || decide (r.length = 3))) = [] ↔ _
  simp only [List.filter_eq_nil_iff, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, ok, Bool.not_eq_false]

/-- One pair padded in three ways, or one shifted triple. -/
def block (r : List ℕ) : List (List ℕ) :=
  let s := r.map fun i ↦ 3 + i
  if r.length = 2 then [0 :: s, 1 :: s, 2 :: s] else [s]

def blockCode : Code (.list .nat) (.list (.list .nat)) :=
  .comp (.listMap (Code.add (.const .nat 3) .id))
    (.branch (lenIs 2)
      (Code.cons (Code.cons (.const .nat 0) .id)
        (Code.cons (Code.cons (.const .nat 1) .id)
          (.comp (Code.cons (.const .nat 2) .id) .listSingle)))
      .listSingle)

theorem blockCode_eval (r : List ℕ) : blockCode.eval r = block r := by
  let s := r.map fun i ↦ 3 + i
  have h : blockCode.eval r = if decide (s.length = 2) = true
      then [0 :: s, 1 :: s, 2 :: s] else [s] := rfl
  simp only [h, s, List.length_map, decide_eq_true_eq, block]

/-- The success branch: one anchor, then one block per row. -/
def good (x : SetSystemTy.denote) : SetSystemTy.denote :=
  ([0, 1, 2] ++ x.1, ([0, 1, 2] :: (rows x).flatMap block, 0))

/-- All triples on five positions. Every two-colouring has a monochromatic triple. -/
def bad : SetSystemTy.denote :=
  ([0, 1, 2, 3, 4], ([[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 2, 3], [0, 2, 4],
    [0, 3, 4], [1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]], 0))

/-- The normalized instance: original labels and normalized rows, no threshold. -/
abbrev InputTy : Ty := .pair (.list .nat) (.list (.list .nat))

def goodCode : Code InputTy SetSystemTy :=
  .pair (Code.append (.const (.list .nat) [0, 1, 2]) .fst)
    (.pair (Code.cons (.const (.list .nat) [0, 1, 2])
      (.comp .snd (.comp (.listMap blockCode) .listJoin))) (.const .nat 0))

theorem goodCode_eval (x : SetSystemTy.denote) :
    goodCode.eval (x.1, rows x) = good x := by
  have h : goodCode.eval (x.1, rows x) = ([0, 1, 2] ++ x.1,
      ([0, 1, 2] :: ((rows x).map blockCode.eval).flatten, 0)) := rfl
  rw [h, funext blockCode_eval]
  rfl

end SplitThreeCode

open SplitThreeCode in
/-- Normalize once, then either pad the pairs or emit the fixed no-instance. -/
def splitThreeCode : Code SetSystemTy SetSystemTy :=
  .comp (.pair .fst rowsCode)
    (.branch (.comp .snd okTest) goodCode (.const SetSystemTy bad))

namespace SplitThreeCode

theorem eval (x : SetSystemTy.denote) :
    splitThreeCode.eval x = if ok x then good x else bad := by
  have h : splitThreeCode.eval x = if okTest.eval (rowsCode.eval x) = true
      then goodCode.eval (x.1, rowsCode.eval x) else bad := rfl
  rw [h, rowsCode_eval, goodCode_eval]
  exact if_congr (okTest_eval_true x) rfl rfl

/-- A repeated index and an out-of-range index contribute nothing. The surviving
pair is kept in last-occurrence order, and the next row is a genuine triple. -/
example : splitThreeCode.eval ([7, 7, 7], ([[0, 1, 0, 3], [1, 0, 2]], 42)) =
    ([0, 1, 2, 7, 7, 7], ([[0, 1, 2], [0, 4, 3], [1, 4, 3], [2, 4, 3], [4, 3, 5]], 0)) :=
  rfl

/-- A raw three-entry row can name a singleton. -/
example : splitThreeCode.eval ([2], ([[0, 1, 0]], 0)) = bad := rfl

/-- A four-element set is rejected, not shortened. -/
example : splitThreeCode.eval ([0, 0, 0, 0], ([[0, 1, 2, 3]], 0)) = bad := rfl

/-- An empty family succeeds, leaving only the anchor. -/
example : splitThreeCode.eval ([], ([], 0)) = ([0, 1, 2], ([[0, 1, 2]], 0)) := rfl

end SplitThreeCode

end Cert
end Hardness

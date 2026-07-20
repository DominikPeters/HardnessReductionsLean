import HardnessReductions.Logic.Sat.Encoding
import HardnessReductions.Logic.Slots

/-!
# The slot table as a program

The certificate side of `Logic/Slots.lean`. Every reduction that reads its input
through slots reads it through the *same* table, built once here: one entry per
slot, holding the clause index, the position, whether the slot reads a literal
at all, and — if it does — the literal's label and polarity.

`slotData_eval` is the whole point. It says the table the program builds is the
mathematical layer's `allSlots` list, entry for entry, so a client's adequacy
proof never reasons about clause indexing again: it matches its own family
against a `map` over `allSlots` and is done.

## Why the found bit

A slot of an empty clause reads nothing, and the table has to say so rather than
quietly reporting label `0`: a construction grouping slots by variable would
otherwise put every such slot in the group of label `0` and build components the
mathematical layer does not have. The bit costs one comparison and removes the
whole question.

Reading the literal is `listNth`, which returns a one-or-zero element list, and
the scalar fields are recovered from it with `listSum` — the language has no
`head`, but a singleton list of numbers is its own sum, and an empty one sums to
the `0` that a slot reading nothing is entitled to.

## The width guard

`widthsOkTest` decides `WidthsOk`, the widths the slot technique covers. It
lives here because every client needs it for the same reason and in the same
place — guarding the threshold, the one number a slot construction must not
compute honestly on junk.
-/

namespace Hardness
namespace Cert

/-! ## The table -/

/-- A slot entry: `((clause index, position), (reads a literal, (label, polarity
bit)))`. -/
abbrev SlotTy : Ty := .pair (.pair .nat .nat) (.pair .bool (.pair .nat .nat))

/-- The clause index of an entry. -/
def eClause : Code SlotTy .nat := .comp .fst .fst

/-- The position of an entry. -/
def ePos : Code SlotTy .nat := .comp .fst .snd

/-- Whether the entry's slot reads a literal. -/
def eFound : Code SlotTy .bool := .comp .snd .fst

/-- The label the entry's slot reads. -/
def eVar : Code SlotTy .nat := .comp .snd (.comp .snd .fst)

/-- The polarity bit the entry's slot reads. -/
def ePolBit : Code SlotTy .nat := .comp .snd (.comp .snd .snd)

/-- The slot number of an entry: `w * i + t`. -/
def eNum (w : ℕ) : Code SlotTy .nat := Code.add (Code.mul (.const .nat w) eClause) ePos

/-- The position of clause `c` that slot `t` reads: its own, or zero when the
clause is shorter. -/
def readPos (t : ℕ) : Code (.pair ClauseTy .nat) .nat :=
  .branch (Code.lt (.const .nat t) (.comp .fst .listLen)) (.const .nat t) (.const .nat 0)

/-- The one-or-zero element list of literals slot `t` of the clause reads. -/
def readLit (t : ℕ) : Code (.pair ClauseTy .nat) (.list LitTy) :=
  .comp (.pair .fst (readPos t)) Code.listNth

/-- Whether slot `t` of the clause reads a literal at all. -/
def readFound (t : ℕ) : Code (.pair ClauseTy .nat) .bool :=
  .comp (.pair (.const .nat 1) (.comp (readLit t) .listLen)) .natLe

/-- A literal's polarity as a bit. -/
def polBit : Code LitTy .nat := .branch .snd (.const .nat 1) (.const .nat 0)

/-- The entry for slot `t` of an enumerated clause `(c, i)`. -/
def slotEntry (t : ℕ) : Code (.pair ClauseTy .nat) SlotTy :=
  .pair (.pair .snd (.const .nat t))
    (.pair (readFound t)
      (.pair (.comp (.comp (readLit t) (.listMap .fst)) .listSum)
        (.branch (readFound t)
          (.comp (.comp (readLit t) (.listMap polBit)) .listSum)
          (.const .nat 1))))

/-- The entries for a list of positions, consed together. The chain is built at
*construction* time from a metalevel list, so the program stays straight-line —
`w` is a fixed arity like the literal `3` it replaces, never a number the
program iterates over. -/
def slotChain (ts : List ℕ) : Code (.pair ClauseTy .nat) (.list SlotTy) :=
  ts.foldr (fun t acc ↦ Code.cons (slotEntry t) acc) (.const (.list SlotTy) [])

/-- The `w` entries of one enumerated clause. -/
def slotBlock (w : ℕ) : Code (.pair ClauseTy .nat) (.list SlotTy) :=
  slotChain (List.range w)

/-- The slot table: `w` entries per clause, clause by clause. -/
def slotData (w : ℕ) : Code SatTy (.list SlotTy) :=
  .comp .listEnum (.comp (.listMap (slotBlock w)) .listJoin)

/-! ## The width guard -/

/-- Is this clause of a width the construction is built for? -/
def widthBad (w : ℕ) : Code ClauseTy .bool :=
  .comp (.comp (.pair (.comp (.pair (.const .nat 1) .listLen) .natLe)
    (.comp (.pair .listLen (.const .nat w)) .natLe)) .boolAnd) .boolNot

/-- Are all the widths as the construction needs them? -/
def widthsOkTest (w : ℕ) : Code SatTy .bool :=
  .comp (.comp (.listFilter (widthBad w)) .listLen) (.comp (.pair .id (.const .nat 0)) .natEq)

/-! ## The table is the slot list -/

/-- The entry the program's slot table holds for a slot. -/
def entryOf (x : SatTy.denote) {w : ℕ} (s : Slot (decodeCNF x) w) : SlotTy.denote :=
  ((s.1.1, s.2.1),
    ((slotLit? (decodeCNF x) s).isSome,
      (((slotLit? (decodeCNF x) s).map Literal.var).getD 0,
        if slotPol (decodeCNF x) s then 1 else 0)))

/-- The slot table, entry by entry: reading a clause at a slot's position is the
mathematical layer's `slotLit?`, both branches — the literal when the clause is
that long, nothing when it is empty. -/
theorem slotEntry_eval (x : SatTy.denote) {k : ℕ} (hk : k < (decodeCNF x).length)
    {w t : ℕ} (ht : t < w) (hkx : k < x.length) :
    (slotEntry t).eval (x[k]'hkx, k) = entryOf x ((⟨k, hk⟩, ⟨t, ht⟩) : Slot (decodeCNF x) w) := by
  set s : Slot (decodeCNF x) w := (⟨k, hk⟩, ⟨t, ht⟩) with hs
  have hclause : (decodeCNF x)[k]'hk = (x[k]'hkx).map litOf := getElem_decodeCNF x k hk
  have hlen : ((decodeCNF x)[k]'hk).length = (x[k]'hkx).length := by
    rw [hclause, List.length_map]
  have hpos : slotPos (decodeCNF x) s = (readPos t).eval (x[k]'hkx, k) := by
    have hr : (readPos t).eval (x[k]'hkx, k)
        = if t < (x[k]'hkx).length then t else 0 := by
      have h : (readPos t).eval (x[k]'hkx, k)
          = if Code.natLt.eval (t, (x[k]'hkx).length) = true then t else 0 := rfl
      rw [h, natLt_eval]
      by_cases hc : t < (x[k]'hkx).length
      · rw [if_pos (decide_eq_true hc), if_pos hc]
      · rw [if_neg (by simp [hc]), if_neg hc]
    rw [hr, slotPos, hlen]
  have hlit : slotLit? (decodeCNF x) s
      = ((x[k]'hkx)[slotPos (decodeCNF x) s]?).map litOf := by
    rw [slotLit?, hclause, List.getElem?_map]
  by_cases hin : slotPos (decodeCNF x) s < (x[k]'hkx).length
  · have hread : (readLit t).eval (x[k]'hkx, k) = [(x[k]'hkx)[slotPos (decodeCNF x) s]'hin] := by
      have h : (readLit t).eval (x[k]'hkx, k)
          = Code.listNth.eval (x[k]'hkx, (readPos t).eval (x[k]'hkx, k)) := rfl
      rw [h, ← hpos, listNth_eval hin]
    have hsome : slotLit? (decodeCNF x) s
        = some (litOf ((x[k]'hkx)[slotPos (decodeCNF x) s]'hin)) := by
      rw [hlit, List.getElem?_eq_getElem hin]
      rfl
    have hfound : (readFound t).eval (x[k]'hkx, k) = true := by
      have h : (readFound t).eval (x[k]'hkx, k)
          = decide (1 ≤ ((readLit t).eval (x[k]'hkx, k)).length) := rfl
      rw [h, hread]
      simp
    have h : (slotEntry t).eval (x[k]'hkx, k) =
        ((k, t), ((readFound t).eval (x[k]'hkx, k),
          (((readLit t).eval (x[k]'hkx, k)).map Prod.fst).sum,
          if (readFound t).eval (x[k]'hkx, k) = true
          then (((readLit t).eval (x[k]'hkx, k)).map (fun p ↦ polBit.eval p)).sum
          else 1)) := rfl
    rw [h, hread, hfound]
    unfold entryOf
    rw [hsome]
    have hpol : polBit.eval ((x[k]'hkx)[slotPos (decodeCNF x) s]'hin)
        = if ((x[k]'hkx)[slotPos (decodeCNF x) s]'hin).2 then 1 else 0 := rfl
    simp only [slotPol, hsome, Option.map_some, Option.getD_some, Option.isSome_some,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpol, if_true]
    rfl
  · have hle : (x[k]'hkx).length ≤ slotPos (decodeCNF x) s := by omega
    have hread : (readLit t).eval (x[k]'hkx, k) = [] := by
      have h : (readLit t).eval (x[k]'hkx, k)
          = Code.listNth.eval (x[k]'hkx, (readPos t).eval (x[k]'hkx, k)) := rfl
      rw [h, ← hpos, listNth_eval_of_le hle]
    have hnone : slotLit? (decodeCNF x) s = none := by
      rw [hlit, List.getElem?_eq_none_iff.mpr hle]
      rfl
    have hfound : (readFound t).eval (x[k]'hkx, k) = false := by
      have h : (readFound t).eval (x[k]'hkx, k)
          = decide (1 ≤ ((readLit t).eval (x[k]'hkx, k)).length) := rfl
      rw [h, hread]
      simp
    have h : (slotEntry t).eval (x[k]'hkx, k) =
        ((k, t), ((readFound t).eval (x[k]'hkx, k),
          (((readLit t).eval (x[k]'hkx, k)).map Prod.fst).sum,
          if (readFound t).eval (x[k]'hkx, k) = true
          then (((readLit t).eval (x[k]'hkx, k)).map (fun p ↦ polBit.eval p)).sum
          else 1)) := rfl
    rw [h, hread, hfound]
    unfold entryOf
    simp only [List.map_nil, List.sum_nil, Bool.false_eq_true, ↓reduceIte, hnone,
      Option.isSome_none, Option.map_none, Option.getD_none, slotPol, Prod.mk.injEq, and_true]
    exact ⟨rfl, rfl⟩

/-- The consed chain evaluates to the list of its entries — the induction that
replaces the width-three cons chain's `rfl`. -/
theorem slotChain_eval (ts : List ℕ) (q : (Ty.pair ClauseTy .nat).denote) :
    (slotChain ts).eval q = ts.map fun t ↦ (slotEntry t).eval q := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [slotChain, List.foldr_cons, List.map_cons, ← ih]; rfl

/-- **The slot table is the slot list**, entry by entry. -/
theorem slotData_eval (w : ℕ) (x : SatTy.denote) :
    (slotData w).eval x = (allSlots (decodeCNF x) w).map (entryOf x) := by
  have hL : (slotData w).eval x = (x.zipIdx.map fun q ↦ (slotBlock w).eval q).flatten := rfl
  have hR : (allSlots (decodeCNF x) w).map (entryOf x)
      = ((List.finRange (decodeCNF x).length).map fun i ↦
          (List.finRange w).map fun t ↦ entryOf x (i, t)).flatten := by
    rw [allSlots, List.flatMap_def, List.map_flatten, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun i _ ↦ ?_)
    rw [Function.comp_apply, List.map_map]
    rfl
  rw [hL, hR]
  refine congrArg List.flatten (List.ext_getElem (by simp [length_decodeCNF]) fun k hk1 hk2 ↦ ?_)
  have hkx : k < x.length := by simpa using hk1
  have hk : k < (decodeCNF x).length := by rw [length_decodeCNF]; exact hkx
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_finRange]
  have hblock : (slotBlock w).eval (x[k]'hkx, 0 + k)
      = (List.range w).map fun t ↦ (slotEntry t).eval (x[k]'hkx, k) := by
    rw [Nat.zero_add, slotBlock, slotChain_eval]
  rw [hblock]
  refine List.ext_getElem (by simp) fun t ht1 ht2 ↦ ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_finRange]
  exact slotEntry_eval x hk (by simpa using ht2) hkx

theorem widthsOkTest_eval (w : ℕ) (x : SatTy.denote) :
    (widthsOkTest w).eval x = true ↔ WidthsOk (decodeCNF x) w := by
  have h : (widthsOkTest w).eval x
      = decide ((x.filter fun c ↦ (widthBad w).eval c).length = 0) := rfl
  rw [h, decide_eq_true_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  rw [WidthsOk, decodeSat_lengths_iff (P := fun n ↦ 1 ≤ n ∧ n ≤ w)]
  refine forall_congr' fun c ↦ forall_congr' fun _ ↦ ?_
  have hbad : (widthBad w).eval c = !(decide (1 ≤ c.length) && decide (c.length ≤ w)) := rfl
  rw [hbad]
  constructor
  · intro h
    have h' : (decide (1 ≤ c.length) && decide (c.length ≤ w)) = true := by
      cases hc : (decide (1 ≤ c.length) && decide (c.length ≤ w))
      · exact absurd (by rw [hc]; rfl) h
      · rfl
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h'
    exact h'
  · rintro ⟨h1, h2⟩
    rw [decide_eq_true h1, decide_eq_true h2]
    simp

/-! ## Reading one slot

The two steps inside `slotEntry_eval` that a client building something other
than a table needs on their own: the program's position agrees with `slotPos`,
and the clause read at that position is the mathematical layer's `slotLit?`.
Together they let a client evaluate `Code.listNth` against the clause and land
directly on `slotLit?`, in both of its branches at once. -/

/-- The program reads the position `slotPos` prescribes. -/
theorem readPos_eval (x : SatTy.denote) {k : ℕ} (hk : k < (decodeCNF x).length)
    {w t : ℕ} (ht : t < w) (hkx : k < x.length) :
    (readPos t).eval (x[k]'hkx, k)
      = slotPos (decodeCNF x)
          (((⟨k, hk⟩ : Fin (decodeCNF x).length), ⟨t, ht⟩) : Slot (decodeCNF x) w) := by
  have hlen : ((decodeCNF x)[k]'hk).length = (x[k]'hkx).length := by
    rw [getElem_decodeCNF x k hk, List.length_map]
  have h : (readPos t).eval (x[k]'hkx, k)
      = if Code.natLt.eval (t, (x[k]'hkx).length) = true then t else 0 := rfl
  rw [h, natLt_eval, slotPos, hlen]
  by_cases hc : t < (x[k]'hkx).length
  · rw [if_pos (decide_eq_true hc), if_pos hc]
  · rw [if_neg (by simp [hc]), if_neg hc]

/-- The literal a slot reads is the concrete clause read at that position. -/
theorem slotLit?_eq_getElem? (x : SatTy.denote) {k : ℕ} (hk : k < (decodeCNF x).length)
    {w t : ℕ} (ht : t < w) (hkx : k < x.length) :
    slotLit? (decodeCNF x) ((⟨k, hk⟩, ⟨t, ht⟩) : Slot (decodeCNF x) w)
      = ((x[k]'hkx)[slotPos (decodeCNF x)
          ((⟨k, hk⟩, ⟨t, ht⟩) : Slot (decodeCNF x) w)]?).map litOf := by
  rw [slotLit?, getElem_decodeCNF x k hk, List.getElem?_map]

end Cert
end Hardness

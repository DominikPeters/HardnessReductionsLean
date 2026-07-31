import HardnessReductions.Numbers.Partition3
import HardnessReductions.Numbers.Partition4

/-!
# 4-PARTITION → 3-PARTITION

Garey–Johnson's Theorem 4.4, the second half of the strong-hardness chain:
4-PARTITION *inside the window* — every size strictly between `B/5` and `B/3`,
sizes totalling `m·B` — reduces to 3-PARTITION, again inside a window.

## The construction

Over an index type `α` carrying the numbers `s`, the constructed instance has
three kinds of element:

* a **regular** element per index `a`, of size `20B + 4·s a + 1`;
* two **pairing** elements per ordered pair `p` of distinct indices, of sizes
  `24B + 2 − 4·v` and `20B + 4·v + 2` where `v = s p.1 + s p.2` — a *matched
  pair*, since the two sizes total `44B + 4`;
* `F` **filler** elements of size `20B`,

with bound `B' = 64B + 4`. The residues `1`, `2`, `0` of the three kinds
against `B' ≡ 0 (mod 4)` force every part to hold either two regular elements
and one pairing element, or two pairing elements and one filler.

## The backward direction, counted rather than exchanged

Garey–Johnson recover the 4-partition by repeatedly *exchanging* equal-sized
pairing elements until every filler part holds a matched pair. Here the same
conclusion comes from a count. Give each pairing element the value

`β(u) = v`,  `β(ū) = B − v`,

so that a matched pair has `β`-sum `B`. Then: a part with two pairing elements
has `β`-sum `B` (all three ways two pairing sizes can total `44B + 4` say so),
and a part with two regular elements `a`, `b` carries a pairing element with
`β = s a + s b`. Since the whole pool splits into matched pairs, the pairing
elements *not* used by regular parts still have `β`-multiplicities symmetric
under `v ↦ B − v`, so `exists_pairs_of_card_symm` (`Numbers/Defs.lean`) pairs
the regular parts up; each such pair of parts has four regular elements of
total size `B`, and those are the 4-partition's parts.
-/

namespace Hardness

section Construction

variable {α : Type} {F : ℕ}

/-- An ordered pair of distinct indices: the pool the pairing elements are
indexed by. Ordered, because the construction never needs `p` and its reverse
to be the same object — it needs only that each pool entry carries *two*
elements of complementary size. -/
abbrev TpPair (α : Type) : Type := {p : α × α // p.1 ≠ p.2}

/-- The tagged elements of the constructed 3-PARTITION instance: one
*regular* element per index, two *pairing* elements per pool entry, and `F`
*filler* elements. A tagged tuple of input objects throughout, in the
library's naming discipline — no counters. -/
abbrev TpElt (α : Type) (F : ℕ) : Type := α ⊕ (TpPair α × Bool) ⊕ Fin F

/-- The combined size of a pool entry's two numbers. -/
def pairVal (s : α → ℕ) (p : TpPair α) : ℕ := s p.val.1 + s p.val.2

/-- The sizes of the constructed elements. The two pairing elements of a pool
entry are *matched*: their sizes total `44B + 4`, which is `B'` minus a
filler. -/
def tpSize (s : α → ℕ) (B : ℕ) : TpElt α F → ℕ
  | .inl a => 20 * B + 4 * s a + 1
  | .inr (.inl (p, false)) => 24 * B + 2 - 4 * pairVal s p
  | .inr (.inl (p, true)) => 20 * B + 4 * pairVal s p + 2
  | .inr (.inr _) => 20 * B

/-- The constructed bound. -/
def tpBound (B : ℕ) : ℕ := 64 * B + 4

/-- The complementary value of a pairing element: `v` for the first of a
matched pair, `B − v` for the second, so that a matched pair has value sum
`B`. Regular and filler elements are given `0`; the value is only ever read
on pairing elements. -/
def tpBeta (s : α → ℕ) (B : ℕ) : TpElt α F → ℕ
  | .inr (.inl (p, false)) => pairVal s p
  | .inr (.inl (p, true)) => B - pairVal s p
  | _ => 0

@[simp] theorem tpSize_reg (s : α → ℕ) (B : ℕ) (a : α) :
    tpSize (F := F) s B (.inl a) = 20 * B + 4 * s a + 1 := rfl

@[simp] theorem tpSize_pair_false (s : α → ℕ) (B : ℕ) (p : TpPair α) :
    tpSize (F := F) s B (.inr (.inl (p, false)))
      = 24 * B + 2 - 4 * pairVal s p := rfl

@[simp] theorem tpSize_pair_true (s : α → ℕ) (B : ℕ) (p : TpPair α) :
    tpSize (F := F) s B (.inr (.inl (p, true)))
      = 20 * B + 4 * pairVal s p + 2 := rfl

@[simp] theorem tpSize_filler (s : α → ℕ) (B : ℕ) (k : Fin F) :
    tpSize s B (.inr (.inr k)) = 20 * B := rfl

@[simp] theorem tpBeta_pair_false (s : α → ℕ) (B : ℕ) (p : TpPair α) :
    tpBeta (F := F) s B (.inr (.inl (p, false))) = pairVal s p := rfl

@[simp] theorem tpBeta_pair_true (s : α → ℕ) (B : ℕ) (p : TpPair α) :
    tpBeta (F := F) s B (.inr (.inl (p, true))) = B - pairVal s p := rfl

/-- Every pool value is well inside the bound — the fact that keeps all the
truncated subtractions above honest. -/
theorem pairVal_lt (s : α → ℕ) {B : ℕ} (hs : ∀ a, 3 * s a < B) (p : TpPair α) :
    3 * pairVal s p < 2 * B := by
  have h1 := hs p.val.1
  have h2 := hs p.val.2
  unfold pairVal
  omega

/-- The sizes of a matched pair total `B' − 20B`: a matched pair plus a
filler is a part. -/
theorem tpSize_matched (s : α → ℕ) {B : ℕ} (hs : ∀ a, 3 * s a < B)
    (p : TpPair α) :
    tpSize (F := F) s B (.inr (.inl (p, false)))
        + tpSize (F := F) s B (.inr (.inl (p, true)))
      = 44 * B + 4 := by
  have h := pairVal_lt s hs p
  simp only [tpSize_pair_false, tpSize_pair_true]
  omega

/-! ## Residues, and what a part can look like -/

/-- A regular element's size is `1` mod `4`. -/
theorem tpSize_reg_mod (s : α → ℕ) (B : ℕ) (a : α) :
    tpSize (F := F) s B (.inl a) % 4 = 1 := by
  simp only [tpSize_reg]; omega

/-- A pairing element's size is `2` mod `4` — for either member of a matched
pair, which is what makes the classification blind to the two types. -/
theorem tpSize_pair_mod (s : α → ℕ) {B : ℕ} (hs : ∀ a, 3 * s a < B)
    (q : TpPair α × Bool) :
    tpSize (F := F) s B (.inr (.inl q)) % 4 = 2 := by
  obtain ⟨p, b⟩ := q
  have h := pairVal_lt s hs p
  cases b <;> simp only [tpSize_pair_false, tpSize_pair_true] <;> omega

/-- A filler's size is `0` mod `4`. -/
theorem tpSize_filler_mod (s : α → ℕ) (B : ℕ) (k : Fin F) :
    tpSize s B (.inr (.inr k)) % 4 = 0 := by
  simp only [tpSize_filler]; omega

/-- Reading a part's `β`-arithmetic off its size arithmetic: two pairing
elements whose sizes total `44B + 4` — a part's worth, minus a filler — have
complementary values, however the two are typed. -/
theorem tpBeta_add_tpBeta (s : α → ℕ) {B : ℕ} (hs : ∀ a, 3 * s a < B)
    (q q' : TpPair α × Bool)
    (h : tpSize (F := F) s B (.inr (.inl q)) + tpSize (F := F) s B (.inr (.inl q'))
      = 44 * B + 4) :
    tpBeta (F := F) s B (.inr (.inl q)) + tpBeta (F := F) s B (.inr (.inl q'))
      = B := by
  obtain ⟨p, b⟩ := q
  obtain ⟨p', b'⟩ := q'
  have hp := pairVal_lt s hs p
  have hp' := pairVal_lt s hs p'
  cases b <;> cases b' <;>
    simp only [tpSize_pair_false, tpSize_pair_true, tpBeta_pair_false,
      tpBeta_pair_true] at h ⊢ <;> omega

/-- And the same for the pairing element of a part with two regular elements:
its size pins its value to the two numbers' total. -/
theorem tpBeta_eq_of_tpSize (s : α → ℕ) {B : ℕ} (hs : ∀ a, 3 * s a < B)
    (q : TpPair α × Bool) {d : ℕ} (hd : 3 * d < 2 * B)
    (h : tpSize (F := F) s B (.inr (.inl q)) = 24 * B + 2 - 4 * d) :
    tpBeta (F := F) s B (.inr (.inl q)) = d := by
  obtain ⟨p, b⟩ := q
  have hp := pairVal_lt s hs p
  cases b <;>
    simp only [tpSize_pair_false, tpSize_pair_true, tpBeta_pair_false,
      tpBeta_pair_true] at h ⊢ <;> omega

end Construction

section Parts

variable {α : Type} [DecidableEq α] {F : ℕ}

/-- A three-element finset, read from one of its elements: the other two, and
the resulting listing. -/
theorem exists_two_of_card_three {T : Type*} [DecidableEq T] {P : Finset T}
    {x : T} (hcard : P.card = 3) (hx : x ∈ P) :
    ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ P = {x, y, z} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨b, c, hab, hac, hbc, rfl⟩
  · exact ⟨a, c, fun h ↦ hab h.symm, hbc, hac, by ext t; simp; tauto⟩
  · exact ⟨a, b, fun h ↦ hac h.symm, fun h ↦ hbc h.symm, hab,
      by ext t; simp; tauto⟩

/-- The sum over a three-element listing. -/
theorem sum_triple {T : Type*} [DecidableEq T] {x y z : T} (f : T → ℕ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∑ t ∈ ({x, y, z} : Finset T), f t = f x + f y + f z := by
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton, ← add_assoc]

/-- **What a part holding a pairing element is**: either two regular
elements — and then the pairing element's value is those two numbers'
total — or a second pairing element of complementary value together with a
filler. Everything else is excluded by the residues, except three fillers,
excluded by their total `60B ≠ B'`. -/
theorem tp_part_of_mem_pair (s : α → ℕ) {B : ℕ} (hs : ∀ a, 3 * s a < B)
    {P : Finset (TpElt α F)} (hcard : P.card = 3)
    (hsum : ∑ x ∈ P, tpSize s B x = tpBound B) {q : TpPair α × Bool}
    (hq : Sum.inr (Sum.inl q) ∈ P) :
    (∃ a b : α, a ≠ b ∧ P = {Sum.inl a, Sum.inl b, Sum.inr (Sum.inl q)} ∧
        tpBeta (F := F) s B (Sum.inr (Sum.inl q)) = s a + s b) ∨
      (∃ (q' : TpPair α × Bool) (k : Fin F),
        P = {Sum.inr (Sum.inl q), Sum.inr (Sum.inl q'), Sum.inr (Sum.inr k)} ∧
          tpBeta (F := F) s B (Sum.inr (Sum.inl q))
            + tpBeta (F := F) s B (Sum.inr (Sum.inl q')) = B) := by
  obtain ⟨y, z, hxy, hxz, hyz, rfl⟩ := exists_two_of_card_three hcard hq
  rw [sum_triple _ hxy hxz hyz, tpBound] at hsum
  have hmq := tpSize_pair_mod (F := F) s hs q
  rcases y with b | q' | k <;> rcases z with c | q'' | k'
  · -- two regular elements: the pairing element's value is their total
    have hbc : b ≠ c := fun h ↦ hyz (by rw [h])
    refine Or.inl ⟨b, c, hbc, by ext t; simp; tauto, ?_⟩
    refine tpBeta_eq_of_tpSize s hs q (by have := hs b; have := hs c; omega) ?_
    simp only [tpSize_reg] at hsum
    omega
  · exact absurd hsum (by
      have := tpSize_reg_mod (F := F) s B b
      have := tpSize_pair_mod (F := F) s hs q''
      omega)
  · exact absurd hsum (by
      have := tpSize_reg_mod (F := F) s B b
      have := tpSize_filler_mod (F := F) s B k'
      omega)
  · exact absurd hsum (by
      have := tpSize_pair_mod (F := F) s hs q'
      have := tpSize_reg_mod (F := F) s B c
      omega)
  · exact absurd hsum (by
      have := tpSize_pair_mod (F := F) s hs q'
      have := tpSize_pair_mod (F := F) s hs q''
      omega)
  · -- a matched-in-value pairing element and a filler
    refine Or.inr ⟨q', k', rfl, tpBeta_add_tpBeta s hs q q' ?_⟩
    simp only [tpSize_filler] at hsum
    omega
  · exact absurd hsum (by
      have := tpSize_filler_mod (F := F) s B k
      have := tpSize_reg_mod (F := F) s B c
      omega)
  · refine Or.inr ⟨q'', k, by ext t; simp; tauto, tpBeta_add_tpBeta s hs q q'' ?_⟩
    simp only [tpSize_filler] at hsum
    omega
  · exact absurd hsum (by
      have := tpSize_filler_mod (F := F) s B k
      have := tpSize_filler_mod (F := F) s B k'
      omega)

/-- **What a part holding a regular element is**: a second regular element and
a pairing element whose value is the two numbers' total. -/
theorem tp_part_of_mem_reg (s : α → ℕ) {B : ℕ} (hs : ∀ a, 3 * s a < B)
    {P : Finset (TpElt α F)} (hcard : P.card = 3)
    (hsum : ∑ x ∈ P, tpSize s B x = tpBound B) {a : α}
    (ha : (Sum.inl a : TpElt α F) ∈ P) :
    ∃ (b : α) (q : TpPair α × Bool), a ≠ b ∧
      P = {Sum.inl a, Sum.inl b, Sum.inr (Sum.inl q)} ∧
        tpBeta (F := F) s B (Sum.inr (Sum.inl q)) = s a + s b := by
  obtain ⟨y, z, hxy, hxz, hyz, rfl⟩ := exists_two_of_card_three hcard ha
  rw [sum_triple _ hxy hxz hyz, tpBound] at hsum
  have hma := tpSize_reg_mod (F := F) s B a
  rcases y with b | q' | k <;> rcases z with c | q'' | k'
  · exact absurd hsum (by
      have := tpSize_reg_mod (F := F) s B b
      have := tpSize_reg_mod (F := F) s B c
      omega)
  · -- a second regular element in the third slot
    refine ⟨b, q'', fun h ↦ hxy (by rw [h]), rfl, ?_⟩
    refine tpBeta_eq_of_tpSize s hs q'' (by have := hs a; have := hs b; omega) ?_
    simp only [tpSize_reg] at hsum
    omega
  · exact absurd hsum (by
      have := tpSize_reg_mod (F := F) s B b
      have := tpSize_filler_mod (F := F) s B k'
      omega)
  · refine ⟨c, q', fun h ↦ hxz (by rw [h]), by ext t; simp; tauto, ?_⟩
    refine tpBeta_eq_of_tpSize s hs q' (by have := hs a; have := hs c; omega) ?_
    simp only [tpSize_reg] at hsum
    omega
  · exact absurd hsum (by
      have := tpSize_pair_mod (F := F) s hs q'
      have := tpSize_pair_mod (F := F) s hs q''
      omega)
  · exact absurd hsum (by
      have := tpSize_pair_mod (F := F) s hs q'
      have := tpSize_filler_mod (F := F) s B k'
      omega)
  · exact absurd hsum (by
      have := tpSize_filler_mod (F := F) s B k
      have := tpSize_reg_mod (F := F) s B c
      omega)
  · exact absurd hsum (by
      have := tpSize_filler_mod (F := F) s B k
      have := tpSize_pair_mod (F := F) s hs q''
      omega)
  · exact absurd hsum (by
      have := tpSize_filler_mod (F := F) s B k
      have := tpSize_filler_mod (F := F) s B k'
      omega)

end Parts

end Hardness

import HardnessReductions.Graph.Encoding
import HardnessReductions.Networks.Encoding
import HardnessReductions.Networks.TravelingSalesman.FromHamiltonianCircuit

/-!
# The HAMILTONIAN CIRCUIT → TRAVELING SALESMAN certificate

The annex of `Networks/TravelingSalesman/FromHamiltonianCircuit.lean`, and the
library's first program that emits *weights*.

## Emitting a full matrix

The gadget's distance is defined on every pair of cities, so the program emits
every pair: the positions crossed with themselves, `n²` entries, each carrying
`1` or `2` according to a membership test against the sanitized edge list
(`memEdge`, already in `Graph/Encoding.lean`). The cartesian product is the
`listMapEnv` + `listJoin` pattern the edge gadgets already use — the outer map
carries `(positions, edges)` as its environment and the inner one `(i, edges)`
— so no new `Code` primitive is needed, and the output is quadratic in the
input, which the size model charges honestly.

Emitting the *whole* matrix is also what keeps the decoder's junk default (`0`,
`Networks/Encoding.lean`) from ever being consulted, and it lets the adequacy
proof read a distance off a single membership: the emitted value under a key is
a function of that key, so `weightOf_eq_of_mem`'s uniqueness hypothesis is
free and no ordering argument about the list is ever needed.
-/

namespace Hardness
namespace Cert

open SimpleGraph

/-! ## The program -/

/-- The distance the gadget assigns to one ordered pair, as a `ℕ`-level
function of the sanitized edge list: `1` along an edge, `2` across a
non-edge. -/
def edgeWeight (es : List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  if (i, j) ∈ es ∨ (j, i) ∈ es then 1 else 2

theorem edgeWeight_comm (es : List (ℕ × ℕ)) (i j : ℕ) :
    edgeWeight es i j = edgeWeight es j i := by
  simp only [edgeWeight]
  congr 1
  exact propext or_comm

/-- One entry of the matrix: the environment carries the row `i` and the
sanitized edges, the element is the column `j`. -/
def pairWeight : Code (.pair (.pair .nat (.list (.pair .nat .nat))) .nat)
    (.pair (.pair .nat .nat) .nat) :=
  .pair (.pair (.comp .fst .fst) .snd)
    (.branch
      (.comp
        (.pair
          (.comp (.pair (.pair (.comp .fst .fst) .snd) (.comp .fst .snd)) memEdge)
          (.comp (.pair (.pair .snd (.comp .fst .fst)) (.comp .fst .snd)) memEdge))
        .boolOr)
      (.const .nat 1) (.const .nat 2))

/-- One row of the matrix: the environment carries the position list and the
sanitized edges, the element is the row index. -/
def weightRow : Code (.pair (.pair (.list .nat) (.list (.pair .nat .nat))) .nat)
    (.list (.pair (.pair .nat .nat) .nat)) :=
  .comp (.pair (.pair .snd (.comp .fst .snd)) (.comp .fst .fst)) (.listMapEnv pairWeight)

/-- The whole distance matrix, row by row. -/
def weightsCode : Code GraphTy (.list (.pair (.pair .nat .nat) .nat)) :=
  .comp (.pair (.pair positions goodEdges) positions)
    (.comp (.listMapEnv weightRow) .listJoin)

/-- The main branch: the input's vertices as cities, the matrix, and the number
of cities as the budget. -/
def tspMain : Code GraphTy TSPTy := .pair gVertices (.pair weightsCode gNumVertices)

/-- A fixed no-instance: one city at distance `1` from itself, and no budget.
(The *empty* instance would be a yes-instance — the empty tour costs nothing.) -/
def oneCityConcrete : TSPTy.denote := ([0], ([((0, 0), 1)], 0))

/-- **The instance map.** Under three cities the gadget is not correct — two
adjacent cities tour within budget while HAMILTONIAN CIRCUIT says no — and
HAMILTONIAN CIRCUIT is uniformly false there, so that range goes to the fixed
no-instance. -/
def tspCode : Code GraphTy TSPTy :=
  .branch (.comp (.pair (.const .nat 3) gNumVertices) .natLe)
    tspMain
    (.const TSPTy oneCityConcrete)

/-- A triangle: nine entries, `1` on every pair of distinct cities and `2` on
the diagonal, budget `3`. -/
example : tspCode.eval ([0, 0, 0], ([(0, 1), (1, 2), (0, 2)], 0)) =
    ([0, 0, 0],
      ([((0, 0), 2), ((0, 1), 1), ((0, 2), 1),
        ((1, 0), 1), ((1, 1), 2), ((1, 2), 1),
        ((2, 0), 1), ((2, 1), 1), ((2, 2), 2)], 3)) := by
  rfl

/-- Two vertices: the degenerate branch. -/
example : tspCode.eval ([0, 0], ([(0, 1)], 0)) = oneCityConcrete := by rfl

/-! ## Decoding the output -/

theorem pairWeight_eval (es : List (ℕ × ℕ)) (i j : ℕ) :
    pairWeight.eval ((i, es), j) = ((i, j), edgeWeight es i j) := by
  have h : pairWeight.eval ((i, es), j) =
      ((i, j), if (memEdge.eval ((i, j), es) || memEdge.eval ((j, i), es)) = true then 1 else 2) :=
    rfl
  have hcond : (memEdge.eval ((i, j), es) || memEdge.eval ((j, i), es)) = true ↔
      ((i, j) ∈ es ∨ (j, i) ∈ es) := by
    rw [Bool.or_eq_true, memEdge_eval_true, memEdge_eval_true]
  rw [h, edgeWeight]
  congr 1
  exact if_congr hcond rfl rfl

/-- **The emitted matrix, entry by entry**: exactly one entry per ordered pair
of positions, carrying that pair's gadget distance. -/
theorem mem_weightsCode_eval (x : GraphTy.denote) (q : (ℕ × ℕ) × ℕ) :
    q ∈ weightsCode.eval x ↔
      ∃ i j, i < x.1.length ∧ j < x.1.length ∧
        q = ((i, j), edgeWeight (goodEdges.eval x) i j) := by
  have h : weightsCode.eval x =
      ((positions.eval x).map fun i ↦
        (positions.eval x).map fun j ↦ pairWeight.eval ((i, goodEdges.eval x), j)).flatten :=
    rfl
  rw [h, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hq⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact ⟨i, j, (mem_positions_eval x i).mp hi, (mem_positions_eval x j).mp hj,
      pairWeight_eval _ i j⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    refine ⟨_, List.mem_map_of_mem ((mem_positions_eval x i).mpr hi), ?_⟩
    rw [← pairWeight_eval (goodEdges.eval x) i j]
    exact List.mem_map_of_mem ((mem_positions_eval x j).mpr hj)

/-- The decoded distance of the emitted instance is the gadget's. The lookup
key is `(min, max)`, and `edgeWeight` is symmetric, so the orientation the
decoder happens to ask for does not matter. -/
theorem decodeTSP_d_tspMain (x : GraphTy.denote) (a b : Fin x.1.length) :
    (decodeTSP (tspMain.eval x)).d a b = edgeWeight (goodEdges.eval x) a.val b.val := by
  have hw : ∀ i j, i < x.1.length → j < x.1.length →
      weightOf (tspMain.eval x).2.1 (i, j) = edgeWeight (goodEdges.eval x) i j := by
    intro i j hi hj
    refine weightOf_eq_of_mem ((mem_weightsCode_eval x _).mpr ⟨i, j, hi, hj, rfl⟩) ?_
    rintro q hq hkey
    obtain ⟨i', j', -, -, rfl⟩ := (mem_weightsCode_eval x q).mp hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hkey
    rfl
  rw [decodeTSP_d]
  rcases le_total a.val b.val with hab | hab
  · rw [Nat.min_eq_left hab, Nat.max_eq_right hab]
    exact hw _ _ a.isLt b.isLt
  · rw [Nat.min_eq_right hab, Nat.max_eq_left hab]
    rw [hw _ _ b.isLt a.isLt]
    exact edgeWeight_comm _ _ _

/-- The gadget distance is the reduction's: `1` along an adjacency of the
decoded input, `2` elsewhere. -/
theorem edgeWeight_eq_ite_adj (x : GraphTy.denote) (a b : Fin x.1.length) :
    edgeWeight (goodEdges.eval x) a.val b.val =
      if (decodeGraph x).G.Adj a b then 1 else 2 := by
  rw [edgeWeight]
  congr 1
  exact propext (mem_goodEdges_or_iff x a b)

/-! ## Adequacy -/

theorem not_travelingSalesman_oneCityConcrete :
    ¬ Concrete.TRAVELING_SALESMAN oneCityConcrete := by
  rintro ⟨σ, hσ⟩
  simp [decodeTSP, oneCityConcrete, weightOf] at hσ

theorem tspMain_correct (x : GraphTy.denote) (h3 : 3 ≤ x.1.length) :
    Concrete.TRAVELING_SALESMAN (tspMain.eval x) ↔ Concrete.HAMILTONIAN_CIRCUIT x := by
  have hd : ∀ a b : (decodeTSP (tspMain.eval x)).V,
      (decodeTSP (tspMain.eval x)).d a b =
        (tspInstance (decodeGraph x).forgetThreshold).d (Equiv.refl _ a) (Equiv.refl _ b) := by
    intro a b
    rw [decodeTSP_d_tspMain x a b]
    exact edgeWeight_eq_ite_adj x a b
  have hB : (decodeTSP (tspMain.eval x)).B =
      (tspInstance (decodeGraph x).forgetThreshold).B := (Fintype.card_fin _).symm
  refine Iff.trans (travelingSalesman_iff_of_equiv (x := decodeTSP (tspMain.eval x))
    (y := tspInstance (decodeGraph x).forgetThreshold) (Equiv.refl _) hd hB) ?_
  refine travelingSalesman_tspInstance_iff _ ?_
  change 3 ≤ Fintype.card (Fin x.1.length)
  rw [Fintype.card_fin]
  exact h3

theorem tspCode_eval_main {x : GraphTy.denote} (h : 3 ≤ x.1.length) :
    tspCode.eval x = tspMain.eval x := by
  rw [show tspCode.eval x =
    if (decide (3 ≤ x.1.length) = true) then tspMain.eval x else oneCityConcrete from rfl,
    if_pos (by simpa using h)]

theorem tspCode_eval_oneCity {x : GraphTy.denote} (h : ¬ 3 ≤ x.1.length) :
    tspCode.eval x = oneCityConcrete := by
  rw [show tspCode.eval x =
    if (decide (3 ≤ x.1.length) = true) then tspMain.eval x else oneCityConcrete from rfl,
    if_neg (by simpa using h)]

/-- **HAMILTONIAN CIRCUIT reduces to TRAVELING SALESMAN, certifiedly.** The
library's first weighted certificate: the program emits the full distance
matrix, and the adequacy proof reads one entry of it per pair of cities. -/
def hamiltonianCircuitToTravelingSalesmanCertified :
    CertifiedReduction Concrete.HAMILTONIAN_CIRCUIT Concrete.TRAVELING_SALESMAN where
  code := tspCode
  correct x := by
    by_cases h : 3 ≤ x.1.length
    · rw [tspCode_eval_main h]
      exact (tspMain_correct x h).symm
    · rw [tspCode_eval_oneCity h]
      refine iff_of_false (fun hc ↦ ?_) not_travelingSalesman_oneCityConcrete
      have hlt : Fintype.card (decodeGraph x).forgetThreshold.V < 3 := by
        change Fintype.card (Fin x.1.length) < 3
        rw [Fintype.card_fin]
        omega
      exact not_hamiltonianCircuit_of_card_lt_three hlt hc

end Cert
end Hardness

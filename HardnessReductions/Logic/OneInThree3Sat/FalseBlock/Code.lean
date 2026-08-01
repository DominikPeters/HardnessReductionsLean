import HardnessReductions.Logic.Sat.Encoding

/-!
# The forcing block, on concrete instances

The three clauses of `falseBlock` do not read the input, so on the concrete
side they are a *constant*: what has to be fixed once is only the four labels
they are emitted on, and every certificate that names its tags must keep them
free. The labels are the four smallest odd numbers, `1, 3, 5, 7`, with `1` the
variable held false — original variables being doubled, no odd label can
collide with one, and a gadget's own tags start above `7`.
-/

namespace Hardness
namespace Cert

/-- The label of the forcing block's variable with tag `u`: `1, 3, 5, 7`, of
which `1` is the variable held false. -/
def globalLabel (u : ℕ) : ℕ := 2 * u + 1

/-- The forcing block, as a constant: `ONE(s, p, q)`, `ONE(s, p, r)`,
`ONE(p, q, r)` on the four block labels. -/
def blockConst : SatTy.denote :=
  [[(globalLabel 0, true), (globalLabel 1, true), (globalLabel 2, true)],
    [(globalLabel 0, true), (globalLabel 1, true), (globalLabel 3, true)],
    [(globalLabel 1, true), (globalLabel 2, true), (globalLabel 3, true)]]

end Cert
end Hardness

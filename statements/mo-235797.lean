import Mathlib

namespace OMA.S_mo_235797

/-- Source: https://mathoverflow.net/questions/235797
For the triangle with vertices `s`, `t`, `u`, label its edges `st = 0`,
`su = 1`, `tu = 2`. Every two-edge subset is a spanning tree. Every
one-edge subset is a two-component spanning forest, and it separates `s`
from `t` exactly when the chosen edge is not `st`. The finite enumeration
below counts these edge subsets: tau = 3 and f = 2. Thus the question's
upper bound f ≤ (3-1) tau is strict for this example. The graph-theoretic
identifications just described are not separately formalized. -/
theorem main :
    ((Finset.univ.powerset.filter (fun E : Finset (Fin 3) => E.card = 2)).card = 3) ∧
    ((Finset.univ.powerset.filter (fun E : Finset (Fin 3) => E.card = 1 ∧ (0 : Fin 3) ∉ E)).card = 2) ∧
    2 < (3 - 1) * 3 := by
  sorry

end OMA.S_mo_235797
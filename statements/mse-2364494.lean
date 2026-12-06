import Mathlib

/-!
# The dihedral group of order 24 is not isomorphic to S₄

The question: prove that the dihedral group `D₂₄` (Dummit–Foote notation: order 24) is not isomorphic to `S₄`. In Mathlib this group is `DihedralGroup 12`. The rotation `r` has order 12, so `r⁴ ≠ 1` and `r⁶ ≠ 1`, while every element of `S₄` has order 1, 2, 3 or 4 and so satisfies `σ⁴ = 1` or `σ⁶ = 1`.

Source: https://math.stackexchange.com/questions/2364494
-/

namespace OMA.S_mse_2364494

theorem main : IsEmpty (DihedralGroup 12 ≃* Equiv.Perm (Fin 4)) := by
  sorry

end OMA.S_mse_2364494

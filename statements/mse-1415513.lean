import Mathlib

/-!
# (6, 9), (7, 8) are independent over ℤ/2 and dependent over ℤ/3

The question asks to prove that `{v = (6, 9), w = (7, 8)} ⊆ ℤ_p × ℤ_p` is linearly independent when `p = 2` and linearly dependent when `p = 3`.
Formalized with vectors in `Fin 2 → ZMod p`.

Source: https://math.stackexchange.com/questions/1415513
-/

namespace OMA.S_mse_1415513

theorem main : LinearIndependent (ZMod 2) ![(![6, 9] : Fin 2 → ZMod 2), ![7, 8]] ∧ ¬ LinearIndependent (ZMod 3) ![(![6, 9] : Fin 2 → ZMod 3), ![7, 8]] := by
  sorry

end OMA.S_mse_1415513

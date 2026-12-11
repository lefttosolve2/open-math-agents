import Mathlib

/-!
# x² + 1 has a root in Z/5, so it is reducible

The question asks for a proof that `x² + 1` is reducible over `ℤ₅`.
Formalized here: there is an element `a` of `ZMod 5` with `a² + 1 = 0`.

Source: https://math.stackexchange.com/questions/2338701
-/

namespace OMA.S_mse_2338701

theorem main : ∃ a : ZMod 5, a ^ 2 + 1 = 0 := by
  sorry

end OMA.S_mse_2338701

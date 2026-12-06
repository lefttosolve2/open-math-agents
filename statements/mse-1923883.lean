import Mathlib

/-!
# x² + 1 is irreducible over ℤ₃ and reducible over ℤ₅

The question: show that `x² + 1` is irreducible over `ℤ₃` and reducible over `ℤ₅`. Over `ZMod 3` it has degree `2` and no root (`0, 1, 2` give `1, 2, 2`), so it is irreducible. Over `ZMod 5` it has the root `2`, and an irreducible polynomial with a root has degree `1`.

Source: https://math.stackexchange.com/questions/1923883
-/

namespace OMA.S_mse_1923883

theorem main : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) ∧ ¬ Irreducible (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 5)) := by
  sorry

end OMA.S_mse_1923883

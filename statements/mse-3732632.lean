import Mathlib

/-!
# x^x >= x for every x > 0

The question asks to prove `x^x ≥ x` for all `x > 0` (without taking logarithms).
Formalized here with the real power `x ^ x` (`Real.rpow`).

Source: https://math.stackexchange.com/questions/3732632
-/

namespace OMA.S_mse_3732632

theorem main : ∀ x : ℝ, 0 < x → x ≤ x ^ x := by
  sorry

end OMA.S_mse_3732632

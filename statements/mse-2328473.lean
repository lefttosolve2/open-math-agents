import Mathlib

/-!
# Cubic p with p(i) = 1/(1+i) for i = 1..4 has p(5) = 2/15

The question asks to find `p(5)` for a cubic `p` with `p(i) = 1/(1+i)` for `i = 1, 2, 3, 4`.
Formalized here for `p(x) = a x³ + b x² + c x + d`; the value is `2/15`.

Source: https://math.stackexchange.com/questions/2328473
-/

namespace OMA.S_mse_2328473

theorem main : ∀ a b c d : ℝ, (∀ i ∈ ({1, 2, 3, 4} : Finset ℝ), a * i ^ 3 + b * i ^ 2 + c * i + d = 1 / (1 + i)) → a * 5 ^ 3 + b * 5 ^ 2 + c * 5 + d = 2 / 15 := by
  sorry

end OMA.S_mse_2328473

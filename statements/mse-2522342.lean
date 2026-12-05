import Mathlib

/-!
# The integers a for which x² - ax + 2a has integer zeros

The question: the zeros of `f(x) = x² - ax + 2a` are integers; find all possible values of `a`. Answer: `a ∈ {-1, 0, 8, 9}`. "Zeros are integers" is formalized as `f(x) = (x - r)(x - s)` for some integers `r, s`.

Source: https://math.stackexchange.com/questions/2522342
-/

namespace OMA.S_mse_2522342

theorem main : {a : ℝ | ∃ r s : ℤ, ∀ x : ℝ, x ^ 2 - a * x + 2 * a = (x - r) * (x - s)} = {-1, 0, 8, 9} := by
  sorry

end OMA.S_mse_2522342

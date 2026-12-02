import Mathlib

/-!
# The sum of 2i(i-1) for i from 1 to 25

The question asks for the value of `∑_{i=1}^{25} 2i(i-1)`.
Formalized here: that sum equals `10400`.

Source: https://math.stackexchange.com/questions/1838171
-/

namespace OMA.S_mse_1838171

theorem main : ∑ i ∈ Finset.Icc 1 25, 2 * i * (i - 1) = 10400 := by
  sorry

end OMA.S_mse_1838171

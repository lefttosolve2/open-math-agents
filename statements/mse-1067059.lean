import Mathlib

/-!
# The last digit of 2^{121985292} − 1 is 5

The question asks how to prove that the last digit of `2^{121985292} − 1` is `5`.
Formalized here as `(2^{121985292} − 1) mod 10 = 5` in the natural numbers.

Source: https://math.stackexchange.com/questions/1067059
-/

namespace OMA.S_mse_1067059

theorem main : (2 ^ 121985292 - 1) % 10 = 5 := by
  sorry

end OMA.S_mse_1067059

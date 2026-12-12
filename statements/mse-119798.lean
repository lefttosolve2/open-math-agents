import Mathlib

/-!
# 65⁶⁴ + 64⁶⁵ is not prime

The question asks to show that `65⁶⁴ + 64⁶⁵` is not a prime.

Source: https://math.stackexchange.com/questions/119798
-/

namespace OMA.S_mse_119798

theorem main : ¬ Nat.Prime (65 ^ 64 + 64 ^ 65) := by
  sorry

end OMA.S_mse_119798

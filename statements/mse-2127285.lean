import Mathlib

/-!
# 23 does not divide 2^n + 3^m

The question asks to prove that `23` does not divide `2ⁿ + 3ᵐ` for any natural numbers `m`, `n`.

Source: https://math.stackexchange.com/questions/2127285
-/

namespace OMA.S_mse_2127285

theorem main : ∀ n m : ℕ, ¬ 23 ∣ 2 ^ n + 3 ^ m := by
  sorry

end OMA.S_mse_2127285

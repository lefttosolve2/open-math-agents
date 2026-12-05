import Mathlib

/-!
# If n^2 - (n-2)^2 is not divisible by 8 then n is even

The question asks to prove that if `n^2 - (n - 2)^2` is not divisible by `8` then `n` is even, for an integer `n`.

Source: https://math.stackexchange.com/questions/591806
-/

namespace OMA.S_mse_591806

theorem main : ∀ n : ℤ, ¬ (8 : ℤ) ∣ n ^ 2 - (n - 2) ^ 2 → Even n := by
  sorry

end OMA.S_mse_591806

import Mathlib

/-!
# If n^2 is even then n^2 is divisible by 4

The question asks to prove that for every integer `n`, if `n^2` is even then `n^2` is divisible by `4`.

Source: https://math.stackexchange.com/questions/1171410
-/

namespace OMA.S_mse_1171410

theorem main : ∀ n : ℤ, 2 ∣ n ^ 2 → 4 ∣ n ^ 2 := by
  sorry

end OMA.S_mse_1171410

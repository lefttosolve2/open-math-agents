import Mathlib

/-!
# n(n + 2)(n + 4) is divisible by 16 or odd

The question asks to show that `n(n + 2)(n + 4)` is either divisible by `16` or is an odd number. Formalized for every integer `n`.

Source: https://math.stackexchange.com/questions/3139659
-/

namespace OMA.S_mse_3139659

theorem main : ∀ n : ℤ, (16 : ℤ) ∣ n * (n + 2) * (n + 4) ∨ Odd (n * (n + 2) * (n + 4)) := by
  sorry

end OMA.S_mse_3139659

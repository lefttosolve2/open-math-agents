import Mathlib

/-!
# Infinitely many integers n with 43 ∣ n² + n + 41

The question asks to show that there are infinitely many integers `n` such that `43 ∣ n² + n + 41`.
Formalized here as `Set.Infinite {n : ℤ | 43 ∣ n² + n + 41}`.

Source: https://math.stackexchange.com/questions/2931143
-/

namespace OMA.S_mse_2931143

theorem main : Set.Infinite {n : ℤ | 43 ∣ n ^ 2 + n + 41} := by
  sorry

end OMA.S_mse_2931143

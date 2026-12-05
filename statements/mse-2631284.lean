import Mathlib

/-!
# n + 2 divides n^2 + 5 exactly for n = 1 and n = 7

The question asks for all `n ∈ ℕ` such that `(n + 2) ∣ (n^2 + 5)`. The answer: `n = 1` and `n = 7`.

Source: https://math.stackexchange.com/questions/2631284
-/

namespace OMA.S_mse_2631284

theorem main : ∀ n : ℕ, n + 2 ∣ n ^ 2 + 5 ↔ n = 1 ∨ n = 7 := by
  sorry

end OMA.S_mse_2631284

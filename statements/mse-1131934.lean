import Mathlib

/-!
# n^2 - 1 divides n^3 + 1 exactly when n = 2

The question asks to prove that `(n^2 - 1) ∣ (n^3 + 1)` if and only if `n = 2`. Formalized for natural `n ≥ 2`.

Source: https://math.stackexchange.com/questions/1131934
-/

namespace OMA.S_mse_1131934

theorem main : ∀ n : ℕ, 2 ≤ n → (n ^ 2 - 1 ∣ n ^ 3 + 1 ↔ n = 2) := by
  sorry

end OMA.S_mse_1131934

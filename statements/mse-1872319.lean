import Mathlib

/-!
# Solving 28^x ≡ 2 mod 43

The question asks how to solve `28^x ≡ 2 (mod 43)`.
Formalized here: for natural `x`, `28 ^ x % 43 = 2` holds exactly when `x % 42 = 39`.

Source: https://math.stackexchange.com/questions/1872319
-/

namespace OMA.S_mse_1872319

theorem main : ∀ x : ℕ, 28 ^ x % 43 = 2 ↔ x % 42 = 39 := by
  sorry

end OMA.S_mse_1872319

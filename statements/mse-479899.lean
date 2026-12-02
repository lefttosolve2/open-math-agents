import Mathlib

/-!
# x^n is continuous on the reals

The question asks for a proof that `f(x) = x^n` is continuous on `ℝ` for any positive integer `n`.
Formalized here: for every `n > 0`, `fun x : ℝ => x ^ n` is continuous.

Source: https://math.stackexchange.com/questions/479899
-/

namespace OMA.S_mse_479899

theorem main : ∀ n : ℕ, 0 < n → Continuous (fun x : ℝ => x ^ n) := by
  sorry

end OMA.S_mse_479899

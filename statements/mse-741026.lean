import Mathlib

/-!
# 1/(n+1) < log(1 + 1/n)

The question asks to prove `1/(n + 1) < log(1 + 1/n)`. Formalized for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/741026
-/

namespace OMA.S_mse_741026

theorem main : ∀ n : ℕ, 1 ≤ n → 1 / ((n : ℝ) + 1) < Real.log (1 + 1 / (n : ℝ)) := by
  sorry

end OMA.S_mse_741026

import Mathlib

/-!
# (1 + 1/n)^n is bounded above

The question asks to prove that `(1 + 1/n)^n` is bounded above.
Formalized here as: there is a real `M` with `(1 + 1/n)^n ≤ M` for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1185660
-/

namespace OMA.S_mse_1185660

theorem main : ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → (1 + 1 / (n : ℝ)) ^ n ≤ M := by
  sorry

end OMA.S_mse_1185660

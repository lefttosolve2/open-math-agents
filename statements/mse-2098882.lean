import Mathlib

/-!
# (kx - 1)e^(kx) > -1 for positive integers k and nonzero real x

The question asks to show `(kx - 1)e^{kx} > -1` for all `k ∈ ℕ*` and all `x ∈ ℝ*`.
Formalized here for natural `k > 0` and real `x ≠ 0`.

Source: https://math.stackexchange.com/questions/2098882
-/

namespace OMA.S_mse_2098882

theorem main : ∀ (k : ℕ) (x : ℝ), 0 < k → x ≠ 0 → -1 < ((k : ℝ) * x - 1) * Real.exp ((k : ℝ) * x) := by
  sorry

end OMA.S_mse_2098882

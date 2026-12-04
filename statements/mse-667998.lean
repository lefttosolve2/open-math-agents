import Mathlib

/-!
# e^x > 1 + x + x^2/2! + ... + x^n/n! for n >= 0, x > 0

The question asks to show that if `n ≥ 0` and `x > 0`, then `e^x > 1 + x + x^2/2! + ⋯ + x^n/n!`.
Formalized here for natural `n` and real `x > 0`.

Source: https://math.stackexchange.com/questions/667998
-/

namespace OMA.S_mse_667998

theorem main : ∀ (n : ℕ) (x : ℝ), 0 < x → ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) < Real.exp x := by
  sorry

end OMA.S_mse_667998

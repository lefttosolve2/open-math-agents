import Mathlib

/-!
# (1 + 2x)^(1/x) → e² as x → 0

The question: evaluate `lim_{x→0} (1 + 2x)^(1/x)`. The limit is `e²`, taken over `x ≠ 0` (the punctured neighbourhood of `0`), with the real power. Near `0`, `(1 + 2x)^(1/x) = exp(ln(1 + 2x)/x)`, and `ln(1 + 2x)/x → 2`, the derivative of `x ↦ ln(1 + 2x)` at `0`.

Source: https://math.stackexchange.com/questions/401630
-/

namespace OMA.S_mse_401630

theorem main : Filter.Tendsto (fun x : ℝ => (1 + 2 * x) ^ (1 / x)) (nhdsWithin 0 {0}ᶜ) (nhds (Real.exp 2)) := by
  sorry

end OMA.S_mse_401630

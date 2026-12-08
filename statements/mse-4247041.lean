import Mathlib

/-!
# (x²/(2x + 1))^(1/x) → 1 as x → ∞

The question: evaluate `lim_{x→∞} (x²/(2x + 1))^(1/x)`. The limit is `1`: for `x ≥ 3`, `1 ≤ x²/(2x + 1) ≤ x`, so `1 ≤ (x²/(2x + 1))^(1/x) ≤ x^(1/x) → 1`. The power is the real power `rpow`.

Source: https://math.stackexchange.com/questions/4247041
-/

namespace OMA.S_mse_4247041

theorem main : Filter.Tendsto (fun x : ℝ => (x ^ 2 / (2 * x + 1)) ^ (1 / x)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_4247041

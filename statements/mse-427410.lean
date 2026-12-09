import Mathlib

/-!
# ((n − 1)/(n + 1))^(2n + 4) → e⁻⁴

The question: why is `lim_{n→∞} ((n − 1)/(n + 1))^(2n + 4) = 1/e⁴`? With `q = (n − 1)/(n + 1) = 1 − 2/(n + 1)`, `q^(2n + 4) = (q^(n + 1))²·q²`, and `(1 − 2/(n + 1))^(n + 1) → e⁻²`, `q → 1`. The limit `e⁻⁴` is written `exp(−4)`.

Source: https://math.stackexchange.com/questions/427410
-/

namespace OMA.S_mse_427410

theorem main : Filter.Tendsto (fun n : ℕ => (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ (2 * n + 4)) Filter.atTop (nhds (Real.exp (-4))) := by
  sorry

end OMA.S_mse_427410

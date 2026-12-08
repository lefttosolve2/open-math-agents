import Mathlib

/-!
# √(3ⁿ + 3⁻ⁿ) − √(3ⁿ + 3^(n/2)) → −1/2

The question: find `lim_{n→∞} (√(3ⁿ + 3⁻ⁿ) − √(3ⁿ + 3^(n/2)))`. The limit is `−1/2`. With `b = 3^(n/2) = (√3)ⁿ`, the expression is `√(b² + b⁻²) − √(b² + b)`, and for `b ≥ 2`, `b ≤ √(b² + b⁻²) ≤ b + 1/b` and `b + 1/2 − 1/b ≤ √(b² + b) ≤ b + 1/2`, so it lies in `[−1/2, −1/2 + 2/b]`. The exponents `−n` and `n/2` are real powers (`rpow`), and `n` is a natural number.

Source: https://math.stackexchange.com/questions/1448690
-/

namespace OMA.S_mse_1448690

theorem main : Filter.Tendsto (fun n : ℕ => Real.sqrt ((3 : ℝ) ^ n + (3 : ℝ) ^ (-(n : ℝ))) - Real.sqrt ((3 : ℝ) ^ n + (3 : ℝ) ^ ((n : ℝ) / 2))) Filter.atTop (nhds (-1 / 2)) := by
  sorry

end OMA.S_mse_1448690

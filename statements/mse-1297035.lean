import Mathlib

/-!
# n − √(n + a)·√(n + b) → −(a + b)/2 for a, b > 0

The question: for positive constants `a` and `b`, evaluate `lim_{n→∞} (n − √(n + a)·√(n + b))`. The limit is `−(a + b)/2`, taken over natural `n`. With `S = √(n + a)·√(n + b)`, `(n + (a + b)/2)² − S² = (a − b)²/4 ≥ 0`, so `0 ≤ n + (a + b)/2 − S ≤ ((a − b)²/4)/n` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1297035
-/

namespace OMA.S_mse_1297035

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → Filter.Tendsto (fun n : ℕ => (n : ℝ) - Real.sqrt ((n : ℝ) + a) * Real.sqrt ((n : ℝ) + b)) Filter.atTop (nhds (-((a + b) / 2))) := by
  sorry

end OMA.S_mse_1297035

import Mathlib

/-!
# (2n)!/(4ⁿ·(n!)²) → 0

The question: the behaviour of `(2n)!/(4ⁿ·(n!)²)` as `n → ∞`. It tends to `0`. Writing `aₙ` for the term, `aₙ₊₁ = aₙ·(2n + 1)/(2n + 2)`, and by induction `aₙ²·(2n + 1) ≤ 1`, so `aₙ² ≤ 1/(n + 1) → 0`.

Source: https://math.stackexchange.com/questions/248881
-/

namespace OMA.S_mse_248881

theorem main : Filter.Tendsto (fun n : ℕ => ((2 * n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_248881

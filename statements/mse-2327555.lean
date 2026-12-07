import Mathlib

/-!
# (an + c)/(bn + d) → a/b for b ≠ 0

The question: prove `lim_{n→∞} (an + c)/(bn + d) = a/b` from the definition. Stated for real `a, b, c, d` with `b ≠ 0`. For `n ≥ 1`, dividing top and bottom by `n` gives `(a + c/n)/(b + d/n)` (both sides are `0` in the degenerate case `bn + d = 0`), which tends to `a/b`.

Source: https://math.stackexchange.com/questions/2327555
-/

namespace OMA.S_mse_2327555

theorem main : ∀ a b c d : ℝ, b ≠ 0 → Filter.Tendsto (fun n : ℕ => (a * n + c) / (b * n + d)) Filter.atTop (nhds (a / b)) := by
  sorry

end OMA.S_mse_2327555

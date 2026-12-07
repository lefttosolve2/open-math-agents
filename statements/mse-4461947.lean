import Mathlib

/-!
# n(ⁿ√n − 1) → ∞

The question: give an elementary proof that `lim_{n→∞} n(ⁿ√n − 1) = ∞`. `ⁿ√n = e^(ln n / n) ≥ 1 + ln n / n` by `eˣ ≥ 1 + x`, so `n(ⁿ√n − 1) ≥ ln n → ∞`.

Source: https://math.stackexchange.com/questions/4461947
-/

namespace OMA.S_mse_4461947

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) ^ (1 / (n : ℝ)) - 1)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mse_4461947

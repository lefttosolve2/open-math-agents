import Mathlib

/-!
# (m^2 + 1) / |m + 1/2| is rational for every integer m

For every integer `m`, the number `(m^2 + 1) / |m + 1/2|` is rational.

Source: https://math.stackexchange.com/questions/2397320
-/

namespace OMA.S_mse_2397320

theorem main : ∀ m : ℤ, ∃ q : ℚ, ((m : ℝ) ^ 2 + 1) / |(m : ℝ) + 1 / 2| = q := by
  sorry

end OMA.S_mse_2397320

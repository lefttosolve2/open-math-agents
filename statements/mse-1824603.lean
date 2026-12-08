import Mathlib

/-!
# 0!/4! + 1!/5! + 2!/6! + ⋯ = 1/18

The question: evaluate `0!/4! + 1!/5! + 2!/6! + ⋯`. The statement asserts the series has sum `1/18`. With `g(n) = 1/((n + 1)(n + 2)(n + 3))`, `n!/(n + 4)! = (g(n) − g(n + 1))/3`, so the partial sums are `(1/6 − g(N))/3 → 1/18`.

Source: https://math.stackexchange.com/questions/1824603
-/

namespace OMA.S_mse_1824603

theorem main : HasSum (fun n : ℕ => (Nat.factorial n : ℝ) / (Nat.factorial (n + 4) : ℝ)) (1 / 18) := by
  sorry

end OMA.S_mse_1824603

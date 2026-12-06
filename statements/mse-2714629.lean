import Mathlib

/-!
# ∑_{n ≥ 1} 1/(n(n+1)(n+2)) = 1/4

The question: show that `∑_{n=1}^∞ 1/(n(n+1)(n+2)) = 1/4`. The sum is indexed from `0` with `n + 1` in place of `n`. By partial fractions the partial sum of the first `N` terms is `1/4 − 1/(2(N+1)(N+2))`, which tends to `1/4`.

Source: https://math.stackexchange.com/questions/2714629
-/

namespace OMA.S_mse_2714629

theorem main : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))) (1 / 4) := by
  sorry

end OMA.S_mse_2714629

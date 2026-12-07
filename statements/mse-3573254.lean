import Mathlib

/-!
# cos x + cos(√3 x/2) is not periodic

The question: show that `f(x) = cos x + cos(√3 x/2)` is not periodic. Stated as: no `T ≠ 0` is a period. `f(T) = f(0) = 2` forces `cos T = 1` and `cos(√3 T/2) = 1`, so `T = 2πm` and `√3 T/2 = 2πk` with integers `m ≠ 0, k`, making `√3 = 2k/m` rational.

Source: https://math.stackexchange.com/questions/3573254
-/

namespace OMA.S_mse_3573254

theorem main : ∀ T : ℝ, T ≠ 0 → ¬ Function.Periodic (fun x : ℝ => Real.cos x + Real.cos (Real.sqrt 3 / 2 * x)) T := by
  sorry

end OMA.S_mse_3573254

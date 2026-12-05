import Mathlib

/-!
# 1/(n+1) = √(n/(n+1)) forces n = (√5 − 1)/2

The question: show that `1/(n+1) = √(n/(n+1))` implies `n = (√5 − 1)/2` (the question calls this value Φ; it is the reciprocal of the golden ratio). Formalized for real `n` with the added hypothesis `n + 1 ≠ 0`, so that `1/(n+1)` is defined. The left side must be positive, so `n + 1 > 0` and `n > 0`; squaring gives `(n+1)(n² + n − 1) = 0`, and the positive root of `n² + n − 1` is `(√5 − 1)/2`.

Source: https://math.stackexchange.com/questions/417300
-/

namespace OMA.S_mse_417300

theorem main : ∀ n : ℝ, n + 1 ≠ 0 → 1 / (n + 1) = Real.sqrt (n / (n + 1)) → n = (Real.sqrt 5 - 1) / 2 := by
  sorry

end OMA.S_mse_417300

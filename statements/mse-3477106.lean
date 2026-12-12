import Mathlib

/-!
# 1/(eᵗ − 1) = ∑_{n≥1} e^{−nt} for t > 0

The question: show that `1/(eᵗ − 1) = ∑_{n=1}^{∞} e^{−nt}`. Here `t > 0`, and the sum is written over `n ≥ 0` with `n + 1` in place of `n`. With `r = e^{−t} ∈ [0, 1)` the terms are `r^{n+1}`, summing to `r/(1 − r) = 1/(eᵗ − 1)`.

Source: https://math.stackexchange.com/questions/3477106
-/

namespace OMA.S_mse_3477106

theorem main : ∀ t : ℝ, 0 < t → HasSum (fun n : ℕ => Real.exp (-((n : ℝ) + 1) * t)) (1 / (Real.exp t - 1)) := by
  sorry

end OMA.S_mse_3477106

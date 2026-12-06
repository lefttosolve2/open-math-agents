import Mathlib

/-!
# Continuous f : [0,1] → ℂ with f(0) = 0, f(1) = 2 has |f(c)| = 1 somewhere

The question: let `f : [0,1] → ℂ` be continuous with `f(0) = 0`, `f(1) = 2`; show there is `c ∈ [0,1]` with `|f(c)| = 1`. Formalized with `f : ℝ → ℂ` continuous on `[0,1]`. The real function `|f|` is continuous, equal to `0` at `0` and `2` at `1`; apply the intermediate value theorem.

Source: https://math.stackexchange.com/questions/2273717
-/

namespace OMA.S_mse_2273717

theorem main : ∀ f : ℝ → ℂ, ContinuousOn f (Set.Icc 0 1) → f 0 = 0 → f 1 = 2 → ∃ c ∈ Set.Icc (0 : ℝ) 1, ‖f c‖ = 1 := by
  sorry

end OMA.S_mse_2273717

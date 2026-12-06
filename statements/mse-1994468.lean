import Mathlib

/-!
# For a, b, c ∈ (0, π/2), sin(a+b+c)/(sin a + sin b + sin c) < 1

The question: if `a, b, c ∈ (0, π/2)`, prove `sin(a + b + c)/(sin a + sin b + sin c) < 1`. The cosines of `a`, `b`, `c`, `b + c` are below `1` and the sines of `a`, `b`, `c`, `b + c` are positive, so `sin(a + (b + c)) = sin a cos(b+c) + cos a sin(b+c) < sin a + sin(b+c)` and `sin(b + c) < sin b + sin c`.

Source: https://math.stackexchange.com/questions/1994468
-/

namespace OMA.S_mse_1994468

theorem main : ∀ a b c : ℝ, a ∈ Set.Ioo 0 (Real.pi / 2) → b ∈ Set.Ioo 0 (Real.pi / 2) → c ∈ Set.Ioo 0 (Real.pi / 2) → Real.sin (a + b + c) / (Real.sin a + Real.sin b + Real.sin c) < 1 := by
  sorry

end OMA.S_mse_1994468

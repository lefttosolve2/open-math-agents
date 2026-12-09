import Mathlib

/-!
# If a + b + c = 6 and Σ 1/(a + b) = 47/60, then Σ a/(b + c) = 17/10

The question (city olympiad): for reals `a, b, c` with `a + b + c = 6` and `1/(a + b) + 1/(b + c) + 1/(c + a) = 47/60`, find `S = a/(b + c) + b/(c + a) + c/(a + b)`. The answer is `17/10`. The hypotheses that `a + b`, `b + c`, `c + a` are nonzero are added (the given reciprocals presuppose them). Since `a = 6 − (b + c)`, `a/(b + c) = 6/(b + c) − 1`, so `S = 6 · 47/60 − 3`.

Source: https://math.stackexchange.com/questions/2312888
-/

namespace OMA.S_mse_2312888

theorem main : ∀ a b c : ℝ, a + b ≠ 0 → b + c ≠ 0 → c + a ≠ 0 → a + b + c = 6 → 1 / (a + b) + 1 / (b + c) + 1 / (c + a) = 47 / 60 → a / (b + c) + b / (c + a) + c / (a + b) = 17 / 10 := by
  sorry

end OMA.S_mse_2312888

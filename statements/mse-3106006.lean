import Mathlib

/-!
# 2018^(6k+2) is not a sum of three cubes of naturals

The question asks to show that `2018^(6k+2)` cannot be written as `a³ + b³ + c³` with `a, b, c ∈ ℕ`.
Formalized here for every natural `k` and naturals `a, b, c`.

Source: https://math.stackexchange.com/questions/3106006
-/

namespace OMA.S_mse_3106006

theorem main : ∀ k a b c : ℕ, a ^ 3 + b ^ 3 + c ^ 3 ≠ 2018 ^ (6 * k + 2) := by
  sorry

end OMA.S_mse_3106006

import Mathlib

/-!
# If a/(b−c) + b/(c−a) + c/(a−b) = 0 then a/(b−c)² + b/(c−a)² + c/(a−b)² = 0

The question: if `a/(b−c) + b/(c−a) + c/(a−b) = 0` with `a, b, c` pairwise distinct, prove that `a/(b−c)² + b/(c−a)² + c/(a−b)² = 0`. Stated over the reals. Multiplying the hypothesis by `1/(b−c) + 1/(c−a) + 1/(a−b)` gives the target sum plus cross terms, and the cross terms add up to `−(a(b−c) + b(c−a) + c(a−b))/((a−b)(b−c)(c−a)) = 0`.

Source: https://math.stackexchange.com/questions/693087
-/

namespace OMA.S_mse_693087

theorem main : ∀ a b c : ℝ, a ≠ b → b ≠ c → c ≠ a → a / (b - c) + b / (c - a) + c / (a - b) = 0 → a / (b - c) ^ 2 + b / (c - a) ^ 2 + c / (a - b) ^ 2 = 0 := by
  sorry

end OMA.S_mse_693087

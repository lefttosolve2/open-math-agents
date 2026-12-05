import Mathlib

/-!
# No eight integers have fourth powers summing to 1993

The question asks to show that there do not exist integers `n₁, …, n₈`, not necessarily distinct, with `n₁⁴ + ⋯ + n₈⁴ = 1993`. The eight integers are written as a function `Fin 8 → ℤ`.

Source: https://math.stackexchange.com/questions/4452029
-/

namespace OMA.S_mse_4452029

theorem main : ¬ ∃ n : Fin 8 → ℤ, ∑ i, n i ^ 4 = 1993 := by
  sorry

end OMA.S_mse_4452029

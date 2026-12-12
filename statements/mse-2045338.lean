import Mathlib

/-!
# √(5n + 2) is irrational

The question asks to prove that `√(5n + 2)` is irrational. Formalized for every natural number `n`; no square is `2 (mod 5)`.

Source: https://math.stackexchange.com/questions/2045338
-/

namespace OMA.S_mse_2045338

theorem main : ∀ n : ℕ, Irrational (Real.sqrt (5 * (n : ℝ) + 2)) := by
  sorry

end OMA.S_mse_2045338

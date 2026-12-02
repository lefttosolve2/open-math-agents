import Mathlib

/-!
# (2n)!/(n!)^2 ≤ 2^(2n)

The question asks for a proof of `(2n)! / (n!)^2 ≤ 2^(2n)`.
Formalized here: the inequality in the rationals, for every natural number `n`.

Source: https://math.stackexchange.com/questions/88765
-/

namespace OMA.S_mse_88765

theorem main : ∀ n : ℕ, ((2 * n).factorial : ℚ) / ((n.factorial : ℚ) ^ 2) ≤ 2 ^ (2 * n) := by
  sorry

end OMA.S_mse_88765

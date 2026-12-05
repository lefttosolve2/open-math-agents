import Mathlib

/-!
# e^{1−n} ≤ n!/nⁿ for n ≥ 1

The question asks how to show that `e^{1−n} ≤ n!/nⁿ` for `n ∈ ℕ`.
Formalized here for natural `n ≥ 1` (at `n = 0` it would read `e ≤ 1`).

Source: https://math.stackexchange.com/questions/2594928
-/

namespace OMA.S_mse_2594928

theorem main : ∀ n : ℕ, 1 ≤ n → Real.exp (1 - n) ≤ (Nat.factorial n : ℝ) / (n : ℝ) ^ n := by
  sorry

end OMA.S_mse_2594928

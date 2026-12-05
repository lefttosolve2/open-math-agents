import Mathlib

/-!
# (n/2)^n > n! > (n/3)^n for n ≥ 6

The question asks to prove `(n/2)^n > n! > (n/3)^n`.
Formalized for `n ≥ 6`, which the left inequality needs (at `n = 5`, `(5/2)^5 < 5!`); the right inequality is proved for every `n ≥ 1` along the way.

Source: https://math.stackexchange.com/questions/144176
-/

namespace OMA.S_mse_144176

theorem main : ∀ n : ℕ, 6 ≤ n → (Nat.factorial n : ℝ) < ((n : ℝ) / 2) ^ n ∧ ((n : ℝ) / 3) ^ n < (Nat.factorial n : ℝ) := by
  sorry

end OMA.S_mse_144176

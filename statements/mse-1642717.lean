import Mathlib

/-!
# n!/n^n ≤ (1/2)^⌊n/2⌋ for n ≥ 2

The question asks to prove that `n!/nⁿ ≤ (1/2)^⌊n/2⌋` for every `n ≥ 2`.
Formalized here over `ℝ`, with `⌊n/2⌋` as natural-number division `n / 2`.

Source: https://math.stackexchange.com/questions/1642717
-/

namespace OMA.S_mse_1642717

theorem main : ∀ n : ℕ, 2 ≤ n → ((n.factorial : ℕ) : ℝ) / (n : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n / 2) := by
  sorry

end OMA.S_mse_1642717

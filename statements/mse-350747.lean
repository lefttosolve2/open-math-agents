import Mathlib

/-!
# The sum of 2n + 1 consecutive integers is divisible by 2n + 1

The question asks to show that the sum of `2n + 1` consecutive integers is divisible by `2n + 1`.
Formalized here for natural `n` and the integers `a, a + 1, …, a + 2n`.

Source: https://math.stackexchange.com/questions/350747
-/

namespace OMA.S_mse_350747

theorem main : ∀ (n : ℕ) (a : ℤ), (2 * n + 1 : ℤ) ∣ ∑ i ∈ Finset.range (2 * n + 1), (a + i) := by
  sorry

end OMA.S_mse_350747

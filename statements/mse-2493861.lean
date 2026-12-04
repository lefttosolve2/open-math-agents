import Mathlib

/-!
# No 3-digit prime abc has b² − 4ac = 9

The question asks to show that there is no 3-digit prime with decimal digits `a b c` such that `b² − 4ac = 9`.
Formalized here for digits `1 ≤ a ≤ 9`, `b, c ≤ 9`, with the condition written as `b² = 4ac + 9` in ℕ: then `100a + 10b + c` is not prime.

Source: https://math.stackexchange.com/questions/2493861
-/

namespace OMA.S_mse_2493861

theorem main : ∀ a b c : ℕ, 1 ≤ a → a ≤ 9 → b ≤ 9 → c ≤ 9 → b ^ 2 = 4 * a * c + 9 → ¬ Nat.Prime (100 * a + 10 * b + c) := by
  sorry

end OMA.S_mse_2493861

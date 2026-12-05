import Mathlib

/-!
# (2n)! ≥ 10^n for n ≥ 4

The question: prove by induction that `(2n)! ≥ 10^n` for every `n ≥ 4`.

Source: https://math.stackexchange.com/questions/3931938
-/

namespace OMA.S_mse_3931938

theorem main : ∀ n : ℕ, 4 ≤ n → 10 ^ n ≤ Nat.factorial (2 * n) := by
  sorry

end OMA.S_mse_3931938

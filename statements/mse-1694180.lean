import Mathlib

/-!
# n! > n² for n ≥ 4

The question: check an induction proof that `n! > n²` for `n ≥ 4`. At `n = 4`, `24 > 16`; from `m! > m²` and `m ≥ 4`, `(m + 1)! = (m + 1)m! ≥ (m + 1)(m² + 1) > (m + 1)²`, since `m² > m`.

Source: https://math.stackexchange.com/questions/1694180
-/

namespace OMA.S_mse_1694180

theorem main : ∀ n : ℕ, 4 ≤ n → n ^ 2 < Nat.factorial n := by
  sorry

end OMA.S_mse_1694180

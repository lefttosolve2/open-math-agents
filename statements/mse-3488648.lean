import Mathlib

/-!
# n³ ≤ 2ⁿ for n ≥ 10

The question: check an induction proof that `n³ ≤ 2ⁿ` for `n ≥ 10`. At `n = 10`, `1000 ≤ 1024`; for `m ≥ 10`, `(m + 1)³ = m³ + 3m² + 3m + 1 ≤ 2m³ ≤ 2·2ᵐ`, because `m³ ≥ 10m²`.

Source: https://math.stackexchange.com/questions/3488648
-/

namespace OMA.S_mse_3488648

theorem main : ∀ n : ℕ, 10 ≤ n → n ^ 3 ≤ 2 ^ n := by
  sorry

end OMA.S_mse_3488648

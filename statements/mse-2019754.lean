import Mathlib

/-!
# Every n ≥ 8 can be written as 5p + 3q with natural p, q

The question asks: for every `n ≥ 8` prove that there exist natural numbers `p`, `q` such that `n = 5p + 3q`.

Source: https://math.stackexchange.com/questions/2019754
-/

namespace OMA.S_mse_2019754

theorem main : ∀ n : ℕ, 8 ≤ n → ∃ p q : ℕ, n = 5 * p + 3 * q := by
  sorry

end OMA.S_mse_2019754

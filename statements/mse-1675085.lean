import Mathlib

/-!
# Every integer n > 5 is the sum of a prime and a composite

The question: can every integer greater than `5` be written as the sum of exactly one prime and one composite number? Yes. Composite is read as `c > 1` and not prime. For even `n`, `n = 2 + (n − 2)` with `n − 2 ≥ 4` even; for odd `n`, `n = 3 + (n − 3)` with `n − 3 ≥ 4` even.

Source: https://math.stackexchange.com/questions/1675085
-/

namespace OMA.S_mse_1675085

theorem main : ∀ n : ℕ, 5 < n → ∃ p c : ℕ, p.Prime ∧ 1 < c ∧ ¬ c.Prime ∧ n = p + c := by
  sorry

end OMA.S_mse_1675085

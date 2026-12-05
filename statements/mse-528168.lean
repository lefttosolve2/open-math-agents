import Mathlib

/-!
# For odd n, no rational n × n matrix satisfies A² = 2I

The question: if `A ∈ Mat_{n×n}(ℚ)` and `n` is odd, show that `A^2 ≠ 2I`. Taking determinants, `det(A)² = 2ⁿ = 2^(2k+1)`, so `(det A / 2^k)² = 2` with `det A / 2^k` rational, contradicting the irrationality of `√2`.

Source: https://math.stackexchange.com/questions/528168
-/

namespace OMA.S_mse_528168

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), Odd n → A ^ 2 ≠ (2 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  sorry

end OMA.S_mse_528168

import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic

/-!
# Stronger bounds in the two intermediate orderings

Source: https://math.stackexchange.com/questions/4263930
Credit: @brennanmceachran

The source asks for improvements to the upper bounds for the special prime
power of a hypothetical odd perfect number. In Case 3 the gap is at least
2(m + 2^r). In Case 4 it is at least 3(m + t). The latter uses Brown's known
inequality p < m (https://arxiv.org/abs/1602.01591).
-/

namespace OMA.S_mse_4263930

theorem main : ∀ p k m r t : ℕ,
    Nat.Perfect (p^k * m^2) → Nat.Prime p → p % 4 = 1 → k % 4 = 1 →
    m % 2 = 1 → Nat.Coprime p m → 2 ≤ r → t % 2 = 1 →
    m^2 = p^k + 2^r*t →
    ((2^r < m ∧ m < t) → p^k + 2*(m+2^r) ≤ m*(t-2^r)) ∧
    ((t < m ∧ m < 2^r) → p^k + 3*(m+t) ≤ m*(2^r-t)) := by
  sorry

end OMA.S_mse_4263930

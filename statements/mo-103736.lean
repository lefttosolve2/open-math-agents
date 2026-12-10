import Mathlib

namespace OMA.S_mo_103736

/-- Bertrand's Postulate: for every positive natural number `n`, there exists a prime `p`
with `n < p ≤ 2 * n`. -/
theorem main :
    ∀ n : ℕ, n ≠ 0 → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := by
  sorry

end OMA.S_mo_103736

import Mathlib

/-!
# If p and p² + 8 are prime, then p³ + 4 is prime

The question: why does `p² + 8` prime imply `p³ + 4` prime? Stated for a prime `p` (the question's `p` is a prime; for `p = 15`, `p² + 8 = 233` is prime but `p³ + 4 = 3379 = 31 · 109` is not). If `p ≠ 3` then `p² ≡ 1 (mod 3)`, so `3` divides `p² + 8 > 3`; hence `p = 3` and `p³ + 4 = 31`.

Source: https://math.stackexchange.com/questions/269790
-/

namespace OMA.S_mse_269790

theorem main : ∀ p : ℕ, p.Prime → (p ^ 2 + 8).Prime → (p ^ 3 + 4).Prime := by
  sorry

end OMA.S_mse_269790

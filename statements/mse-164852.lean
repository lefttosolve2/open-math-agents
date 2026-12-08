import Mathlib

/-!
# Every composite n ≠ 4 divides (n − 1)!

The question: prove that if `n ≠ 4` is composite then `n ∣ (n − 1)!`. Composite is read as `n ≥ 2` and not prime. Write `n = ab` with `2 ≤ a < n`. If `a ≠ b`, both are distinct factors below `n`. If `a = b`, then `a ≥ 3` and `a < 2a ≤ n − 1`, so `a · 2a = 2n` divides `(n − 1)!`. The factorial is written `Nat.factorial`.

Source: https://math.stackexchange.com/questions/164852
-/

namespace OMA.S_mse_164852

theorem main : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → n ≠ 4 → n ∣ Nat.factorial (n - 1) := by
  sorry

end OMA.S_mse_164852

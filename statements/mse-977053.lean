import Mathlib

/-!
# Legendre's formula for the power of a prime in n!

The greatest power `k` of a prime `p` dividing `n!` satisfies `k = (n - s_p(n)) / (p - 1)`, where
`s_p(n)` is the digit sum of `n` in base `p`. Stated as `(p - 1) k = n - s_p(n)`.

Source: https://math.stackexchange.com/questions/977053
-/

namespace OMA.S_mse_977053

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum := by
  sorry

end OMA.S_mse_977053

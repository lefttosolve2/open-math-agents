import Mathlib

/-!
# Sum of binomial coefficients from m to n

The question asks to show `∑_{k=m}^n C(k, r) = C(n+1, r+1) - C(m, r+1)`.
Formalized here for natural numbers `m ≤ n` and any `r`.

Source: https://math.stackexchange.com/questions/2137663
-/

namespace OMA.S_mse_2137663

theorem main : ∀ m n r : ℕ, m ≤ n → ∑ k ∈ Finset.Icc m n, k.choose r = (n + 1).choose (r + 1) - m.choose (r + 1) := by
  sorry

end OMA.S_mse_2137663

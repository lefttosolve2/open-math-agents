import Mathlib

/-!
# sum_(k=1)^n k(k+1)...(k+r) = n(n+1)...(n+r+1)/(r+2)

The question asks to prove `∑_{k=1}^{n} k(k+1)(k+2)⋯(k+r) = n(n+1)(n+2)⋯(n+r+1)/(r+2)`.
Formalized here for all natural `n, r`, writing the rising products with `Nat.ascFactorial` (`k.ascFactorial (r + 1) = k(k+1)⋯(k+r)`), in the rationals.

Source: https://math.stackexchange.com/questions/4022570
-/

namespace OMA.S_mse_4022570

theorem main : ∀ n r : ℕ, ∑ k ∈ Finset.Icc 1 n, (k.ascFactorial (r + 1) : ℚ) = (n.ascFactorial (r + 2) : ℚ) / (r + 2) := by
  sorry

end OMA.S_mse_4022570

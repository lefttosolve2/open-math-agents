import Mathlib

/-!
# Σ_{r=0}^n C(2r, r)/4^r = (2n + 1) C(2n, n)/4^n

The question asks for a closed form of `f(n) = Σ_{r=0}^{n} C(2r, r)/4^r`.
Formalized here over `ℚ`: `f(n) = (2n + 1) C(2n, n)/4ⁿ` for every natural `n`.

Source: https://math.stackexchange.com/questions/4304623
-/

namespace OMA.S_mse_4304623

theorem main : ∀ n : ℕ, (∑ r ∈ Finset.range (n + 1), ((2 * r).choose r : ℚ) / 4 ^ r) = (2 * n + 1) * ((2 * n).choose n : ℚ) / 4 ^ n := by
  sorry

end OMA.S_mse_4304623

import Mathlib

/-!
# Σ_{k=0}^n k² 2^(n-k) = 6·2^n - n² - 4n - 6

The question asks for a closed form of `a(n) = Σ_{k=0}^{n} k² 2^{n-k}` (which satisfies `a(n) = 2a(n-1) + n²`).
Formalized here over `ℤ`: `a(n) = 6 · 2ⁿ - n² - 4n - 6` for every natural `n`.

Source: https://math.stackexchange.com/questions/507142
-/

namespace OMA.S_mse_507142

theorem main : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 2 * 2 ^ (n - k)) = 6 * 2 ^ n - (n : ℤ) ^ 2 - 4 * n - 6 := by
  sorry

end OMA.S_mse_507142

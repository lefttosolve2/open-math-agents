import Mathlib

/-!
# a(0) = 0, a(n) = n(a(n-1) + 1): a(n) = n! Σ_{k<n} 1/k!

The question asks to prove that `a(0) = 0`, `a(n) = n(a(n-1) + 1)` for `n ≥ 1` gives `a(n) = n!(1/0! + 1/1! + ⋯ + 1/(n-1)!)`.
Formalized here over `ℚ`: `a(n) = n! · Σ_{k=0}^{n-1} 1/k!` for every natural `n`.

Source: https://math.stackexchange.com/questions/971936
-/

namespace OMA.S_mse_971936

theorem main : ∀ a : ℕ → ℚ, a 0 = 0 → (∀ n, 1 ≤ n → a n = n * (a (n - 1) + 1)) → ∀ n, a n = (n.factorial : ℚ) * ∑ k ∈ Finset.range n, 1 / (k.factorial : ℚ) := by
  sorry

end OMA.S_mse_971936

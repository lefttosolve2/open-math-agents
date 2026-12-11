import Mathlib

/-!
# The k-th derivative of sin x is sin(x + kπ/2)

The question: prove `sin⁽ᵏ⁾(x) = sin(x + kπ/2)`. Formalized with `iteratedDeriv k Real.sin`, for every `k ∈ ℕ`. Induction on `k`: the derivative of `sin(x + kπ/2)` is `cos(x + kπ/2) = sin(x + (k + 1)π/2)`.

Source: https://math.stackexchange.com/questions/2202834
-/

namespace OMA.S_mse_2202834

theorem main : ∀ k : ℕ, iteratedDeriv k Real.sin = fun x => Real.sin (x + k * Real.pi / 2) := by
  sorry

end OMA.S_mse_2202834

import Mathlib

/-!
# n^{n+1} ≥ (n + 1)ⁿ for n > 2

The question: prove `n^{n+1} ≥ (n + 1)ⁿ` for natural `n > 2`; the asker could not make induction work. `(n + 1)ⁿ = nⁿ(1 + 1/n)ⁿ ≤ nⁿ (e^{1/n})ⁿ = nⁿ e < 3nⁿ ≤ nⁿ⁺¹`, using `1 + x ≤ eˣ` and `e < 3 ≤ n`.

Source: https://math.stackexchange.com/questions/3942273
-/

namespace OMA.S_mse_3942273

theorem main : ∀ n : ℕ, 2 < n → (n + 1) ^ n ≤ n ^ (n + 1) := by
  sorry

end OMA.S_mse_3942273

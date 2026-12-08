import Mathlib

/-!
# nⁿ/n! → ∞

The question: what does `xˣ/x!` approach as `x → ∞`? It tends to `+∞`. The factorial is read on natural numbers, so the statement is about `nⁿ/n!` for natural `n`. By Bernoulli, `(1 + 1/n)ⁿ ≥ 2`, so `aₙ₊₁ = aₙ·(1 + 1/n)ⁿ ≥ 2aₙ`, and by induction `aₙ ≥ n` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/498694
-/

namespace OMA.S_mse_498694

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ n / (n.factorial : ℝ)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mse_498694

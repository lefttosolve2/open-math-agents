import Mathlib

/-!
# The sequence n (e^(1/n) - 1) converges to 1

The question asks whether `x_n = (e^{1/n} - 1) n` converges.
Formalized here as the answer "yes", with the limit: `(exp(1/n) - 1) n → 1` as `n → ∞` (the `n`-th root of `e` is `exp(1/n)`).

Source: https://math.stackexchange.com/questions/363076
-/

namespace OMA.S_mse_363076

theorem main : Filter.Tendsto (fun n : ℕ => (Real.exp (1 / (n : ℝ)) - 1) * n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_363076

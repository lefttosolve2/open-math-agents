import Mathlib

/-!
# xⁿ does not converge uniformly to 0 on (0, 1)

The question: why is `fₙ(x) = xⁿ` not uniformly convergent on `(0, 1)`? Stated: `xⁿ` does not converge uniformly on `(0, 1)` to its pointwise limit `0`. For every `N`, the point `x = 1 − 1/(2(N + 1))` lies in `(0, 1)` and Bernoulli gives `x^N ≥ 1 − N/(2(N + 1)) ≥ 1/2`.

Source: https://math.stackexchange.com/questions/1254285
-/

namespace OMA.S_mse_1254285

theorem main : ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) (fun _ => 0) Filter.atTop (Set.Ioo 0 1) := by
  sorry

end OMA.S_mse_1254285

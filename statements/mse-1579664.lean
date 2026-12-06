import Mathlib

/-!
# The Dirichlet function has no limit at 0

The question: for `f(x) = 0` if `x` is rational and `f(x) = 1` if `x` is irrational, prove `lim_{x→0} f(x)` does not exist. Stated with `f` written as the indicator function of the irrationals, as: there is no `L` with `f(x) → L` as `x → 0`, `x ≠ 0`. Along the rationals `1/(n+1) → 0`, `f = 0`, forcing `L = 0`; along the irrationals `√2/(n+1) → 0`, `f = 1`, forcing `L = 1`.

Source: https://math.stackexchange.com/questions/1579664
-/

namespace OMA.S_mse_1579664

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto ({x : ℝ | Irrational x}.indicator (fun _ => (1 : ℝ))) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  sorry

end OMA.S_mse_1579664

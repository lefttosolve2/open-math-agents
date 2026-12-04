import Mathlib

/-!
# Uniform convergence of x(1 - x/2)^n on [0, 1]

The question takes `f_n(x) = x (1 - x/2)^n` on `[0, 1]` and asks to show that `f_n → 0` uniformly.
Formalized here as uniform convergence to the zero function on `Set.Icc 0 1`.

Source: https://math.stackexchange.com/questions/2452983
-/

namespace OMA.S_mse_2452983

theorem main : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x * (1 - x / 2) ^ n) (fun _ => (0 : ℝ)) Filter.atTop (Set.Icc 0 1) := by
  sorry

end OMA.S_mse_2452983

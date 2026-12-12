import Mathlib

/-!
# Uniform convergence of x/(1+nx^2) on the real line

The question asks to show that `k_n(x) = x / (1 + n x²)` converges uniformly on `ℝ`.
Formalized here as uniform convergence to the zero function along `n → ∞`.

Source: https://math.stackexchange.com/questions/572842
-/

namespace OMA.S_mse_572842

theorem main : TendstoUniformly (fun (n : ℕ) (x : ℝ) => x / (1 + (n : ℝ) * x ^ 2)) (fun _ => (0 : ℝ)) Filter.atTop := by
  sorry

end OMA.S_mse_572842

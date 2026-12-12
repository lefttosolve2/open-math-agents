import Mathlib

/-!
# The symmetric limit of the integral of x^3

The question asks whether `lim_{R → ∞} ∫_{-R}^{R} x^3 dx` existing implies that `∫_{-∞}^{∞} x^3 dx` exists (it does not; the improper integral diverges).
Formalized here: the symmetric integrals `∫_{-R}^{R} x^3 dx` tend to `0` as `R → ∞`.

Source: https://math.stackexchange.com/questions/3610031
-/

namespace OMA.S_mse_3610031

theorem main : Filter.Tendsto (fun R : ℝ => ∫ x in (-R)..R, x ^ 3) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_3610031

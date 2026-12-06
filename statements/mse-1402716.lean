import Mathlib

/-!
# The sequence 1·3·5⋯(2n−1)/(2·4·6⋯(2n)) is strictly decreasing

The question: prove that `a_n = (1·3·5⋯(2n−1))/(2·4·6⋯(2n))` is monotonically decreasing. Stated with the index shifted by one (`a_{n+1} = ∏_{k=0}^{n} (2k+1)/(2k+2)`), proving it strictly decreasing. `a_{n+1} = a_n · (2n+1)/(2n+2)`, the factor is in `(0, 1)` and `a_n > 0`.

Source: https://math.stackexchange.com/questions/1402716
-/

namespace OMA.S_mse_1402716

theorem main : StrictAnti (fun n : ℕ => ∏ k ∈ Finset.range (n + 1), ((2 * k + 1 : ℝ) / (2 * k + 2))) := by
  sorry

end OMA.S_mse_1402716

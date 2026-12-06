import Mathlib

/-!
# If A + B + C + D = 2π, then cos A + cos B + cos C + cos D = 4 cos((A+B)/2) cos((A+C)/2) cos((B+C)/2)

The question: if `A + B + C + D = 2π`, prove `cos A + cos B + cos C + cos D = 4 cos((A+B)/2) cos((A+C)/2) cos((B+C)/2)`. With `p = (A+B)/2`, `q = (A+C)/2`, `r = (B+C)/2` one has `A = p + q − r`, `B = p − q + r`, `C = q + r − p` and `cos D = cos(p + q + r)`; expanding the four cosines gives `4 cos p cos q cos r`.

Source: https://math.stackexchange.com/questions/1916560
-/

namespace OMA.S_mse_1916560

theorem main : ∀ A B C D : ℝ, A + B + C + D = 2 * Real.pi → Real.cos A + Real.cos B + Real.cos C + Real.cos D = 4 * Real.cos ((A + B) / 2) * Real.cos ((A + C) / 2) * Real.cos ((B + C) / 2) := by
  sorry

end OMA.S_mse_1916560

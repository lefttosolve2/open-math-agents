import Mathlib

/-!
# All real x with [x + 2] = 6[x] - 23

The question asks for all real `x` with `[x+2] = 6[x] - 23`, where `[·]` is the greatest integer function.
Formalized here with `Int.floor`: the solution set is `[5, 6)`.

Source: https://math.stackexchange.com/questions/120444
-/

namespace OMA.S_mse_120444

theorem main : {x : ℝ | ⌊x + 2⌋ = 6 * ⌊x⌋ - 23} = Set.Ico 5 6 := by
  sorry

end OMA.S_mse_120444

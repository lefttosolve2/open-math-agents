import Mathlib

/-!
# cos 20° + cos 100° + cos 140° = 0

The question: prove `cos 20° + cos 100° + cos 140° = 0`. Formalized in radians: `20° = π/9`, `100° = 5π/9`, `140° = 7π/9`. Write `5π/9 = 2π/3 − π/9` and `7π/9 = 2π/3 + π/9`; the two cosines add to `2 cos(2π/3) cos(π/9) = −cos(π/9)`.

Source: https://math.stackexchange.com/questions/2168706
-/

namespace OMA.S_mse_2168706

theorem main : Real.cos (Real.pi / 9) + Real.cos (5 * Real.pi / 9) + Real.cos (7 * Real.pi / 9) = 0 := by
  sorry

end OMA.S_mse_2168706

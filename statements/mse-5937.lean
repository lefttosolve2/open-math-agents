import Mathlib

/-!
# (4/(3 − √5))² − ((6 − 5√6)/(5 − √6))² = 2√(61 + 24√5)

The question asks how to prove the identity `(4/(3 − √5))² − ((6 − 5√6)/(5 − √6))² = 2√(61 + 24√5)`.

Source: https://math.stackexchange.com/questions/5937
-/

namespace OMA.S_mse_5937

theorem main : (4 / (3 - Real.sqrt 5)) ^ 2 - ((6 - 5 * Real.sqrt 6) / (5 - Real.sqrt 6)) ^ 2 = 2 * Real.sqrt (61 + 24 * Real.sqrt 5) := by
  sorry

end OMA.S_mse_5937

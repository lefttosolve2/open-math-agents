import Mathlib

/-!
# π = 3 arccos(5/√28) + 3 arctan(√3/2)

The question: show that `π = 3 arccos(5/√28) + 3 arctan(√3/2)`. `arccos(5/√28) = arctan(√3/5)`, and `arctan(√3/5) + arctan(√3/2) = arctan(√3) = π/3` by the addition formula (the product `3/10` is below `1`).

Source: https://math.stackexchange.com/questions/4375994
-/

namespace OMA.S_mse_4375994

theorem main : Real.pi = 3 * Real.arccos (5 / Real.sqrt 28) + 3 * Real.arctan (Real.sqrt 3 / 2) := by
  sorry

end OMA.S_mse_4375994

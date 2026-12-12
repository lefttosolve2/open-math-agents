import Mathlib

/-!
# π < √5 + 1

The question asks for an elementary proof that `π < √5 + 1` (equivalently `π/(4φ) < 1/2`). `π < 3.15` and `2.2² = 4.84 < 5`, so `√5 + 1 > 3.2 > π`.

Source: https://math.stackexchange.com/questions/560315
-/

namespace OMA.S_mse_560315

theorem main : Real.pi < Real.sqrt 5 + 1 := by
  sorry

end OMA.S_mse_560315

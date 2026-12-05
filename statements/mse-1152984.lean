import Mathlib

/-!
# 717 is not prime

The question asks for a proof via Wilson's theorem that `717` is not prime. Formalized here: `717` is
not prime (`717 = 3 * 239`).

Source: https://math.stackexchange.com/questions/1152984
-/

namespace OMA.S_mse_1152984

theorem main : ¬ Nat.Prime 717 := by
  sorry

end OMA.S_mse_1152984

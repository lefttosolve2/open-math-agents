import Mathlib

/-!
# sqrt x = -1 has no solution

The question asks how the 'proof' that `√x = -1` gives `x = 1` and then `1 = -1` is flawed, i.e. what the correct conclusion is.
Formalized here: there is no real `x` with `√x = -1`.

Source: https://math.stackexchange.com/questions/374841
-/

namespace OMA.S_mse_374841

theorem main : ¬ ∃ x : ℝ, Real.sqrt x = -1 := by
  sorry

end OMA.S_mse_374841

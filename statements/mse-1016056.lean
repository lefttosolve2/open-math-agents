import Mathlib

/-!
# (w+1)/(1-w) when w² = -1

The question asks for the value of `(w+1)/(1-w)` given that `w² = -1`.
Formalized here: for every complex `w` with `w ^ 2 = -1`, `(w + 1) / (1 - w) = w`.

Source: https://math.stackexchange.com/questions/1016056
-/

namespace OMA.S_mse_1016056

theorem main : ∀ w : ℂ, w ^ 2 = -1 → (w + 1) / (1 - w) = w := by
  sorry

end OMA.S_mse_1016056

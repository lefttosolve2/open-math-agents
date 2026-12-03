import Mathlib

/-!
# -|z| ≤ Re(z) ≤ |z|

The question asks for a proof of `-|z| ≤ Re(z) ≤ |z|`.
Formalized here: for every complex `z`.

Source: https://math.stackexchange.com/questions/2542680
-/

namespace OMA.S_mse_2542680

theorem main : ∀ z : ℂ, -‖z‖ ≤ z.re ∧ z.re ≤ ‖z‖ := by
  sorry

end OMA.S_mse_2542680

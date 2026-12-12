import Mathlib

/-!
# The parity of C(2n, 2k+1)

The question asks for the parity of `C(2n, 2k+1)` for natural `n, k`.
Formalized here: it is always even.

Source: https://math.stackexchange.com/questions/116131
-/

namespace OMA.S_mse_116131

theorem main : ∀ n k : ℕ, Even ((2 * n).choose (2 * k + 1)) := by
  sorry

end OMA.S_mse_116131

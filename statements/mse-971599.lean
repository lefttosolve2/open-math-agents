import Mathlib

/-!
# n^3 + 2n is divisible by 3

The question asks for a proof by induction that `n^3 + 2n` is divisible by `3` for every natural `n`.
Formalized here: `3 ∣ n^3 + 2n`.

Source: https://math.stackexchange.com/questions/971599
-/

namespace OMA.S_mse_971599

theorem main : ∀ n : ℕ, 3 ∣ n ^ 3 + 2 * n := by
  sorry

end OMA.S_mse_971599

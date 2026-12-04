import Mathlib

/-!
# n(n+1)(n+5) is a multiple of 3

The question asks to prove that `n(n + 1)(n + 5)` is a multiple of `3` for every natural number `n`.

Source: https://math.stackexchange.com/questions/934977
-/

namespace OMA.S_mse_934977

theorem main : ∀ n : ℕ, 3 ∣ n * (n + 1) * (n + 5) := by
  sorry

end OMA.S_mse_934977

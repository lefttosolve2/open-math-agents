import Mathlib

/-!
# If 2 and 3 do not divide n then n^2 = 12q + 1

The question asks for a proof that if `2` does not divide `n` and `3` does not divide `n`, then `n^2 = 12q + 1` for some `q`.
Formalized here: for a natural number `n` with `¬ 2 ∣ n` and `¬ 3 ∣ n`, there is a natural `q` with `n ^ 2 = 12 * q + 1`.

Source: https://math.stackexchange.com/questions/971290
-/

namespace OMA.S_mse_971290

theorem main : ∀ n : ℕ, ¬ 2 ∣ n → ¬ 3 ∣ n → ∃ q : ℕ, n ^ 2 = 12 * q + 1 := by
  sorry

end OMA.S_mse_971290

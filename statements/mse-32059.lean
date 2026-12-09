import Mathlib

/-!
# No positive power of [[1, 1], [0, 1]] is the identity

The question: show that no positive power of the matrix `[[1, 1], [0, 1]]` equals the identity `I₂`. Formalized over the integers; the proof shows the `n`-th power is `[[1, n], [0, 1]]`.

Source: https://math.stackexchange.com/questions/32059
-/

namespace OMA.S_mse_32059

theorem main : ∀ n : ℕ, 0 < n → (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ n ≠ 1 := by
  sorry

end OMA.S_mse_32059

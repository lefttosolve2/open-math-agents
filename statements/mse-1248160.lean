import Mathlib

/-!
# If p and p² + 2 are both prime then p = 3

The question asks to prove that if `p` is a prime such that `p² + 2` is a prime, then `p = 3`.

Source: https://math.stackexchange.com/questions/1248160
-/

namespace OMA.S_mse_1248160

theorem main : ∀ p : ℕ, p.Prime → (p ^ 2 + 2).Prime → p = 3 := by
  sorry

end OMA.S_mse_1248160

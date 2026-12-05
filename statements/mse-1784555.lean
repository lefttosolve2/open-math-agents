import Mathlib

/-!
# If p ∤ a for a prime p then a ∣ pᵇ − 1 for some b ≥ 1

The question asks: if `p ∤ a`, where `p` is a prime, prove that there is an integer `b` such that `a ∣ pᵇ − 1`.
Formalized here for natural `a` with `b ≥ 1` (the choice `b = 0` would make the claim trivial).

Source: https://math.stackexchange.com/questions/1784555
-/

namespace OMA.S_mse_1784555

theorem main : ∀ p a : ℕ, p.Prime → ¬ p ∣ a → ∃ b : ℕ, 0 < b ∧ a ∣ p ^ b - 1 := by
  sorry

end OMA.S_mse_1784555

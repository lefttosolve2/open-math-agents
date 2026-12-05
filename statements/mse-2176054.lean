import Mathlib

/-!
# A homomorphism from Z/n to C* lands in the n-th roots of unity

The question asks to show that for a homomorphism `Θ : ℤ/n → ℂ*`, the image lies in `μ_n`.
Formalized here: for every group homomorphism `θ : Multiplicative (ZMod n) →* ℂˣ` and every `x`, `(θ x) ^ n = 1`.

Source: https://math.stackexchange.com/questions/2176054
-/

namespace OMA.S_mse_2176054

theorem main : ∀ (n : ℕ) (θ : Multiplicative (ZMod n) →* ℂˣ) (x : Multiplicative (ZMod n)), (θ x) ^ n = 1 := by
  sorry

end OMA.S_mse_2176054

import Mathlib

/-!
# ℤ₃ × ℤ₄ is a cyclic group

The question: show that `ℤ₃ × ℤ₄` is a cyclic group. Since `gcd(3, 4) = 1`, the Chinese remainder theorem gives an isomorphism `ℤ₁₂ ≅ ℤ₃ × ℤ₄`, and a surjective image of the cyclic group `ℤ₁₂` is cyclic (a generator is `(1, 1)`).

Source: https://math.stackexchange.com/questions/1190137
-/

namespace OMA.S_mse_1190137

theorem main : IsAddCyclic (ZMod 3 × ZMod 4) := by
  sorry

end OMA.S_mse_1190137

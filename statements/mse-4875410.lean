import Mathlib

/-!
# x^3 - 2x^2 - x + 1 ≡ 0 mod 7^3 has no solution

The question asks to solve `x³ − 2x² − x + 1 ≡ 0 (mod 7³)`.
Formalized here: no residue `x` in `ZMod 343` satisfies `x ^ 3 - 2 * x ^ 2 - x + 1 = 0`.

Source: https://math.stackexchange.com/questions/4875410
-/

namespace OMA.S_mse_4875410

theorem main : ∀ x : ZMod 343, x ^ 3 - 2 * x ^ 2 - x + 1 ≠ 0 := by
  sorry

end OMA.S_mse_4875410

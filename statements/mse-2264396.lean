import Mathlib

/-!
# The congruence 4x ≡ 2 (mod 6) has a solution

The question asks whether the congruence `4x ≡ 2 (mod 6)` has a solution.
Formalized here: there is an integer `x` with `4 * x ≡ 2 [ZMOD 6]`.

Source: https://math.stackexchange.com/questions/2264396
-/

namespace OMA.S_mse_2264396

theorem main : ∃ x : ℤ, 4 * x ≡ 2 [ZMOD 6] := by
  sorry

end OMA.S_mse_2264396

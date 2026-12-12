import Mathlib

/-!
# (a^2-bc)x^2 + (a+b)(a-c)x + a(b-c) = 0 has real roots

The question asks to prove that `(a^2-bc)x^2 + (a+b)(a-c)x + a(b-c) = 0` has real roots, by showing its discriminant `Δ = (a+b)^2(a-c)^2 - 4a(b-c)(a^2-bc)` is nonnegative.
Formalized here as `0 ≤ Δ` for all real `a, b, c`.

Source: https://math.stackexchange.com/questions/3635950
-/

namespace OMA.S_mse_3635950

theorem main : ∀ a b c : ℝ, 0 ≤ ((a + b) * (a - c)) ^ 2 - 4 * (a ^ 2 - b * c) * (a * (b - c)) := by
  sorry

end OMA.S_mse_3635950

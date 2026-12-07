import Mathlib

/-!
# In any field, x² + x + 1 divides x⁴³ + ax + b for some a, b

The question: let `F` be a field; show that there exist `a, b ∈ F` such that `x² + x + 1` divides `x⁴³ + ax + b`. Take `a = −1`, `b = 0`: `x⁴³ − x = x((x³)¹⁴ − 1)`, which is divisible by `x³ − 1 = (x − 1)(x² + x + 1)`.

Source: https://math.stackexchange.com/questions/2781117
-/

namespace OMA.S_mse_2781117

theorem main : ∀ (F : Type) [Field F], ∃ a b : F, (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F) ∣ Polynomial.X ^ 43 + Polynomial.C a * Polynomial.X + Polynomial.C b := by
  sorry

end OMA.S_mse_2781117

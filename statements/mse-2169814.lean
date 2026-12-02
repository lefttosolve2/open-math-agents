import Mathlib

/-!
# Every complex number is a + b i

The question asks whether every complex number can be expressed in terms of `i`.
Formalized here: each `z : ℂ` equals `a + b i` for real `a, b`.

Source: https://math.stackexchange.com/questions/2169814
-/

namespace OMA.S_mse_2169814

theorem main : ∀ z : ℂ, ∃ a b : ℝ, z = (a : ℂ) + (b : ℂ) * Complex.I := by
  sorry

end OMA.S_mse_2169814

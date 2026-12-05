import Mathlib

/-!
# a + b + c = 90° ⇒ tan a tan b + tan b tan c + tan c tan a = 1

The question asks to prove that if `a + b + c = 90°` then `tan a · tan b + tan b · tan c + tan c · tan a = 1`.
Formalized here in radians (`a + b + c = π/2`), with the added hypothesis that `cos a, cos b, cos c ≠ 0` so that all three tangents are defined.

Source: https://math.stackexchange.com/questions/3342989
-/

namespace OMA.S_mse_3342989

theorem main : ∀ a b c : ℝ, a + b + c = Real.pi / 2 → Real.cos a ≠ 0 → Real.cos b ≠ 0 → Real.cos c ≠ 0 → Real.tan a * Real.tan b + Real.tan b * Real.tan c + Real.tan c * Real.tan a = 1 := by
  sorry

end OMA.S_mse_3342989

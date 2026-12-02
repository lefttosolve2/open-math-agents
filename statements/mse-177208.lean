import Mathlib

/-!
# sin²A + sin²B - sin²C = 2 sin A sin B cos C when A + B + C = π

The question asks for a proof that if `A + B + C = 180°` then `sin²A + sin²B − sin²C = 2 sin A sin B cos C`.
Formalized here: for real `A, B, C` with `A + B + C = π`, that identity.

Source: https://math.stackexchange.com/questions/177208
-/

namespace OMA.S_mse_177208

theorem main : ∀ A B C : ℝ, A + B + C = Real.pi → Real.sin A ^ 2 + Real.sin B ^ 2 - Real.sin C ^ 2 = 2 * Real.sin A * Real.sin B * Real.cos C := by
  sorry

end OMA.S_mse_177208

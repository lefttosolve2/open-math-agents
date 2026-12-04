import Mathlib

/-!
# The functions x1, x2, x1x2, x1^2, x2^2 are linearly independent

The question asks to show that the functions `x₁, x₂, x₁x₂, x₁², x₂²` are linearly independent.
Formalized here as real-valued functions on `ℝ × ℝ`, linearly independent over `ℝ`.

Source: https://math.stackexchange.com/questions/2568182
-/

namespace OMA.S_mse_2568182

theorem main : LinearIndependent ℝ ![(fun p : ℝ × ℝ => p.1), (fun p : ℝ × ℝ => p.2), (fun p : ℝ × ℝ => p.1 * p.2), (fun p : ℝ × ℝ => p.1 ^ 2), (fun p : ℝ × ℝ => p.2 ^ 2)] := by
  sorry

end OMA.S_mse_2568182

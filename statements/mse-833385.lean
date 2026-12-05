import Mathlib

/-!
# A 3 × 3 matrix with C³ + I = 3C² − C is invertible

The question: for a `3 × 3` matrix `C` with `C³ + I = 3C² − C`, prove that `C` is invertible. Stated for real matrices. Rearranging, `C(3C − C² − I) = 3C² − C − C³ = I`, so `C` has a right inverse.

Source: https://math.stackexchange.com/questions/833385
-/

namespace OMA.S_mse_833385

theorem main : ∀ C : Matrix (Fin 3) (Fin 3) ℝ, C ^ 3 + 1 = 3 * C ^ 2 - C → IsUnit C := by
  sorry

end OMA.S_mse_833385

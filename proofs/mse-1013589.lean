import OMAStatements.S_mse_1013589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1013589.main := by
  have key : ∀ (x : ℝ) (q : ℚ), x ^ 3 = (q : ℝ) → IsAlgebraic ℚ x := by
    intro x q h
    refine ⟨Polynomial.X ^ 3 - Polynomial.C q, Polynomial.X_pow_sub_C_ne_zero (by norm_num) q, ?_⟩
    simp [h]
  have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = ((2 : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4 : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = ((4 : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (key _ _ h2).sub (key _ _ h4)

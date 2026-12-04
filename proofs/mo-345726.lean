import OMAStatements.S_mo_345726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345726.main := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5lo : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : IsIntegral ℤ ((1 + Real.sqrt 5) / 2 : ℝ) := by
    refine ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C 1), ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub
      rw [Polynomial.degree_X_add_C]
      norm_num
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_add, Polynomial.eval₂_one, map_one]
      linear_combination (1 / 4 : ℝ) * h5
  have hinv : ((1 + Real.sqrt 5) / 2 : ℝ)⁻¹ = (1 + Real.sqrt 5) / 2 - 1 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (1 / 4 : ℝ) * h5
  refine ⟨(1 + Real.sqrt 5) / 2, ⟨1 / 2, 1 / 2, ?_⟩, hu, ?_, ?_, ?_⟩
  · push_cast
    ring
  · rw [hinv]
    exact hu.sub isIntegral_one
  · linarith
  · linarith

import OMAStatements.S_mse_2903309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2903309.main := by
  intro m Q hQ hU _
  have hQQ : Q * Q = 1 := by
    rw [hQ.eq] at hU
    exact hU
  refine ⟨(1 / 2 : ℝ) • (1 - Q), ?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.eq, star_trivial]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, one_mul, mul_one, hQQ]
    module
  · module

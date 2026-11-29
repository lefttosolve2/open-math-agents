import OMAStatements.S_mo_263432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨fun x y h => ⟨?_, ?_, ?_, ?_⟩, ?_, by norm_num⟩
  · nlinarith [sq_nonneg x, sq_nonneg (y - 1 / 2)]
  · nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 1 / 2)]
  · nlinarith [sq_nonneg y, sq_nonneg (x - 1 / 2)]
  · nlinarith [sq_nonneg (y - 1), sq_nonneg (x - 1 / 2)]
  · intro x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 h7 h8
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (x₁ - x₂)) (by linarith : (0 : ℝ) ≤ 1 + (x₁ - x₂)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (y₁ - y₂)) (by linarith : (0 : ℝ) ≤ 1 + (y₁ - y₂))]

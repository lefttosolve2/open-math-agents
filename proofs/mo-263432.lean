import OMAStatements.S_mo_263432
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x - 1/2), sq_nonneg (y - 1/2)]
  · intro x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 h7 h8
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr h2), mul_nonneg h3 (sub_nonneg.mpr h4), mul_nonneg h5 (sub_nonneg.mpr h6), mul_nonneg h7 (sub_nonneg.mpr h8), mul_nonneg h1 h5, mul_nonneg h3 h7, mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h6), mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h8)]

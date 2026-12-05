import OMAStatements.S_mse_1521489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1521489.main := by
  intro a b c h
  have h0 := h 0 (by norm_num) (by norm_num)
  have h1 := h 1 (by norm_num) (by norm_num)
  have h2 := h (-1) (by norm_num) (by norm_num)
  norm_num at h0 h1 h2
  have k0 := abs_le.mp h0
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2
  obtain ⟨h0l, h0u⟩ := k0
  refine ⟨h0, by linarith, by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.2 h1u) (sub_nonneg.2 h0u), mul_nonneg (sub_nonneg.2 h1l) (sub_nonneg.2 h0l),
    mul_nonneg (sub_nonneg.2 h2u) (sub_nonneg.2 h0u), mul_nonneg (sub_nonneg.2 h2l) (sub_nonneg.2 h0l),
    mul_nonneg (sub_nonneg.2 h1u) (sub_nonneg.2 h1l), mul_nonneg (sub_nonneg.2 h2u) (sub_nonneg.2 h2l),
    mul_nonneg (sub_nonneg.2 h0u) (sub_nonneg.2 h0l)]

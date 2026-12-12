import OMAStatements.S_mse_557748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_557748.main := by
  intro h
  have hcl := h.isClosed.closure_eq
  rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)] at hcl
  have h0 : (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [← hcl]
    exact ⟨le_rfl, zero_le_one⟩
  exact lt_irrefl _ h0.1

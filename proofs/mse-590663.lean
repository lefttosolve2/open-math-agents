import OMAStatements.S_mse_590663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_590663.main := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun {a b} h => ?_⟩
  simp only [Real.dist_eq] at h ⊢
  exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub a b) h

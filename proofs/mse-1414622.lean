import OMAStatements.S_mse_1414622
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1414622.main := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩, by positivity, ?_⟩
  rw [sub_zero, abs_of_pos (by positivity)]
  exact hn

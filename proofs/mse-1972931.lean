import OMAStatements.S_mse_1972931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1972931.main := by
  intro h
  have hc := h.isClosed
  have h4 : (4 : ℝ) ∈ closure (Set.Ico (2 : ℝ) 4) := by
    rw [closure_Ico (by norm_num)]
    exact ⟨by norm_num, le_refl _⟩
  rw [hc.closure_eq] at h4
  exact absurd h4.2 (lt_irrefl _)

import OMAStatements.S_mo_184588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184588.main := by
  intro E _ _ x ε hε
  have hx : 0 < ‖x‖ + 1 := by positivity
  refine ⟨min (ε / 2) (1 / (‖x‖ + 1)), lt_min (by positivity) (by positivity), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · rw [norm_smul, Real.norm_of_nonneg (le_min (by positivity) (by positivity))]
    calc min (ε / 2) (1 / (‖x‖ + 1)) * ‖x‖ ≤ 1 / (‖x‖ + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg x)
      _ ≤ 1 := by
          rw [one_div, inv_mul_le_iff₀ hx]
          linarith [norm_nonneg x]

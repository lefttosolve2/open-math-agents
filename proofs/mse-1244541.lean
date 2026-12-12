import OMAStatements.S_mse_1244541
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1244541.main := by
  have hc : Continuous (fun x : ℝ => max (x ^ 2) (Real.cos x)) := by
    first | fun_prop | exact (continuous_id.pow 2).max Real.continuous_cos
  have hne : (Set.Icc (0 : ℝ) (Real.pi / 2)).Nonempty := ⟨0, le_refl _, by linarith [Real.pi_pos]⟩
  obtain ⟨x, hx, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2)).exists_isMinOn hne hc.continuousOn
  exact ⟨x, hx, fun y hy => isMinOn_iff.mp h y hy⟩

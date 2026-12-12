import OMAStatements.S_mse_3610031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3610031.main := by
  have h : (fun R : ℝ => ∫ x in (-R)..R, x ^ 3) = fun _ => 0 := by
    funext R
    rw [integral_pow]
    ring
  rw [h]
  exact tendsto_const_nhds

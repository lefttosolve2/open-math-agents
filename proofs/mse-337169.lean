import OMAStatements.S_mse_337169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_337169.main := by
  intro a ha hs
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [Real.norm_eq_abs]
  calc |Real.sin (a n)| ≤ |a n| := Real.abs_sin_le_abs
    _ = a n := abs_of_pos (ha n)

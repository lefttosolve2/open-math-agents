import OMAStatements.S_mse_789593
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_789593.main := by
  have hd : HasDerivAt (fun x => Real.sin (Real.sin x)) 1 0 := by
    have h := (Real.hasDerivAt_sin 0).sin
    simpa using h
  have h := hasDerivAt_iff_tendsto_slope.mp hd
  refine h.congr (fun x => ?_)
  rw [slope_def_field]
  simp

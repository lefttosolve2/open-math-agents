import OMAStatements.S_mse_1239740
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1239740.main := by
  intro a L ha hL h
  have h1 : Filter.Tendsto (fun n : ℕ => Real.log (a n) / (n : ℝ)) Filter.atTop (nhds 0) :=
    (h.log hL.ne').div_atTop tendsto_natCast_atTop_atTop
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  rw [Real.exp_zero] at h2
  refine h2.congr (fun n => ?_)
  rw [Function.comp_apply, Real.rpow_def_of_pos (ha n)]
  ring_nf

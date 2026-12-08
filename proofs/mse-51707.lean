import OMAStatements.S_mse_51707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_51707.main := by
  have hd : HasDerivAt (fun x : ℝ => Real.log (Real.cos x)) 0 0 := by
    have h := (Real.hasDerivAt_cos 0).log (by simp)
    simpa using h
  have h2 := hasDerivAt_iff_tendsto_slope.mp hd
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := by
    intro y hy
    exact ne_of_gt hy
  have h3 := h2.mono_left (nhdsWithin_mono _ hsub)
  refine h3.congr ?_
  intro y
  simp [slope_def_field]

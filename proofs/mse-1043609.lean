import OMAStatements.S_mse_1043609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1043609.main := by
  intro a ha hs hs'
  have h1 := hs.tendsto_atTop_zero
  have h2 := hs'.tendsto_atTop_zero
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  have h5 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) :=
    h3.congr (fun n => mul_one_div_cancel (ha n).ne')
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h5)

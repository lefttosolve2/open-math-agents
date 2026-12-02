import OMAStatements.S_mse_1823316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1823316.main := by
  intro h
  have h1 := h (fun _ => (1 : ℝ)) ⟨1, tendsto_const_nhds⟩
  have h2 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at h2

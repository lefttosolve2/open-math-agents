import OMAStatements.S_mse_1966907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1966907.main := by
  refine ⟨fun n => (n : ℝ), fun n => (n : ℝ), ?_, ?_⟩
  · simp
  · rintro ⟨L, hL⟩
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop L hL

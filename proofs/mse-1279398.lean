import OMAStatements.S_mse_1279398
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1279398.main := by
  intro α _ A h
  exact ⟨A.max' h, A.max'_mem h, fun a ha => A.le_max' a ha⟩

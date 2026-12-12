import OMAStatements.S_mse_143283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_143283.main := by
  intro K V _ _ _ ψ x hx
  rw [LinearMap.mem_ker] at hx ⊢
  simp [hx]

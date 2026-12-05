import OMAStatements.S_mse_1050711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1050711.main := by
  intro x y z h hc hy
  obtain ⟨d, rfl⟩ : ∃ d, z = y + d := ⟨z - y, by ring⟩
  have hx : x = y - d := by linarith
  subst hx
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc hy]
  rw [Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]
  ring

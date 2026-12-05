import OMAStatements.S_mse_1967026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1967026.main := by
  intro G _ A g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact A.mul_mem (A.mul_mem hg hh) (A.inv_mem hg)
  · intro hh
    have h2 := A.mul_mem (A.mul_mem (A.inv_mem hg) hh) hg
    have e : g⁻¹ * (g * h * g⁻¹) * g = h := by group
    rwa [e] at h2

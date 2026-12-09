import OMAStatements.S_mse_1268588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1268588.main := by
  intro G _ H K a b hsub h hh
  obtain ⟨k0, hk0, e0⟩ := hsub ⟨1, H.one_mem, one_mul a⟩
  obtain ⟨k, hk, e⟩ := hsub ⟨h, hh, rfl⟩
  have e0' : k0 * b = a := e0
  have e' : k * b = h * a := e
  rw [← e0'] at e'
  have hkk : h = k * k0⁻¹ := by
    calc h = h * (k0 * b) * (k0 * b)⁻¹ := by group
      _ = k * b * (k0 * b)⁻¹ := by rw [← e']
      _ = k * k0⁻¹ := by group
  rw [hkk]
  exact K.mul_mem hk (K.inv_mem hk0)

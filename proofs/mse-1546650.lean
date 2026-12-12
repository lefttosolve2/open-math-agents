import OMAStatements.S_mse_1546650
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1546650.main := by
  intro G _ H g hg
  have key : ∀ k ∈ H, g * k * g⁻¹ = k := by
    intro k hk
    have h := Subgroup.mem_centralizer_iff.1 hg k hk
    rw [← h, mul_inv_cancel_right]
  have key' : ∀ k ∈ H, g⁻¹ * k * g = k := by
    intro k hk
    have h := Subgroup.mem_centralizer_iff.1 (inv_mem hg) k hk
    rw [← h, inv_mul_cancel_right]
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [key h hh]
    exact hh
  · intro hh
    have e := key' _ hh
    have e2 : g⁻¹ * (g * h * g⁻¹) * g = h := by group
    rw [e2] at e
    rw [e]
    exact hh

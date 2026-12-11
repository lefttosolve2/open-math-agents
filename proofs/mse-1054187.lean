import OMAStatements.S_mse_1054187
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1054187.main := by
  intro G _ H
  constructor
  · intro hN a b hab
    exact hN.mem_comm hab
  · intro h
    refine ⟨fun n hn g => ?_⟩
    have h1 : n * g⁻¹ * g ∈ H := by
      rw [inv_mul_cancel_right]
      exact hn
    have h2 := h (n * g⁻¹) g h1
    rwa [← mul_assoc] at h2

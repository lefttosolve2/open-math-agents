import OMAStatements.S_mse_928005
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_928005.main := by
  intro G _ H
  refine ⟨fun x => ?_, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
  · show x * x⁻¹ ∈ H
    rw [mul_inv_cancel]
    exact H.one_mem
  · show y * x⁻¹ ∈ H
    have h1 : (x * y⁻¹)⁻¹ ∈ H := H.inv_mem hxy
    rwa [mul_inv_rev, inv_inv] at h1
  · show x * z⁻¹ ∈ H
    have h1 : x * y⁻¹ * (y * z⁻¹) ∈ H := H.mul_mem hxy hyz
    rwa [mul_assoc, inv_mul_cancel_left] at h1

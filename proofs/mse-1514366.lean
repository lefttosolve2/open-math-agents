import OMAStatements.S_mse_1514366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1514366.main := by
  intro n A B h
  have h1 : (A + B) * (A + B)⁻¹ = 1 := Matrix.mul_nonsing_inv (A := A + B) h
  have h2 : (A + B)⁻¹ * (A + B) = 1 := Matrix.nonsing_inv_mul (A := A + B) h
  have e1 : A * (A + B)⁻¹ * B = B - B * (A + B)⁻¹ * B := by
    have : A * (A + B)⁻¹ * B = (A + B) * (A + B)⁻¹ * B - B * (A + B)⁻¹ * B := by noncomm_ring
    rw [this, h1, one_mul]
  have e2 : B * (A + B)⁻¹ * A = B - B * (A + B)⁻¹ * B := by
    have : B * (A + B)⁻¹ * A = B * ((A + B)⁻¹ * (A + B)) - B * (A + B)⁻¹ * B := by noncomm_ring
    rw [this, h2, mul_one]
  rw [e1, e2]

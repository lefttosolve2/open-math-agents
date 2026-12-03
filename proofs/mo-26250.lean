import OMAStatements.S_mo_26250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  have h2 : a ^ 2 = (t * a * t⁻¹)⁻¹ * a := by
    rw [h, inv_inv, sq]
  refine ⟨h2, ?_⟩
  have h3 : φ (t * a * t⁻¹) = φ a := by
    rw [map_mul, map_mul, map_inv, mul_comm (φ t), mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, map_mul, map_inv, h3, inv_mul_cancel]

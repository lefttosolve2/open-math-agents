import OMAStatements.S_mo_26250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  constructor
  · rw [h, inv_inv, sq]
  · have h2 := congrArg φ h
    rw [map_mul, map_mul, map_inv, map_inv, mul_comm (φ t), mul_assoc, mul_inv_cancel,
      mul_one] at h2
    have h3 : φ a * φ a = φ a * (φ a)⁻¹ := congrArg (fun z => φ a * z) h2
    rw [map_pow, sq, h3, mul_inv_cancel]

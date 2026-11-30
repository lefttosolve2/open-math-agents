import OMAStatements.S_mo_139793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139793.main := by
  intro G _ σ h a u
  rw [map_mul, map_mul, map_inv, h u, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    mul_inv_cancel_left]
  simp only [mul_assoc]

import OMAStatements.S_arxiv_1804_01480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_01480.main := by
  intro R _ d leibniz g h
  rw [Units.val_mul, leibniz, mul_inv_rev, Units.val_mul]
  have hh : (h : R) * ↑h⁻¹ = 1 := h.mul_inv
  calc (d ↑g * ↑h + ↑g * d ↑h) * (↑h⁻¹ * ↑g⁻¹)
      = d ↑g * (↑h * ↑h⁻¹) * ↑g⁻¹ + ↑g * (d ↑h * ↑h⁻¹) * ↑g⁻¹ := by noncomm_ring
    _ = ↑g * (d ↑h * ↑h⁻¹) * ↑g⁻¹ + d ↑g * ↑g⁻¹ := by rw [hh, mul_one, add_comm]

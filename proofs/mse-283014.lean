import OMAStatements.S_mse_283014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_283014.main := by
  intro G _ H hH
  constructor
  intro n hn g
  obtain ⟨y, hy⟩ := hH g
  obtain ⟨h0, hh0, e0⟩ := hy 1 H.one_mem
  obtain ⟨h1, hh1, e1⟩ := hy n hn
  have hy' : y = h0⁻¹ * g := by
    rw [mul_one] at e0
    rw [e0, inv_mul_cancel_left]
  have h2 : g * n * g⁻¹ = h1 * h0⁻¹ := by
    rw [e1, hy']
    group
  rw [h2]
  exact H.mul_mem hh1 (H.inv_mem hh0)

import OMAStatements.S_mse_3155650
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3155650.main := by
  intro m n
  rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, smul_eq_mul, mul_comm]⟩

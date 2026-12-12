import OMAStatements.S_mse_1099984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1099984.main := by
  intro G _ h a b
  have h1 := (h (Subgroup.zpowers a)).conj_mem a (Subgroup.mem_zpowers a) b⁻¹
  rw [inv_inv] at h1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h1
  refine ⟨k, ?_⟩
  rw [hk]
  simp only [mul_assoc, mul_inv_cancel_left]

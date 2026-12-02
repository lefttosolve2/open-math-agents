import OMAStatements.S_mse_590354
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_590354.main := by
  by_contra h
  push_neg at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have hlt : a < b := by
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul hc hc
    linarith
  have h3 : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hlt hlt
  have ha0 : a = 0 := by nlinarith
  rw [ha0] at ha
  norm_num at ha

import OMAStatements.S_mse_1035106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1035106.main := by
  intro x y z h1 h2
  have hsq : (x + y + z) ^ 2 = 144 := by rw [h1]; norm_num
  have h3 : x * y + y * z + z * x = 45 := by nlinarith [hsq, h2]
  constructor
  · by_contra h
    push_neg at h
    obtain ⟨hx, hy, hz⟩ := h
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hy), mul_pos (sub_pos.2 hy) (sub_pos.2 hz),
      mul_pos (sub_pos.2 hz) (sub_pos.2 hx)]
  · by_contra h
    push_neg at h
    obtain ⟨hx, hy, hz⟩ := h
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hy), mul_pos (sub_pos.2 hy) (sub_pos.2 hz),
      mul_pos (sub_pos.2 hz) (sub_pos.2 hx)]

import OMAStatements.S_mse_1169715
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1169715.main := by
  intro a b c d h
  have h0 := h 0
  simp at h0
  have h1 := h Real.pi
  simp at h1
  have h2 := h (Real.pi / 2)
  rw [show 2 * (Real.pi / 2) = Real.pi by ring] at h2
  simp at h2
  have h3 := h (Real.pi / 4)
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at h3
  have hb : b = 0 := by linarith
  have hd : d = 0 := by linarith
  have ha : a = 0 := by linarith
  rw [ha, hb, hd] at h3
  refine ⟨ha, hb, by linarith, hd⟩

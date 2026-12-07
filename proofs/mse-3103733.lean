import OMAStatements.S_mse_3103733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3103733.main := by
  rintro ⟨g, _, hgen⟩
  obtain ⟨k, hk⟩ := hgen 1 ⟨1, 0, by simp⟩
  obtain ⟨m, hm⟩ := hgen (Real.sqrt 2) ⟨0, 1, by simp⟩
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hk
    norm_num at hk
  have hq : Real.sqrt 2 = (m : ℝ) / k := by
    rw [hm, eq_div_iff hk0]
    calc (m : ℝ) * g * k = m * (k * g) := by ring
      _ = m := by rw [← hk, mul_one]
  exact irrational_sqrt_two ⟨(m : ℚ) / k, by push_cast; exact hq.symm⟩

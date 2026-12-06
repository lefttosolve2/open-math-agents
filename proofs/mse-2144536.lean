import OMAStatements.S_mse_2144536
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2144536.main := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (M + 1)
  have h := hM n
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [div_le_iff₀ hpos] at h
  nlinarith [mul_pos (sub_pos.mpr hn) hpos]

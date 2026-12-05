import OMAStatements.S_mse_4747416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4747416.main := by
  refine ⟨6 / 5, 10 / 3, 15 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨25, by norm_num⟩, ⟨30, by norm_num⟩⟩
  · rintro ⟨n, hn⟩
    have h : ((5 * n : ℤ) : ℝ) = 6 := by push_cast; rw [hn]; norm_num
    have h' : 5 * n = 6 := by exact_mod_cast h
    omega
  · rintro ⟨n, hn⟩
    have h : ((3 * n : ℤ) : ℝ) = 10 := by push_cast; rw [hn]; norm_num
    have h' : 3 * n = 10 := by exact_mod_cast h
    omega
  · rintro ⟨n, hn⟩
    have h : ((2 * n : ℤ) : ℝ) = 15 := by push_cast; rw [hn]; norm_num
    have h' : 2 * n = 15 := by exact_mod_cast h
    omega

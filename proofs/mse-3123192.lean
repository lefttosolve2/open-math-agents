import OMAStatements.S_mse_3123192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3123192.main := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨0, by norm_num⟩
  · rintro _ ⟨n, rfl⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
